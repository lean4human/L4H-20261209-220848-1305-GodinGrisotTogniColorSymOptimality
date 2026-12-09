import Mathlib

/-
Algorithm definitions adapted from TrureTuring's ColorSymOptimalityRefutation.lean.
https://github.com/the-omega-institute/trureturing/blob/0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5/D5/S3/ConceptDynamics/GraphColoring/ColorSymOptimalityRefutation.lean (lines 67-130)
Paper vertices 1 through n correspond to Fin n indices 0 through n-1.
-/

def ggtColorSymSupport {n : ℕ} (L : (Fin n → Finset ℤ)) (c : ℤ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => c ∈ L i)

def ggtColorSymProperIntersection {n : ℕ} (L : (Fin n → Finset ℤ)) (S : Finset (Fin n)) : Finset ℤ :=
  (Finset.univ.biUnion L).filter (fun c => ggtColorSymSupport L c = S)

def ggtColorSymIsColoring {n : ℕ} (L : (Fin n → Finset ℤ)) (b : ℕ) (φ : (Fin n → Finset ℤ)) : Prop :=
  (∀ i, φ i ⊆ L i ∧ (φ i).card = b) ∧
    ∀ i j, i ≠ j → Disjoint (φ i) (φ j)

def ggtColorSymColorable {n : ℕ} (L : (Fin n → Finset ℤ)) (b : ℕ) : Prop :=
  ∃ φ, ggtColorSymIsColoring L b φ

def ggtColorSymAdmissibleOrder {n : ℕ} (ord : List (Finset (Fin n))) : Prop :=
  ord.Nodup ∧ (∀ S, S ∈ ord ↔ 2 ≤ S.card) ∧
    ord.Pairwise (fun S T => S.card ≤ T.card)

def ggtColorSymAdmissiblePick (pick : Finset ℤ → ℤ) : Prop :=
  ∀ s, s.Nonempty → pick s ∈ s

-- Finset.sort uses ascending vertex index; filter retains exactly minimum loads.
def ggtColorSymBestVertex {n : ℕ} (S : Finset (Fin n)) (w : Fin n → ℕ) : Option (Fin n) :=
  match (S.filter (fun i => ∀ j ∈ S, w i ≤ w j)).sort with
  | [] => none
  | j :: _ => some j

def ggtColorSymStopped {n : ℕ} (b : ℕ) (st : ((Fin n → Finset ℤ) × (Fin n → ℕ))) : Bool :=
  decide (∀ j, b ≤ st.2 j)

def ggtColorSymAssign {n : ℕ} (st : ((Fin n → Finset ℤ) × (Fin n → ℕ))) (j : Fin n) (c : ℤ) :
    ((Fin n → Finset ℤ) × (Fin n → ℕ)) :=
  ⟨Function.update st.1 j (insert c (st.1 j)),
    Function.update st.2 j (st.2 j + 1)⟩

def ggtColorSymRunPool {n : ℕ} (S : Finset (Fin n)) (b : ℕ) (pick : Finset ℤ → ℤ) :
    ℕ → Finset ℤ → ((Fin n → Finset ℤ) × (Fin n → ℕ)) → ((Fin n → Finset ℤ) × (Fin n → ℕ))
  | 0, _, st => st
  | fuel + 1, pool, st =>
    if ggtColorSymStopped b st then st
    else if pool = ∅ then st
    else match ggtColorSymBestVertex S st.2 with
      | none => st
      | some j =>
        let c := pick pool
        ggtColorSymRunPool S b pick fuel (pool.erase c) (ggtColorSymAssign st j c)

def ggtColorSymRunSupports {n : ℕ} (L : (Fin n → Finset ℤ)) (b : ℕ) (pick : Finset ℤ → ℤ) :
    List (Finset (Fin n)) → ((Fin n → Finset ℤ) × (Fin n → ℕ)) → ((Fin n → Finset ℤ) × (Fin n → ℕ))
  | [], st => st
  | S :: ord, st =>
    ggtColorSymRunSupports L b pick ord (ggtColorSymRunPool S b pick (ggtColorSymProperIntersection L S).card (ggtColorSymProperIntersection L S) st)

def ggtColorSymInitial {n : ℕ} (L : (Fin n → Finset ℤ)) : ((Fin n → Finset ℤ) × (Fin n → ℕ)) :=
  ⟨fun i => ggtColorSymProperIntersection L {i}, fun i => (ggtColorSymProperIntersection L {i}).card⟩

def ggtColorSym {n : ℕ} (L : (Fin n → Finset ℤ)) (b : ℕ)
    (ord : List (Finset (Fin n))) (pick : Finset ℤ → ℤ) : (Fin n → Finset ℤ) :=
  (ggtColorSymRunSupports L b pick ord (ggtColorSymInitial L)).1

/-- ColorSym optimality as posed in arXiv:2209.03436v1, §3.1. -/
def wishpool_target_prop : Prop :=
  ∀ (n a b : ℕ) (L : (Fin n → Finset ℤ)),
    (∀ i, (L i).card = a) → ggtColorSymColorable L b →
    ∃ ord pick, ggtColorSymAdmissibleOrder ord ∧ ggtColorSymAdmissiblePick pick ∧
      ∃ φ, ggtColorSymIsColoring L b φ ∧ ∀ i, φ i ⊆ ggtColorSym L b ord pick i
