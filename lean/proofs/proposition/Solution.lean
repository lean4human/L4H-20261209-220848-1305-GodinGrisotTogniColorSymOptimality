-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.ConceptDynamics.GraphColoring.ColorSymOptimalityRefutation

open D5.S3.ConceptDynamics.GraphColoring

-- Compare the recursive implementations through their defining equations.
private theorem runPool_eq {n : ℕ} (S : Finset (Fin n)) (b : ℕ)
    (pick : Finset ℤ → ℤ) (fuel : ℕ) (pool : Finset ℤ)
    (st : (Fin n → Finset ℤ) × (Fin n → ℕ)) :
    ggtColorSymRunPool S b pick fuel pool st =
      ColorSymOptimalityRefutation.runPool S b pick fuel pool st := by
  induction fuel generalizing pool st with
  | zero => simp only [ggtColorSymRunPool, ColorSymOptimalityRefutation.runPool]
  | succ fuel ih =>
    have hstop : ggtColorSymStopped b st = ColorSymOptimalityRefutation.stopped b st := rfl
    have hbest : ggtColorSymBestVertex S st.2 = ColorSymOptimalityRefutation.best S st.2 := rfl
    cases hvertex : ColorSymOptimalityRefutation.best S st.2 with
    | none =>
      simp only [ggtColorSymRunPool, ColorSymOptimalityRefutation.runPool,
        hstop, hbest, hvertex]
    | some j =>
      have hassign : ggtColorSymAssign st j (pick pool) =
          ColorSymOptimalityRefutation.assign st j (pick pool) := rfl
      simp only [ggtColorSymRunPool, ColorSymOptimalityRefutation.runPool,
        hstop, hbest, hvertex, hassign, ih]

private theorem runSupports_eq {n : ℕ} (L : Fin n → Finset ℤ) (b : ℕ)
    (pick : Finset ℤ → ℤ) (ord : List (Finset (Fin n)))
    (st : (Fin n → Finset ℤ) × (Fin n → ℕ)) :
    ggtColorSymRunSupports L b pick ord st =
      ColorSymOptimalityRefutation.runSupports L b pick ord st := by
  induction ord generalizing st with
  | nil => simp only [ggtColorSymRunSupports, ColorSymOptimalityRefutation.runSupports]
  | cons S ord ih =>
    have hpool : ggtColorSymProperIntersection L S = ColorSymOptimalityRefutation.Ip L S := rfl
    simp only [ggtColorSymRunSupports, ColorSymOptimalityRefutation.runSupports,
      hpool, runPool_eq, ih]

private theorem colorSym_eq {n : ℕ} (L : Fin n → Finset ℤ) (b : ℕ)
    (ord : List (Finset (Fin n))) (pick : Finset ℤ → ℤ) :
    ggtColorSym L b ord pick = ColorSymOptimalityRefutation.colorSym L b ord pick := by
  have hinit : ggtColorSymInitial L = ColorSymOptimalityRefutation.initial L := rfl
  simp only [ggtColorSym, ColorSymOptimalityRefutation.colorSym, hinit, runSupports_eq]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  refine ColorSymOptimalityRefutation.result ?_
  simpa only [wishpool_target_prop, ColorSymOptimalityRefutation.claim,
    ggtColorSymColorable, ColorSymOptimalityRefutation.Colorable,
    ggtColorSymIsColoring, ColorSymOptimalityRefutation.IsColoring,
    ggtColorSymAdmissibleOrder, ColorSymOptimalityRefutation.AdmissibleOrder,
    ggtColorSymAdmissiblePick, ColorSymOptimalityRefutation.AdmissiblePick,
    colorSym_eq] using h
