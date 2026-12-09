# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Godin–Grisot–Togni’s ColorSym optimality conjecture

## Original statement

    Let $K_n$ have vertices indexed by $[n]=\{1,\ldots,n\}$. An $a$-list assignment gives each vertex $i$ a set $L(i)\subseteq\mathbb{Z}$ of exactly $a$ colors. An $(L,b)$-coloring is a choice of sets $\varphi(i)\subseteq L(i)$ with $|\varphi(i)|=b$ and $\varphi(i)\cap\varphi(j)=\varnothing$ for all distinct $i,j$.
    
    For every nonempty $S\subseteq[n]$, define the proper intersection
    $$
    I_p(S)=\left(\bigcap_{i\in S}L(i)\right)\setminus\left(\bigcup_{j\in[n]\setminus S}L(j)\right).
    $$
    ColorSym first assigns every color in $I_p(\{i\})$ to vertex $i$. It then visits the supports $S$ of size at least two once each in nondecreasing order of size. While the current $I_p(S)$ still has unused colors and some vertex has fewer than $b$ colors, it removes any unused color from this set and assigns it to a vertex of $S$ with the fewest colors already assigned, breaking ties by the smallest vertex index. The algorithm stops when every vertex has at least $b$ colors or all supports have been processed.
    
    For every $n,a,b\in\mathbb{N}$ and every $a$-list assignment $L$ for which $K_n$ has an $(L,b)$-coloring, is there a choice of support order within each size and of colors to remove for which the output contains an $(L,b)$-coloring? The output may be trimmed at each vertex to exactly $b$ colors.

## Source or original work

    Jean-Christophe Godin, Rémi Grisot and Olivier Togni, On List Coloring with Separation of the Complete Graph and Set System Intersections, arXiv:2209.03436v1 (7 September 2022). arXiv:2209.03436v1, §3.1 “General coloring algorithm”, printed p. 8, unnumbered ColorSym conjecture and algorithm.

## Definitions and assumptions

    Each list is a finite set of integers of cardinality $a$, and the conjecture assumes that an $(L,b)$-coloring already exists. There is no pairwise intersection bound or symmetry assumption. The order among equally large supports and the choice of an unused color are free. The vertex tie-break is fixed.
