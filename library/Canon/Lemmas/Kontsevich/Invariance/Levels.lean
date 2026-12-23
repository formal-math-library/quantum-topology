/-
Families of pictures with levels: the slabs between consecutive levels and their connections.
-/
import Canon.Lemmas.Kontsevich.Invariance.FormsFlat
import Canon.Lemmas.Kontsevich.Invariance.Variation

/-!
# Levels of a family of pictures

When the ends of the intervals of heights of the edges of a family of pictures keep their order,
they can be numbered from the top as levels `lev 0 ≥ lev 1 ≥ ⋯`.  The heights between two
consecutive levels form a slab, in which the set of living edges does not change.  This file
defines families with levels, the forms of a slab, and the Knizhnik–Zamolodchikov connection
along a level seen from the slab below it and from the slab above it.

## Main definitions

* `PictureFamily.HasLevelsOn`: the ends of the edges of the family are among given levels.
* `PictureFamily.slabForm`: the form of a pair of edges in the slab below a level.
* `PictureFamily.belowTerm`, `PictureFamily.aboveTerm`: the connection along a level, seen from
  below and from above.
-/

open scoped ContDiff

noncomputable section

namespace Kontsevich

namespace Invariance

namespace PictureFamily

variable (Q : PictureFamily)

/-- The ends of the intervals of heights of the edges of the family are among the `n` levels
`lev i`, which move smoothly over `U` and are numbered from the top, in the weak sense: the
edge `e` lives between the levels number `bot e` and `top e`. -/
structure HasLevelsOn (U : Set ℝ) {n : ℕ} (lev : Fin n → ℝ → ℝ) (top bot : Fin Q.c → Fin n) :
    Prop where
  /-- The levels move smoothly. -/
  smooth_lev : ∀ i, ContDiffOn ℝ ∞ (lev i) U
  /-- The levels are numbered from the top. -/
  lev_anti : ∀ ξ ∈ U, Antitone fun i => lev i ξ
  /-- The upper end of an edge is above its lower end. -/
  top_lt_bot : ∀ e, top e < bot e
  /-- The upper end of the edge `e` is the level number `top e`. -/
  hi_eq : ∀ ξ ∈ U, ∀ e, Q.hi e ξ = lev (top e) ξ
  /-- The lower end of the edge `e` is the level number `bot e`. -/
  lo_eq : ∀ ξ ∈ U, ∀ e, Q.lo e ξ = lev (bot e) ξ

variable {n : ℕ}

/-- The form of a pair of edges in the slab below the level number `i`: the form of the pair if
both edges live throughout the slab, and zero otherwise. -/
def slabForm (top bot : Fin Q.c → Fin n) (i : Fin n) (q : Fin Q.c × Fin Q.c) (ξ t : ℝ) : ℂ :=
  if (top q.1 ≤ i ∧ i < bot q.1) ∧ top q.2 ≤ i ∧ i < bot q.2 then (Q.pic ξ).form q t else 0

/-- The connection along the level number `i`, seen from below: the sum, over the pairs of
edges that both live just below this level, of the derivative of the logarithm of the
difference of their positions along the level, times the chord of the pair. -/
def belowTerm (lev : Fin n → ℝ → ℝ) (top bot : Fin Q.c → Fin n) (i : Fin n) (ξ : ℝ) :
    StrandChord.ChordAlgebra.degreePart ℂ (Fin Q.c) 1 :=
  ∑ q : Fin Q.c × Fin Q.c,
    (if (top q.1 ≤ i ∧ i < bot q.1) ∧ top q.2 ≤ i ∧ i < bot q.2 then
      Q.endCoeff q (lev i) ξ else 0) • chordLetter Q.c q

/-- The connection along the level number `i`, seen from above: the sum, over the pairs of
edges that both live just above this level, of the derivative of the logarithm of the
difference of their positions along the level, times the chord of the pair. -/
def aboveTerm (lev : Fin n → ℝ → ℝ) (top bot : Fin Q.c → Fin n) (i : Fin n) (ξ : ℝ) :
    StrandChord.ChordAlgebra.degreePart ℂ (Fin Q.c) 1 :=
  ∑ q : Fin Q.c × Fin Q.c,
    (if (top q.1 < i ∧ i ≤ bot q.1) ∧ top q.2 < i ∧ i ≤ bot q.2 then
      Q.endCoeff q (lev i) ξ else 0) • chordLetter Q.c q

/-- No pair of edges lives just above the highest level. -/
theorem aboveTerm_eq_zero (Q : PictureFamily) (lev : Fin n → ℝ → ℝ) (top bot : Fin Q.c → Fin n)
    {i : Fin n} (hi : ∀ e, i ≤ top e) (ξ : ℝ) : Q.aboveTerm lev top bot i ξ = 0 := by
  unfold aboveTerm
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [if_neg fun hq => absurd hq.1.1 (not_lt.2 (hi q.1)), zero_smul]

/-- No pair of edges lives just below the lowest level. -/
theorem belowTerm_eq_zero (Q : PictureFamily) (lev : Fin n → ℝ → ℝ) (top bot : Fin Q.c → Fin n)
    {i : Fin n} (hi : ∀ e, bot e ≤ i) (ξ : ℝ) : Q.belowTerm lev top bot i ξ = 0 := by
  unfold belowTerm
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [if_neg fun hq => absurd hq.1.2 (not_lt.2 (hi q.1)), zero_smul]

end PictureFamily

end Invariance

end Kontsevich

end
