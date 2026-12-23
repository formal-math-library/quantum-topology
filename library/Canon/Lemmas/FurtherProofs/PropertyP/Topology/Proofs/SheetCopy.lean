/-
Copies of pieces with sheets in a side, and levels linked by lines.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Context

/-!
# Copies of pieces with sheets

When the side of a map to the circle is cut, each of its components is a copy of a piece with a
sheet.  Where the copy reverses the signs of the piece, the map that cuts it is the conjugate of the
sheet.

The new map outside the old side has a connected level `-1` if two things hold that are named here:
the part of the edge where `Im E ≤ 0` can be searched from the sutures across the fibre of the new
map over `1`, and far from the side the level is linked by lines along which `E` turns.

## Main definitions

* `FurtherProofs.PropertyP.IsSheetCopy`, `FurtherProofs.PropertyP.HasSheetCopies`
* `FurtherProofs.PropertyP.HasEdgeInduction`, `FurtherProofs.PropertyP.IsLinked`
-/

noncomputable section

open Set Filter Function Topology Complex Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N]

/-- The map `j` carries the piece `P` to a component of the side `0 ≤ h` and its sign to `a` times
that of the side; there `ψ` is the sheet `φ` of the piece if `a = 1`, and its conjugate if
`a = -1`. -/
structure IsSheetCopy [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] (P : Piece M) (φ : M → ℂ)
    (W : TopologicalSpace.Opens M) (j : W → N) (a : ℝ) (h : N → ℝ) (E ψ : N → ℂ) : Prop
    extends IsMappedCopy P W j a h E where
  re_eq : ∀ x : W, (x : M) ∈ P.side → (ψ (j x)).re = (φ x).re
  im_eq : ∀ x : W, (x : M) ∈ P.side → (ψ (j x)).im = a * (φ x).im

/-- Every component of the side `0 ≤ h` is a copy of a piece with a sheet in the class `A`. -/
def HasSheetCopies [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (A : Set (Σ P : PlacedPiece, P.space → ℂ)) (h : N → ℝ) (E ψ : N → ℂ) : Prop :=
  ∀ y, 0 ≤ h y → ∃ p ∈ A, ∃ (W : TopologicalSpace.Opens p.1.space) (j : W → N) (a : ℝ),
    IsSheetCopy p.1.piece p.2 W j a h E ψ ∧ y ∈ range j

/-- Induction over the part of the edge where `Im E ≤ 0`: an open set that contains the points with
`E = -1` and that can be left only across the points with `G = 1`, from where `Im G` is negative,
contains all of it. -/
def HasEdgeInduction (h : N → ℝ) (E G : N → ℂ) : Prop :=
  ∀ O : Set N, IsOpen O → (∀ z, h z = 0 → E z = -1 → z ∈ O) →
    (∀ z, h z = 0 → (E z).im ≤ 0 → z ∉ O → ∀ᶠ y in 𝓝 z, (G z = 1 → (G y).im < 0) → y ∉ O) →
    ∀ z, h z = 0 → (E z).im ≤ 0 → z ∈ O

/-- The points outside the side with `G = -1` at which the lines `Θ` through `E = -1` arrive after
the time `v` have two connected parts, joined by the lines through one closed curve; and through
each point outside with `E = -1` there is a connected set of such points with a closed curve on
which `G` has a degree. -/
structure IsLinked (h : N → ℝ) (E G : N → ℂ) (Θ : ℝ → N → N) (v : ℝ) : Prop where
  mem_Ioo : v ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2)
  exists_level : ∃ L L' : Set N, IsPreconnected L ∧ IsPreconnected L' ∧
    {x | h x < 0 ∧ E x = -exp (v * I) ∧ G x = -1} = L ∪ L' ∧
    ∃ (c : ℝ → N) (n : ℤ), IsClosedCurve {x | h x < 0 ∧ E x = -1} c ∧ n ≠ 0 ∧ HasDegree G c n ∧
      ∀ t, (G (Θ v (c t)) = -1 → Θ v (c t) ∈ L) ∧
        (G (Θ (v - 2 * Real.pi) (c t)) = -1 → Θ (v - 2 * Real.pi) (c t) ∈ L')
  exists_curve : ∀ x, h x < 0 → E x = -1 → ∃ A ⊆ {x | h x < 0 ∧ E x = -1}, IsPreconnected A ∧
    x ∈ A ∧ ∃ (c : ℝ → N) (n : ℤ), IsClosedCurve A c ∧ n ≠ 0 ∧ HasDegree G c n

end FurtherProofs.PropertyP

end
