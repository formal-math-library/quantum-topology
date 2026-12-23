/-
Pieces of the sheets of moving strands over sets of radii.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.MovingStrands

/-!
# Pieces of sheets

The sheets of strands moving along paths `γ`, over a set `J` of radii: their points, their
positive bases (outwards, along the strand) and the field with vectors `V` of the disc.  They
depend on `γ` and `V` on `J` only, if `J` has unique derivatives.

## Main definitions and results

* `Lasagna.sheetPoints`, `Lasagna.sheetBases`, `Lasagna.sheetVectors`.
* `Lasagna.sheetBases_congr`: they depend on the paths over the radii only.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} (T : Knot.Tube L) (γ V : Strand k → ℝ → ℂ)

/-- The points of the sheets over the radii in `J`. -/
def sheetPoints (J : Set ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | ∃ (a : Strand k) (r θ : ℝ), r ∈ J ∧ x = strandSheet T γ a (r, θ)}

/-- The positive bases of the sheets over `J`: the images of pairs of vectors of positive
determinant in the radius and the angle. -/
def sheetBases (J : Set ℝ) : Set (TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ×
    TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :=
  {p | ∃ (a : Strand k) (r θ : ℝ) (u v : ℝ × ℝ), r ∈ J ∧
    0 < u.1 * v.2 - u.2 * v.1 ∧
    p = (⟨strandSheet T γ a (r, θ), fderiv ℝ (strandSheet T γ a) (r, θ) u⟩,
      ⟨strandSheet T γ a (r, θ), fderiv ℝ (strandSheet T γ a) (r, θ) v⟩)}

/-- The field of the sheets over `J` with the vectors `V` of the disc. -/
def sheetVectors (J : Set ℝ) : Set (TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :=
  {x | ∃ (a : Strand k) (r θ : ℝ), r ∈ J ∧
    x = ⟨strandSheet T γ a (r, θ), strandSheetField T γ V a (r, θ)⟩}

variable {T γ V} {γ' V' : Strand k → ℝ → ℂ} {J J' : Set ℝ}

/-- The sheets over a union of radii. -/
theorem sheetPoints_union :
    sheetPoints T γ (J ∪ J') = sheetPoints T γ J ∪ sheetPoints T γ J' := by
  ext; simp only [sheetPoints, mem_union, mem_ofPred_eq, or_and_right, exists_or]

/-- The bases over a union of radii. -/
theorem sheetBases_union :
    sheetBases T γ (J ∪ J') = sheetBases T γ J ∪ sheetBases T γ J' := by
  ext; simp only [sheetBases, mem_union, mem_ofPred_eq, or_and_right, exists_or]

/-- The field over a union of radii. -/
theorem sheetVectors_union :
    sheetVectors T γ V (J ∪ J') = sheetVectors T γ V J ∪ sheetVectors T γ V J' := by
  ext; simp only [sheetVectors, mem_union, mem_ofPred_eq, or_and_right, exists_or]

/-- The points depend on the paths over the radii only. -/
theorem sheetPoints_congr (h : ∀ a, EqOn (γ a) (γ' a) J) :
    sheetPoints T γ J = sheetPoints T γ' J := by
  ext x
  refine exists_congr fun a => exists_congr fun r => exists_congr fun θ =>
    and_congr_right fun hr => ?_
  rw [strandSheet, strandSheet, h a hr]

/-- The field depends on the paths and vectors over the radii only. -/
theorem sheetVectors_congr (h : ∀ a, EqOn (γ a) (γ' a) J) (hV : ∀ a, EqOn (V a) (V' a) J) :
    sheetVectors T γ V J = sheetVectors T γ' V' J := by
  ext x
  refine exists_congr fun a => exists_congr fun r => exists_congr fun θ =>
    and_congr_right fun hr => ?_
  rw [strandSheet, strandSheet, strandSheetField, strandSheetField, h a hr, hV a hr]

/-- The bases depend on the paths over the radii only, where derivatives are unique. -/
theorem sheetBases_congr (hJ : UniqueDiffOn ℝ J) (hγ : ∀ a, ContDiff ℝ ∞ (γ a))
    (hγ' : ∀ a, ContDiff ℝ ∞ (γ' a)) (h : ∀ a, EqOn (γ a) (γ' a) J) :
    sheetBases T γ J = sheetBases T γ' J := by
  have hd : ∀ a, ∀ r ∈ J, deriv (γ a) r = deriv (γ' a) r := fun a r hr =>
    (hJ r hr).eq_deriv J (((hγ a).differentiable (by simp) r).hasDerivAt.hasDerivWithinAt)
      (((hγ' a).differentiable (by simp) r).hasDerivAt.hasDerivWithinAt.congr (h a) (h a hr))
  ext p
  refine exists_congr fun a => exists_congr fun r => exists_congr fun θ => exists_congr fun u =>
    exists_congr fun v => and_congr_right fun hr => and_congr_right fun _ => ?_
  rw [fderiv_strandSheet T a (hγ a), fderiv_strandSheet T a (hγ a), fderiv_strandSheet T a (hγ' a),
    fderiv_strandSheet T a (hγ' a), strandSheet, strandSheet]
  rw [h a hr, hd a r hr]

end Lasagna

end
