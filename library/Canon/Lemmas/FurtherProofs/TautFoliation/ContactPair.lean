/-
Contact structures of both signs on whose planes one exact form is positive.
-/
import Canon.Lemmas.GaugeAnalysis.ContactExistence.Perturbation
import Canon.Lemmas.Manifold.Orientation.Neg

/-!
# Contact pairs

Near a taut foliation of a closed rational homology sphere `M` there are a positive and a negative
contact structure, and an exact two-form that is positive on the planes of both.  The product of
`M` with an interval is then an exact symplectic filling of the two structures together.

## Main definitions

* `FurtherProofs.TautFoliation.IsContactPair`: such structures.

## Main results

* `FurtherProofs.TautFoliation.IsContactPair.symm`: the two structures may be exchanged.
-/

open Module
open GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {β α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The forms `α` and `α'` are a *contact pair* over `β`: `α` is a contact form of the oriented
manifold `M` and `α'` is one of `-M`, and the differential of `β` is positive on the planes of
both, oriented as in `M`. -/
structure IsContactPair (o : Manifold.Orientation (𝓡 3) M)
    (β α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) : Prop where
  /-- The form `β` is smooth. -/
  isSmoothForm : Manifold.IsSmoothForm (𝓡 3) β
  /-- The first form is contact for the orientation. -/
  isContactForm : Manifold3.IsContactForm o α
  /-- The second form is contact for the opposite orientation. -/
  isContactForm_neg : Manifold3.IsContactForm (-o) α'
  /-- The differential of `β` is positive on the planes of the first form. -/
  isPositiveAt : ∀ x, IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α
    (Manifold.extDeriv (𝓡 3) β)) x
  /-- The differential of `β` is positive on the planes of the second form. -/
  isPositiveAt_neg : ∀ x, IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α'
    (Manifold.extDeriv (𝓡 3) β)) x

/-- If the differential of `β` is positive on the planes of a form, then that of `-β` is so for the
opposite orientation. -/
theorem isPositiveAt_extDeriv_neg {γ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hγ : ∀ x, IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) γ
      (Manifold.extDeriv (𝓡 3) β)) x) (x : M) :
    IsPositiveAt (-o) (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) γ
      (Manifold.extDeriv (𝓡 3) (-β))) x := by
  intro b hb
  obtain ⟨b₀, h₀⟩ := exists_positive_basis o x
  have hdet : b₀.det b < 0 := by
    refine lt_of_le_of_ne (not_lt.1 fun h1 => ?_) (b₀.isUnit_det b).ne_zero
    rw [← Basis.orientation_eq_iff_det_pos, h₀, hb] at h1
    exact Module.Ray.ne_neg_self _ h1
  rw [← neg_one_smul ℝ β, Manifold.extDeriv_smul, Manifold.wedgeOne_smul_right]
  change 0 < (-1 : ℝ) * Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) γ
    (Manifold.extDeriv (𝓡 3) β) x (frame b)
  rw [apply_frame_eq _ b b₀]
  nlinarith [hγ x b₀ h₀]

/-- The contact pair of the opposite orientation. -/
theorem IsContactPair.symm (h : IsContactPair o β α α') : IsContactPair (-o) (-β) α' α :=
  ⟨h.isSmoothForm.neg, h.isContactForm_neg, (Manifold.Orientation.neg_neg o).symm ▸
    h.isContactForm, isPositiveAt_extDeriv_neg h.isPositiveAt_neg,
    isPositiveAt_extDeriv_neg h.isPositiveAt⟩

end FurtherProofs.TautFoliation
