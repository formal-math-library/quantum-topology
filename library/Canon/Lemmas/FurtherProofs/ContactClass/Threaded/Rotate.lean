/-
Rotating the angle of an open book.
-/
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.TurnedBook
import Mathlib.Analysis.Complex.Isometry
import Mathlib.RingTheory.Complex

/-!
# Rotated open books

If `π` is the angle of an open book, so is `exp (i θ) π`.

## Main results

* `ContactClass.isOpenBook_rotate`: the rotated open book.
-/

open Set Function Filter Topology Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- The discs of a solid torus turned by a fixed angle. -/
def turnDisc (θ : ℝ) : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (rotation (Circle.exp θ)).toContinuousLinearEquiv

/-- The discs are turned. -/
theorem turnDisc_apply (θ : ℝ) (p : ℝ × ℂ) :
    turnDisc θ p = (p.1, Complex.exp (θ * Complex.I) * p.2) := rfl

/-- Turning the discs is smooth. -/
theorem contMDiff_turnDisc (θ : ℝ) : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (turnDisc θ) :=
  (turnDisc θ).contDiff.contMDiff

/-- A tube with turned discs. -/
def turnedTube (T : Knot.Tube L) (θ : ℝ) : Knot.Tube L where
  toFun i p := T i (turnDisc θ p)
  contMDiff' i := by
    have h := (T.contMDiff_self i).comp (contMDiff_turnDisc θ)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h
  periodic' i t w := T.periodic i t _
  mfderiv_injective' i p := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    intro v w hvw
    have h := mfderiv_comp p ((T.contMDiff_self i).mdifferentiable (by simp) (turnDisc θ p))
      ((contMDiff_turnDisc θ).mdifferentiable (by simp) p)
    rw [mfderiv_eq_fderiv, (turnDisc θ).fderiv] at h
    have h' : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ turnDisc θ) p v =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ turnDisc θ) p w := hvw
    rw [h] at h'
    exact (turnDisc θ).injective (T.mfderiv_self_injective i _ h')
  injective' i j s t w w' h := by
    obtain ⟨h1, h2, h3⟩ := T.injective h
    exact ⟨h1, mul_left_cancel₀ (Complex.exp_ne_zero _) h2, h3⟩
  core' i t := by
    rw [turnDisc_apply, mul_zero]
    exact T.core i t

/-- The tube with turned discs is positive if the tube is. -/
theorem preservesOrientation_turnedTube [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {T : Knot.Tube L} (hT : T.PreservesOrientation o) (θ : ℝ) :
    (turnedTube T θ).PreservesOrientation o := fun i p => by
  refine (hT i _).comp (f := turnDisc θ) (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
    ((T.contMDiff_self i).mdifferentiableAt (by simp))
    ((contMDiff_turnDisc θ).mdifferentiableAt (by simp))
  rw [(turnDisc θ).fderiv]
  have h : LinearMap.det ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap
      ((rotation (Circle.exp θ)).toLinearEquiv : ℂ →ₗ[ℝ] ℂ)) = 1 := by
    rw [LinearMap.det_prodMap, LinearMap.det_id, det_rotation, one_mul]
  exact lt_of_lt_of_eq one_pos h.symm

/-- **Rotated open books.** -/
theorem isOpenBook_rotate [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {π : M → ℂ} (h : IsSupportingOpenBook.IsOpenBook o L π)
    (θ : ℝ) :
    IsSupportingOpenBook.IsOpenBook o L fun x => Complex.exp (θ * Complex.I) * π x := by
  obtain ⟨hsm, -, T, hT, hπ⟩ := h
  obtain ⟨H, hH, hadd, ⟨h1, h2, h3, h4⟩, htube⟩ := FarFloer.Contact.exists_pageTurn hsm hπ
  refine IsTurnedBook.isOpenBook (T := turnedTube T (-θ)) (H := H) ⟨fun x hx => ?_, fun x hx => ?_,
    preservesOrientation_turnedTube hT _, fun i t w hw => ?_, hH, hadd,
    ⟨h1, h2, h3, fun t q hq => ?_⟩, fun i p hp u => ?_⟩
  · exact (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun z : ℂ =>
      Complex.exp (θ * Complex.I) * z).contMDiff.contMDiffAt.comp x (hsm x hx).1
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, (hsm x hx).2.1]
  · show Complex.exp (θ * Complex.I) * π (T i (turnDisc (-θ) (t, w))) = _
    rw [turnDisc_apply, hπ _ _ _ (mul_ne_zero (Complex.exp_ne_zero _) hw), norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul, mul_div_assoc, ← mul_assoc, ← Complex.exp_add]
    simp
  · exact (congrArg (Complex.exp (θ * Complex.I) * ·) (h4 t q hq)).trans (mul_left_comm _ _ _)
  · show H u (T i (turnDisc (-θ) p)) = T i (turnDisc (-θ) (p.1, _))
    rw [turnDisc_apply, turnDisc_apply, htube _ _ (by
      rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]), mul_left_comm]

end FurtherProofs.ContactClass
