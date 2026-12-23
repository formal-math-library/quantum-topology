import Canon.Knot.Basic
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.ModelTurning
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Knots of the 3-sphere as curves in four-space

The proof about the pretzel knots with two and three crossings treats a knot of the 3-sphere off the
pole as a curve of period one in four-space.  The official knots `Knot.Link` of the 3-sphere have
period `2π`.

## Main result

* `Published3.Links.SphereCurve.isSphereCurve_iff`: the two are the same.
-/

open Metric Real
open scoped Manifold ContDiff

namespace Published3.Links.SphereCurve

/-- The derivative of a curve in four-space vanishes when those of its coordinates do. -/
theorem forall_hasDerivAt_iff {c : ℝ → EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (hc : DifferentiableAt ℝ c t) :
    (∀ i, HasDerivAt (fun s => c s i) 0 t) ↔ deriv c t = 0 := by
  have hi : ∀ i, HasDerivAt (fun s => c s i) (deriv c t i) t := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt
  refine ⟨fun h => ?_, fun h i => ?_⟩
  · ext i
    exact (hi i).unique (h i)
  · have h1 := hi i
    rwa [h] at h1

/-- **Knots of the 3-sphere.**  A curve `c` in four-space is a regular simple closed curve of the
3-sphere off the pole exactly when `c t = K (2π t)` for a knot `K` of the 3-sphere that misses the
pole. -/
theorem isSphereCurve_iff (c : ℝ → EuclideanSpace ℝ (Fin 4)) :
    Canon.PretzelTwoThree.IsSphereCurve c ↔
      (∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        ∀ t, (K 0 (2 * π * t) : EuclideanSpace ℝ (Fin 4)) = c t) ∧ ∀ t, c t 3 ≠ 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hπ : (2 * π) ≠ 0 := by positivity
  constructor
  · intro h
    refine ⟨?_, h.three_ne⟩
    have hS : ∀ t, c t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun t => by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_four]
      simp [h.sq_sum t]
    have hδ : ContDiff ℝ ∞ fun t => c ((2 * π)⁻¹ * t) :=
      h.smooth.comp (contDiff_const.mul contDiff_id)
    let δ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun t => ⟨c ((2 * π)⁻¹ * t), hS _⟩
    have hδ' : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ δ := hδ.contMDiff.codRestrict_sphere fun _ => hS _
    refine ⟨⟨fun _ => δ, fun _ => hδ', fun _ t => Subtype.ext ?_, fun _ t h0 => ?_,
      fun i j s t hst => ⟨Subsingleton.elim i j, ?_⟩⟩, fun t => ?_⟩
    · change c ((2 * π)⁻¹ * (t + 2 * π)) = c ((2 * π)⁻¹ * t)
      rw [mul_add, inv_mul_cancel₀ hπ, h.periodic]
    · have hc := mfderiv_comp t
        ((contMDiff_coe_sphere (m := ∞) (n := 3) (δ t)).mdifferentiableAt (by simp))
        ((hδ' t).mdifferentiableAt (by simp))
      rw [h0, ContinuousLinearMap.comp_zero, mfderiv_eq_fderiv] at hc
      refine h.regular ((2 * π)⁻¹ * t) ((forall_hasDerivAt_iff
        (h.smooth.differentiable (by simp) _)).2 ?_)
      have h1 : deriv (fun t => c ((2 * π)⁻¹ * t)) t = 0 := by
        rw [← fderiv_apply_one_eq_deriv]
        exact DFunLike.congr_fun hc (1 : ℝ)
      rw [deriv_comp_mul_left] at h1
      exact (smul_eq_zero.1 h1).resolve_left (inv_ne_zero hπ)
    · obtain ⟨k, hk⟩ := h.eq_imp _ _ (congrArg Subtype.val hst)
      refine ⟨-k, ?_⟩
      have := congrArg (2 * π * ·) hk
      simp only [mul_add, mul_inv_cancel_left₀ hπ] at this
      push_cast
      linarith
    · change c ((2 * π)⁻¹ * (2 * π * t)) = c t
      rw [inv_mul_cancel_left₀ hπ]
  · rintro ⟨⟨K, hK⟩, h3⟩
    set g : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => (K 0 t : EuclideanSpace ℝ (Fin 4))
    have hg : ContDiff ℝ ∞ g :=
      contMDiff_iff_contDiff.1 ((contMDiff_coe_sphere (n := 3)).comp (K.contMDiff 0))
    obtain rfl : (fun t => g (2 * π * t)) = c := funext hK
    have hc : ContDiff ℝ ∞ fun t => g (2 * π * t) := hg.comp (contDiff_const.mul contDiff_id)
    refine ⟨hc, fun t => ?_, fun t => ?_, h3, fun t h => ?_, fun s t h => ?_⟩
    · simp only [mul_add, mul_one]
      exact congrArg Subtype.val (K.periodic 0 _)
    · have h := mem_sphere_zero_iff_norm.1 (K 0 (2 * π * t)).2
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at h
      simpa using h
    · rw [forall_hasDerivAt_iff (hc.differentiable (by simp) _), deriv_comp_mul_left,
        smul_eq_zero_iff_right hπ] at h
      apply K.mfderiv_ne_zero 0 (2 * π * t)
      have hc := mfderiv_comp (2 * π * t)
        ((contMDiff_coe_sphere (m := ∞) (n := 3) (K 0 (2 * π * t))).mdifferentiableAt (by simp))
        (((K.contMDiff 0) (2 * π * t)).mdifferentiableAt (by simp))
      have h0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) g (2 * π * t) = 0 := by
        rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv, h,
          ContinuousLinearMap.toSpanSingleton_zero]
        rfl
      refine ContinuousLinearMap.ext fun v => injective_mvfderiv_subtypeVal_sphere _ ?_
      exact ((DFunLike.congr_fun (hc.symm.trans h0) v).trans (map_zero _).symm)
    · obtain ⟨-, k, hk⟩ := K.injective (Subtype.ext h : K 0 (2 * π * s) = _)
      refine ⟨-k, mul_left_cancel₀ hπ ?_⟩
      push_cast
      linarith

end Published3.Links.SphereCurve
