/-
A continuous disc that is not differentiable at its centre.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.BareDiscs

/-!
# The cube root of the radius

The disc `z ↦ (z / |z|^(2/3), 0, 0)` with boundary on the Lagrangian cylinder is not differentiable
at its centre, and at each point its derivative is zero or injective.
-/

open Set
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace SkeinCount.DiscMaps

open Canon.Models.CayleyDisc SkeinsOnBranes
open StatementNotions.BareHolomorphicCurve (scale_ne_zero)

/-- The complex number with the direction of `z` and the cube root of its modulus. -/
def radialRoot (z : ℂ) : ℂ := (‖z‖ ^ (3⁻¹ : ℝ) / ‖z‖ : ℝ) * z

/-- The absolute value of the radial root. -/
theorem norm_radialRoot (z : ℂ) : ‖radialRoot z‖ = ‖z‖ ^ (3⁻¹ : ℝ) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [radialRoot]
  · rw [radialRoot, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz)]

/-- A number is its radial root times the square of the modulus of the root. -/
theorem normSq_mul_radialRoot (z : ℂ) :
    radialRoot z * conj (radialRoot z) * radialRoot z = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [radialRoot]
  · have h : (‖z‖ ^ (3⁻¹ : ℝ)) ^ 3 = ‖z‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z)]
      norm_num
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_radialRoot, radialRoot, ← mul_assoc,
      ← Complex.ofReal_mul, ← mul_div_assoc, ← pow_succ, h, div_self (norm_ne_zero_iff.2 hz),
      Complex.ofReal_one, one_mul]

/-- The radial root is continuous, also at the origin. -/
theorem continuous_radialRoot : Continuous radialRoot := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · rw [ContinuousAt, show radialRoot 0 = 0 by simp [radialRoot],
      tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_radialRoot]
    have h : Continuous fun z : ℂ => ‖z‖ ^ (3⁻¹ : ℝ) :=
      continuous_norm.rpow_const fun _ => Or.inr (by norm_num)
    simpa using h.tendsto 0
  · have h : ContinuousAt (fun z : ℂ => ‖z‖ ^ (3⁻¹ : ℝ) / ‖z‖) z :=
      (continuous_norm.continuousAt.rpow_const (Or.inr (by norm_num))).div
        continuous_norm.continuousAt (norm_ne_zero_iff.2 hz)
    exact (Complex.continuous_ofReal.continuousAt.comp h).mul continuousAt_id

/-- The disc `z ↦ (z / |z|^(2/3), 0, 0)`. -/
abbrev rootDisc : BareMap cylinder :=
  discMap (fun p => radialRoot (val p)) (continuous_radialRoot.comp continuous_val)
    (fun p hp => by rw [norm_radialRoot, hp, Real.one_rpow]) fun c => by
      obtain ⟨p, hp⟩ := exists_val_ne (c * conj c * c)
      exact ⟨p, fun h => hp (by rw [← h, normSq_mul_radialRoot])⟩

/-- The inclusion of the disc in the plane is a smooth function of the root disc. -/
theorem scale_mul_planeEquiv {p : Surface} (v : EuclideanSpace ℝ (Fin 2))
    (hd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) rootDisc.toFun p) :
    Disc.scale (Disc.index p) (val p) * Disc.planeEquiv v =
      fderiv ℝ (fun x : Fin 3 → ℂ => x 0 * conj (x 0) * x 0) (rootDisc.toFun p)
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) rootDisc.toFun p v) := by
  have hg : Differentiable ℝ fun x : Fin 3 → ℂ => x 0 * conj (x 0) * x 0 := by
    have h : Differentiable ℝ fun z : ℂ => conj z := Complex.conjCLE.differentiable
    fun_prop
  have h1 : val = (fun x : Fin 3 → ℂ => x 0 * conj (x 0) * x 0) ∘ rootDisc.toFun :=
    funext fun q => by
      change val q = axis _ 0 * conj (axis _ 0) * axis _ 0
      simp [axis, normSq_mul_radialRoot]
  have h2 := mfderiv_comp p (hg (rootDisc.toFun p)).mdifferentiableAt hd
  rw [← h1, mfderiv_eq_fderiv] at h2
  exact (Disc.mfderiv_val p v).symm.trans (DFunLike.congr_fun h2 v)

/-- At each point the derivative of the root disc is zero or injective. -/
theorem eq_zero_of_mfderiv_rootDisc {p : Surface} {v : EuclideanSpace ℝ (Fin 2)}
    (hd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) rootDisc.toFun p)
    (h : mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) rootDisc.toFun p v = 0) : v = 0 := by
  have h1 := (scale_mul_planeEquiv v hd).trans ((congrArg _ h).trans (map_zero (fderiv ℝ _ _)))
  exact Disc.planeEquiv.map_eq_zero_iff.1 ((mul_eq_zero.1 h1).resolve_left (scale_ne_zero p))

/-- The root disc is not differentiable at its centre. -/
theorem not_mdifferentiableAt_rootDisc :
    ¬MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) rootDisc.toFun Disc.middle := fun hd => by
  have h1 := scale_mul_planeEquiv (Disc.planeEquiv.symm 1) hd
  have h2 : rootDisc.toFun Disc.middle = 0 := by
    change axis (radialRoot (val Disc.middle)) = 0
    simp [Disc.val_middle, radialRoot]
  have h3 : fderiv ℝ (fun x : Fin 3 → ℂ => x 0 * conj (x 0) * x 0) 0 = 0 := by
    have h4 : HasFDerivAt (𝕜 := ℝ) (fun x : Fin 3 → ℂ => x 0)
        (.proj 0 : (Fin 3 → ℂ) →L[ℝ] ℂ) 0 :=
      (.proj 0 : (Fin 3 → ℂ) →L[ℝ] ℂ).hasFDerivAt
    have h5 := (h4.mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp (0 : Fin 3 → ℂ) h4)).mul h4
    exact h5.fderiv.trans (by ext; simp)
  rw [h2, h3] at h1
  refine mul_ne_zero (scale_ne_zero Disc.middle) ?_ (h1.trans rfl)
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact one_ne_zero

end SkeinCount.DiscMaps
