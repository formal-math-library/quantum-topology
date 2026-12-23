/-
Products of functions of the time and of functions on the 3-sphere.
-/
import Canon.Lemmas.InstantonFloer.TrivialConnection.FrameSpace
import Canon.Lemmas.InstantonFloer.TrivialConnection.LineEquation

/-!
# Products of functions of the time and functions on the 3-sphere

The operator `d/dt + K₀ + Z` carries a product `k(t) p(x)`, where `p` is an eigenvector of `K₀ + Z`
with the eigenvalue `μ`, to `(k' + μ k)(t) p(x)`.  So it reaches each product `η(t) p(x)` up to
small errors if `μ` is not zero.

## Main definitions

* `SingularInstanton.TrivialConnection.IsFrameSpace.modeMap`: the products.

## Main results

* `SingularInstanton.TrivialConnection.IsFrameSpace.exists_cylinderMap_modeMap`: the solutions.
-/

open scoped Quaternion ContDiff RealInnerProductSpace
open MeasureTheory Metric

noncomputable section

namespace SingularInstanton.TrivialConnection

namespace IsFrameSpace

variable {W : Submodule ℝ (ℍ[ℝ] → ℝ)} (h : IsFrameSpace W)

include h in
/-- The products `η(t) f(x) u` are test functions. -/
theorem mode_mem_testSpace {η : ℝ → ℝ} (hη : η ∈ lineTest) {f : ℍ[ℝ] → ℝ} (hf : f ∈ W)
    (b : Fin 3) : (fun t x => (η t * f x) • imUnit b) ∈ testSpace := by
  refine ⟨?_, fun t x => ?_, tsupport η ×ˢ sphere 0 1, hη.2.isCompact.prod (isCompact_sphere 0 1),
    fun p hp => hp.2, fun t x hx => ?_⟩
  · refine ((hη.1.comp contDiff_fst).contDiffOn.mul ((h.smoothOn f hf).comp contDiffOn_snd
      fun p hp => ?_)).smul contDiffOn_const
    exact mem_sphere_zero_iff_norm.2 (norm_inv_norm_smul hp)
  · show ((η t * f x) • imUnit b).re = 0
    rw [Quaternion.re_smul, re_imUnit, smul_zero]
  · show (η t * f x) • imUnit b = 0
    by_cases hx1 : ‖x‖ = 1
    · rw [image_eq_zero_of_notMem_tsupport fun ht => hx ⟨ht, mem_sphere_zero_iff_norm.2 hx1⟩,
        zero_mul, zero_smul]
    · rw [h.eq_zero f hf x hx1, mul_zero, zero_smul]

/-- The test function `η(t) f(x) u` for the imaginary unit `u`. -/
def modeMap (b : Fin 3) : lineTest →ₗ[ℝ] W →ₗ[ℝ] testSpace :=
  LinearMap.mk₂ ℝ (fun η f => ⟨_, h.mode_mem_testSpace η.2 f.2 b⟩)
    (fun η η' f => testSpace_ext fun t x _ => by
      show ((η.1 t + η'.1 t) * f.1 x) • imUnit b = _
      rw [add_mul, add_smul]
      rfl)
    (fun c η f => testSpace_ext fun t x _ => by
      show ((c * η.1 t) * f.1 x) • imUnit b = _
      rw [mul_assoc, mul_smul]
      rfl)
    (fun η f f' => testSpace_ext fun t x _ => by
      show (η.1 t * (f.1 x + f'.1 x)) • imUnit b = _
      rw [mul_add, add_smul]
      rfl)
    (fun c η f => testSpace_ext fun t x _ => by
      show (η.1 t * (c * f.1 x)) • imUnit b = _
      rw [mul_left_comm, mul_smul]
      rfl)

/-- The derivatives of a product along the frame. -/
theorem frameMap_modeMap (b : Fin 3) (η : lineTest) (a : Fin 3) (f : W) :
    frameMap a (h.modeMap b η f) = h.modeMap b η (h.deriv a f) := testSpace_ext fun t x hx => by
  have h1 := hasDerivAt_comp_frameCurve_of_smoothOn (h.smoothOn f f.2) a hx 0
  rw [frameCurve_zero] at h1
  exact ((h1.const_mul (η.1 t)).smul_const (imUnit b)).deriv

/-- The derivative of a product in the time. -/
theorem timeMap_modeMap (b : Fin 3) {η η' : lineTest} (hη : ∀ t, HasDerivAt η.1 (η'.1 t) t)
    (f : W) : timeMap (h.modeMap b η f) = h.modeMap b η' f := testSpace_ext fun t x _ =>
  (((hη t).mul_const (f.1 x)).smul_const (imUnit b)).deriv

/-- The norm of a product is the product of the norms. -/
theorem inner_modeMap (b : Fin 3) (η : lineTest) (p : W × (Fin 3 → W)) :
    (pairCore testCore).inner (onPairs (h.modeMap b η) p) (onPairs (h.modeMap b η) p) =
      (∫ t, η.1 t ^ 2) * (pairCore h.core.toCore).inner p p := by
  have h1 : ∀ f : W, testCore.inner (h.modeMap b η f) (h.modeMap b η f) =
      (∫ t, η.1 t ^ 2) * h.core.inner f f := fun f => by
    have h2 : ∀ t x, ⟪(h.modeMap b η f).1 t x, (h.modeMap b η f).1 t x⟫ =
        η.1 t ^ 2 * (f.1 x * f.1 x) := fun t x => by
      show ⟪(η.1 t * f.1 x) • imUnit b, (η.1 t * f.1 x) • imUnit b⟫ = _
      rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, norm_imUnit, conj_trivial]
      ring
    have h3 := integral_cylinderMeasure
      (F := fun t x => ⟪(h.modeMap b η f).1 t x, (h.modeMap b η f).1 t x⟫)
      (integrable_inner_testFunctions (h.modeMap b η f).2 (h.modeMap b η f).2)
    refine h3.trans ?_
    rw [← integral_mul_const]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [h2, sphereIntegral, integral_const_mul]
    rfl
  show testCore.inner _ _ + ∑ a, testCore.inner _ _ = _ * (h.core.inner _ _ + ∑ a, h.core.inner _ _)
  rw [mul_add, Finset.mul_sum]
  exact congrArg₂ (· + ·) (h1 p.1) (Finset.sum_congr rfl fun a _ => h1 (p.2 a))

/-- The operator `d/dt + K₀ + Z` reaches the products with eigenvectors up to small errors. -/
theorem exists_cylinderMap_modeMap (b : Fin 3) {μ : ℝ} (hμ : μ ≠ 0) {z₀ : ℝ} {z : Fin 3 → ℝ}
    {p : W × (Fin 3 → W)} (hp : frameSymbol h.deriv z₀ z p = μ • p) (η : lineTest) {δ : ℝ}
    (hδ : 0 < δ) : ∃ k ζ : lineTest, cylinderMap z₀ z (onPairs (h.modeMap b k) p) =
      onPairs (h.modeMap b η) p - onPairs (h.modeMap b ζ) p ∧ ∫ t, ζ.1 t ^ 2 < δ := by
  obtain ⟨k, hk, ζ, hζ, h1, h2⟩ := exists_hasDerivAt_sub hμ η.2 hδ
  refine ⟨⟨k, hk⟩, ⟨ζ, hζ⟩, ?_, h2⟩
  have h3 := h.timeMap_modeMap b (η := ⟨k, hk⟩) (η' := η - ⟨ζ, hζ⟩ - μ • ⟨k, hk⟩) h1
  have h4 : onPairs timeMap (onPairs (h.modeMap b ⟨k, hk⟩) p) =
      onPairs (h.modeMap b (η - ⟨ζ, hζ⟩ - μ • ⟨k, hk⟩)) p :=
    Prod.ext (h3 p.1) (funext fun a => h3 (p.2 a))
  have h5 : onPairs (h.modeMap b (η - ⟨ζ, hζ⟩ - μ • ⟨k, hk⟩)) p = onPairs (h.modeMap b η) p -
      onPairs (h.modeMap b ⟨ζ, hζ⟩) p - μ • onPairs (h.modeMap b ⟨k, hk⟩) p := by
    rw [map_sub, map_sub, map_smul]
    rfl
  rw [cylinderMap, LinearMap.add_apply, h4, h5, frameSymbol_onPairs (h.frameMap_modeMap b _), hp,
    map_smul, sub_add_cancel]

end IsFrameSpace

end SingularInstanton.TrivialConnection
