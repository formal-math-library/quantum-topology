/-
Square integrable sections over the cylinder on the 3-sphere.
-/
import Canon.Lemmas.InstantonFloer.TrivialConnection.Modes
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Square integrable sections over `ℝ × S³`

## Main definitions

* `SingularInstanton.TrivialConnection.toL2`: the class in `L²` of a pair of test functions.

## Main results

* `SingularInstanton.TrivialConnection.norm_toL2_le`: the operator `d/dt + K₀ + Z` is bounded below.
-/

open scoped Quaternion ContDiff RealInnerProductSpace
open MeasureTheory Metric

noncomputable section

namespace SingularInstanton.TrivialConnection

/-- The path of pairs with the components `p`. -/
def testPath (p : testSpace × (Fin 3 → testSpace)) : PairPath :=
  fun t => (p.1.1 t, fun a => (p.2 a).1 t)

/-- It is a smooth section with compact support. -/
theorem testPath_mem (p : testSpace × (Fin 3 → testSpace)) : testPath p ∈ testPairs (sphere 0 1) :=
  ⟨p.1.2, fun a => (p.2 a).2⟩

/-- The inner product of pairs of test functions as an integral over the cylinder. -/
theorem inner_eq_integralAgainst (p : testSpace × (Fin 3 → testSpace)) :
    (pairCore testCore).inner p p = integralAgainst (testPath p) (testPath p) :=
  (integralAgainst_eq_pairing (testPath_mem p) (testPath_mem p)).symm

/-- Test functions are square integrable. -/
theorem memLp_of_mem_testSpace {f : ℝ → ℍ[ℝ] → ℍ[ℝ]} (hf : f ∈ testSpace) :
    MemLp (fun q : ℝ × EuclideanSpace ℝ (Fin 4) => f q.1 (toQuaternion q.2)) 2 cylinderMeasure := by
  refine (memLp_two_iff_integrable_sq_norm (exists_bound_testFunction hf).1).2 ?_
  simpa only [real_inner_self_eq_norm_sq] using integrable_inner_testFunctions hf hf

/-- Pairs of test functions are square integrable. -/
theorem memLp_valueAt (p : testSpace × (Fin 3 → testSpace)) :
    MemLp (valueAt (testPath p)) 2 cylinderMeasure :=
  memLp_prod_iff.2 ⟨memLp_of_mem_testSpace p.1.2,
    memLp_pi_iff.2 fun a => memLp_of_mem_testSpace (p.2 a).2⟩

/-- The class in `L²` of a pair of test functions. -/
def toL2 : (testSpace × (Fin 3 → testSpace)) →ₗ[ℝ]
    Lp (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 2 cylinderMeasure where
  toFun p := (memLp_valueAt p).toLp
  map_add' p p' := (memLp_valueAt p).toLp_add (memLp_valueAt p')
  map_smul' c p := (memLp_valueAt p).toLp_const_smul c

/-- The norm on the values is equivalent to that for the inner product by components. -/
theorem valueInner_self_bounds (v : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) :
    ‖v‖ ^ 2 ≤ valueInner v v ∧ valueInner v v ≤ 4 * ‖v‖ ^ 2 := by
  have h0 : valueInner v v = ‖v.1‖ ^ 2 + ∑ a, ‖v.2 a‖ ^ 2 := by
    simp only [valueInner, real_inner_self_eq_norm_sq]
  constructor
  · have h1 : ‖v.1‖ ^ 2 ≤ valueInner v v :=
      h0 ▸ le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => sq_nonneg _)
    have h2 : ∀ a, ‖v.2 a‖ ^ 2 ≤ valueInner v v := fun a => h0 ▸ le_add_of_nonneg_of_le
      (sq_nonneg _) (Finset.single_le_sum (fun a _ => sq_nonneg ‖v.2 a‖) (Finset.mem_univ a))
    have h3 : ‖v‖ ≤ Real.sqrt (valueInner v v) := max_le (Real.le_sqrt_of_sq_le h1)
      ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun a => Real.le_sqrt_of_sq_le (h2 a))
    exact (pow_le_pow_left₀ (norm_nonneg v) h3 2).trans_eq
      (Real.sq_sqrt ((sq_nonneg _).trans h1))
  · linarith [le_abs_self (valueInner v v), abs_valueInner_le v v]

/-- The norm of `L²` is equivalent to that for the inner product by components. -/
theorem eLpNorm_sq_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (v : X → ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) :
    eLpNorm v 2 μ ^ 2 ≤ ∫⁻ q, ENNReal.ofReal (valueInner (v q) (v q)) ∂μ ∧
      ∫⁻ q, ENNReal.ofReal (valueInner (v q) (v q)) ∂μ ≤ 4 * eLpNorm v 2 μ ^ 2 := by
  have h1 : eLpNorm v 2 μ ^ 2 = ∫⁻ q, ENNReal.ofReal (‖v q‖ ^ 2) ∂μ := by
    simpa [ENNReal.ofReal_pow] using
      eLpNorm_nnreal_pow_eq_lintegral (f := v) (μ := μ) (p := 2) two_ne_zero
  rw [h1, ← lintegral_const_mul' _ _ (by simp)]
  refine ⟨lintegral_mono fun q => ENNReal.ofReal_le_ofReal (valueInner_self_bounds _).1,
    lintegral_mono fun q => ?_⟩
  rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (valueInner_self_bounds _).2

/-- The norm in `L²` of pairs of test functions is equivalent to that for their inner product. -/
theorem norm_toL2_sq_le (p : testSpace × (Fin 3 → testSpace)) :
    ‖toL2 p‖ ^ 2 ≤ (pairCore testCore).inner p p ∧
      (pairCore testCore).inner p p ≤ 4 * ‖toL2 p‖ ^ 2 := by
  have hm := memLp_valueAt p
  obtain ⟨h1, h2⟩ := eLpNorm_sq_le (μ := cylinderMeasure) (valueAt (testPath p))
  have h3 : (pairCore testCore).inner p p =
      (∫⁻ q, ENNReal.ofReal (valueInner (valueAt (testPath p) q) (valueAt (testPath p) q))
        ∂cylinderMeasure).toReal := by
    rw [inner_eq_integralAgainst, integralAgainst_eq]
    refine integral_eq_lintegral_of_nonneg_ae (.of_forall fun q =>
      (sq_nonneg _).trans (valueInner_self_bounds _).1) ?_
    have hc : Continuous fun v : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) => valueInner v v := by
      unfold valueInner
      fun_prop
    exact hc.comp_aestronglyMeasurable hm.1
  have h4 : ‖toL2 p‖ ^ 2 = (eLpNorm (valueAt (testPath p)) 2 cylinderMeasure ^ 2).toReal := by
    rw [ENNReal.toReal_pow]
    exact congrArg (· ^ 2) (Lp.norm_toLp _ hm)
  have h5 : 4 * eLpNorm (valueAt (testPath p)) 2 cylinderMeasure ^ 2 ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top hm.2.ne)
  rw [h3, h4]
  refine ⟨ENNReal.toReal_mono (ne_top_of_le_ne_top h5 h2) h1, ?_⟩
  simpa using ENNReal.toReal_mono h5 h2

/-- The operator `d/dt + K₀ + Z` is bounded below in the norm of `L²`. -/
theorem norm_toL2_le {δ z₀ : ℝ} {z : Fin 3 → ℝ} (h0 : 0 < δ) (h3 : δ < 3 / 2)
    (hz₀ : |3 / 2 + z₀| ≤ 3 / 2 - δ) (hz : ∀ a, |3 / 2 + z a| ≤ 3 / 2 - δ)
    (p : testSpace × (Fin 3 → testSpace)) : ‖toL2 p‖ ≤ 2 / δ * ‖toL2 (cylinderMap z₀ z p)‖ := by
  have h1 := le_inner_cylinderMap h0.le h3 hz₀ hz p
  have h2 := (norm_toL2_sq_le p).1
  have h4 := (norm_toL2_sq_le (cylinderMap z₀ z p)).2
  have h5 : (δ * ‖toL2 p‖) ^ 2 ≤ (2 * ‖toL2 (cylinderMap z₀ z p)‖) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg δ)]
  have h6 := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h5
  rw [div_mul_eq_mul_div, le_div_iff₀ h0]
  linarith

end SingularInstanton.TrivialConnection
