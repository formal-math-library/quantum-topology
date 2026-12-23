/-
Integrals of products with test functions on a punctured surface, in the supremum norm.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.WeakJet
import Canon.Lemmas.FloerApplications.Taubes.Systems.Weighted

/-!
# Integrals of products with test functions

The limits of test functions on a punctured surface in the supremum norm are continuous.  So the
integral of the product with a test function is a continuous linear form on them, and families of
operators on decaying functions can be tested by such integrals.

## Main definition

* `FarFloer.Taubes.testIntegral hX w`: the integral of the product with the test function `w`.

## Main results

* `FarFloer.Taubes.exists_testIntegral_eq`: integrals of decaying functions.
* `FarFloer.Taubes.realisesFamily_integralForms`: families of operators, tested by integrals.
-/

universe u

open Complex EmbeddedContact Filter MeasureTheory Set Topology
open FurtherProofs.InstantonKnot (WeakSpaces)
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X w : v.Domain → ℂ} {G : v.Domain → ℝ} {r δ : ℝ} [CompactSpace v.Domain] [T2Space v.Domain]
  [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X)

/-- Limits of test functions are continuous. -/
theorem continuous_of_mem_values {g : Bounded v.Domain} (hg : g ∈ (testSpace hX).values) :
    Continuous fun z => g z := by
  obtain ⟨x, hx, hxg⟩ := mem_closure_iff_seq_limit.1 hg
  refine (BoundedMap.tendsto_iff.1 hxg).continuous (.of_forall fun n => ?_)
  obtain ⟨f, hf⟩ := hx n
  rw [← hf]
  exact continuous_of_mem_surfaceTests f.2

/-- Test functions are integrable. -/
theorem integrable_of_mem_surfaceTests (hw : w ∈ surfaceTests v) :
    Integrable (fun z : surface v => w z) (surfaceMetric hX).volume :=
  memLp_one_iff_integrable.1 (memLp_of_tsupport_subset hX (continuous_of_mem_surfaceTests hw)
    (fun z hz hzp => notMem_tsupport_iff_eventuallyEq.2 (hw.2 z hzp) hz) 1)

/-- The products of test functions with their limits are integrable. -/
theorem integrable_inner_values (hw : w ∈ surfaceTests v) (g : (testSpace hX).values) :
    Integrable (fun z : surface v => ⟪w z, g.1 z⟫) (surfaceMetric hX).volume := by
  refine ((integrable_of_mem_surfaceTests hX hw).norm.mul_const ‖g‖).mono' ?_
    (.of_forall fun z => ?_)
  · exact (((continuous_of_mem_surfaceTests hw).inner (continuous_of_mem_values hX g.2)).comp
      continuous_subtype_val).aestronglyMeasurable
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((TestSpace.norm_value_le (norm_nonneg g)).1 le_rfl z) (norm_nonneg _))

/-- The integral of the product with a test function. -/
def testIntegral (w : surfaceTests v) : (testSpace hX).values →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun g := ∫ z : surface v, ⟪w.1 z, g.1 z⟫ ∂(surfaceMetric hX).volume
      map_add' f g := by
        rw [← integral_add (integrable_inner_values hX w.2 f) (integrable_inner_values hX w.2 g)]
        exact integral_congr_ae (.of_forall fun z => inner_add_right _ _ _)
      map_smul' c g := by
        rw [← integral_smul]
        exact integral_congr_ae (.of_forall fun z => real_inner_smul_right _ _ _) }
    (∫ z : surface v, ‖w.1 z‖ ∂(surfaceMetric hX).volume) fun g => by
      rw [← integral_mul_const]
      refine norm_integral_le_of_norm_le ((integrable_of_mem_surfaceTests hX w.2).norm.mul_const _)
        (.of_forall fun z => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          ((TestSpace.norm_value_le (norm_nonneg g)).1 le_rfl z) (norm_nonneg _)))

theorem testIntegral_apply (w : surfaceTests v) (g : (testSpace hX).values) :
    testIntegral hX w g = ∫ z : surface v, ⟪w.1 z, g.1 z⟫ ∂(surfaceMetric hX).volume := rfl

theorem norm_testIntegral_le (w : surfaceTests v) :
    ‖testIntegral hX w‖ ≤ ∫ z : surface v, ‖w.1 z‖ ∂(surfaceMetric hX).volume :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ => norm_nonneg _) _

variable (hG : IsHeight v σ (fun _ => -r) G) (hr : 0 < r) (hrδ : r < δ)

omit [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] in
include hG in
/-- The products of test functions with an exponential. -/
theorem exp_smul_mem_surfaceTests (hw : w ∈ surfaceTests v) :
    (fun z => Real.exp (G z) • w z) ∈ surfaceTests v :=
  ⟨(Real.contDiff_exp.contMDiff.comp_contMDiffOn hG.contMDiffOn).smul hw.1, fun p hp =>
    (hw.2 p hp).mono fun z hz => by simp only [hz, Pi.zero_apply, smul_zero]⟩

/-- **Integrals of decaying functions.** -/
theorem exists_testIntegral_eq {q : (v.Domain → ℂ) → ℝ} (hq : q ∈ integralForms hX) :
    ∃ w : surfaceTests v, ∀ f : decayingSpace v σ δ,
      q f = testIntegral hX w ((weightedSpaces hX hG hr hrδ).value f) := by
  obtain ⟨w, hw, rfl⟩ := hq
  refine ⟨⟨_, exp_smul_mem_surfaceTests hG hw⟩,
    fun f => integral_congr_ae (.of_forall fun z => ?_)⟩
  change ⟪w z, f.1 z⟫ = ⟪Real.exp (G z) • w z, Real.exp (-G z) • f.1 z⟫
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_mul]

variable {Λ : Type*} [TopologicalSpace Λ] {I : Set Λ} {T : Λ → v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}

/-- **Families of operators**, tested by integrals. -/
theorem realisesFamily_integralForms (hT : ∀ t ∈ I, IsSurfacePotential v σ l (T t) A)
    (hTc : ∀ t₀ ∈ I, ∀ ε > 0, ∀ᶠ t in 𝓝[I] t₀, ∀ z, ‖T t z - T t₀ z‖ ≤ ε)
    (hA : ∀ p ∈ v.punctures, ∀ c ∈ Ioc 0 δ,
      IsNondegeneratePotential fun t => A p t - c • .id ℝ ℂ) :
    (weightedSpaces hX hG hr hrδ).RealisesFamily (integralForms hX) I
      (fun t => surfaceOperator v X (T t))
        fun t => (testSpace hX).operator (weightedPotential hX hG (T t)) where
  __ := realisesFamily_surfaceOperator hX hT hTc (fun _ _ => hA) hG hr hrδ
  isLinearMap_form q hq := by
    obtain ⟨w, hw⟩ := exists_testIntegral_eq hX hG hr hrδ hq
    exact funext hw ▸ ((testIntegral hX w).toLinearMap ∘ₗ
      (weightedSpaces hX hG hr hrδ).value).isLinear
  continuousOn_form hq J _ n f c u x _ hx hu _ := by
    obtain ⟨w, hw⟩ := exists_testIntegral_eq hX hG hr hrδ hq
    refine (((testIntegral hX w).comp
      (weightedSpaces hX hG hr hrδ).incl).continuous.comp_continuousOn hx).congr fun t ht => ?_
    rw [hw, ← hu t ht]
    rfl

end FarFloer.Taubes
