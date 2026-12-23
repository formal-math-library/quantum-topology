/-
Products of sections of class `L²_1` with maps to the unit circle.
-/
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.SmoothJet
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Spinc

/-!
# Products with maps to the unit circle

If the derivative of a map `g` to the unit circle lies in `L⁴`, the products of `g` with smooth
sections of class `L²_1` which lie in `L⁴` are of class `L²_1`.

## Main results

* `FurtherProofs.MonopoleKnot.norm_gradient_circle`: the length of the derivative of `g`.
* `FurtherProofs.MonopoleKnot.exists_isJet_circle`: the products.
-/

open scoped Manifold ContDiff NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (IsExhaustion)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The action of a multiple of an isometry on one-forms. -/
theorem norm_mapForm {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] {L : V →ₗ[ℝ] V'} {c : ℝ} (hc : 0 ≤ c)
    (hL : ∀ p, ‖L p‖ = ‖p‖ * c) (a : PiLp 2 fun _ : Fin 4 => V) : ‖mapForm 4 L a‖ = ‖a‖ * c := by
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [mapForm_apply, hL, mul_pow]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {g : M → ℂ}

/-- The derivative of a map to the unit circle. -/
theorem gradient_circle (hg : MDifferentiable I 𝓘(ℝ, ℂ) g) (h1 : ∀ x, ‖g x‖ = 1) (x : M) :
    (MetricBundle.trivial T ℂ).gradient g x =
      mapForm 4 ((LinearMap.lsmul ℝ ℂ).flip (Complex.I * g x)) (gaugeForm T g x) :=
  PiLp.ext fun i => (MetricBundle.deriv_trivial i g x).trans
    (frameDeriv_eq_gaugeForm_smul (hg x) (Filter.Eventually.of_forall h1) i)

/-- The length of the derivative of a map to the unit circle. -/
theorem norm_gradient_circle (hg : MDifferentiable I 𝓘(ℝ, ℂ) g) (h1 : ∀ x, ‖g x‖ = 1) (x : M) :
    ‖(MetricBundle.trivial T ℂ).gradient g x‖ = ‖gaugeForm T g x‖ := by
  rw [gradient_circle hg h1, norm_mapForm zero_le_one fun r => ?_, mul_one]
  rw [LinearMap.flip_apply, LinearMap.lsmul_apply, norm_smul, norm_mul, Complex.norm_I, h1, one_mul]

theorem gradient_sub_one (hg : MDifferentiable I 𝓘(ℝ, ℂ) g) :
    (MetricBundle.trivial T ℂ).gradient (fun x => g x - 1) =
      (MetricBundle.trivial T ℂ).gradient g := by
  have h0 : (MetricBundle.trivial T ℂ).gradient (fun _ => (-1 : ℂ)) = 0 := funext fun x =>
    PiLp.ext fun i => (MetricBundle.deriv_trivial i _ x).trans (frameDeriv_fun_const _ _ _ _)
  have h1 : (fun x => g x - 1) = fun x => g x + -1 := funext fun x => sub_eq_add_neg _ _
  funext x
  rw [h1, MetricBundle.gradient_add (MetricBundle.isDiffAt_trivial.2 (hg x))
    (MetricBundle.isDiffAt_trivial.2 mdifferentiableAt_const), h0, Pi.zero_apply, add_zero]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {τ : M → ℝ}

/-- Maps to the unit circle which are near one in `L²`, together with their derivatives. -/
theorem exists_isJet_sub_one (hτ : IsExhaustion T.frame τ) (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g)
    (h1 : ∀ x, ‖g x‖ = 1) {a : ℝ≥0} (h0 : eLpNorm (fun x => g x - 1) 2 T.volume ≤ a)
    (hγ : eLpNorm (gaugeForm T g) 2 T.volume ≤ a) : ∃ L : (MetricBundle.trivial T ℂ).jets,
      (MetricBundle.trivial T ℂ).IsJet L.1 (fun x => g x - 1) ∧ ‖L‖ ≤ 2 * a := by
  have hd : MDifferentiable I 𝓘(ℝ, ℂ) g := hg.mdifferentiable (by simp)
  obtain ⟨L, hL, hLa⟩ := MetricBundle.exists_isJet_of_eLpNorm_le hτ
    (MetricBundle.isSmooth_trivial.2 (hg.sub contMDiff_const)) h0 (b := a) (by
      rw [gradient_sub_one hd]
      exact (eLpNorm_congr_norm_ae (ae_of_all _ (norm_gradient_circle hd h1))).trans_le hγ)
  exact ⟨L, hL, hLa.trans_eq (two_mul _).symm⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {P : ℂ →ₗ[ℝ] V →ₗ[ℝ] V} {f : M → V}

/-- **Products with maps to the unit circle** whose derivative lies in `L⁴`. -/
theorem exists_isJet_circle (hτ : IsExhaustion T.frame τ)
    (hP : IsParallelPairing (MetricBundle.trivial T ℂ) F F P) (hP1 : ∀ z p, ‖P z p‖ = ‖p‖ * ‖z‖)
    (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (h1 : ∀ x, ‖g x‖ = 1) {J : F.jets} (hJ : F.IsJet J.1 f)
    {a b : ℝ≥0} (ha : eLpNorm (gaugeForm T g) 4 T.volume ≤ a) (hb : eLpNorm f 4 T.volume ≤ b) :
    ∃ K : F.jets, F.IsJet K.1 (fun x => P (g x) (f x)) ∧ ‖K‖ ≤ 2 * ‖J‖ + a * b := by
  have hs := hP.isSmooth (MetricBundle.isSmooth_trivial (T := T).2 hg) hJ.isSmooth
  have hd : MDifferentiable I 𝓘(ℝ, ℂ) g := hg.mdifferentiable (by simp)
  have hle (x : M) : ‖F.gradient (fun y => P (g y) (f y)) x‖ ≤
      ‖F.gradient f x‖ + ‖gaugeForm T g x‖ * ‖f x‖ := by
    rw [hP.gradient (MetricBundle.isDiffAt_trivial.2 (hd x)) (hJ.isSmooth.isDiffAt x)]
    refine (norm_add_le _ _).trans_eq (congrArg₂ _ ?_ ?_)
    · rw [norm_mapForm (norm_nonneg _) (hP1 (g x)), h1, mul_one]
    · rw [norm_mapForm (norm_nonneg (f x)) fun z => (hP1 z (f x)).trans (mul_comm _ _),
        norm_gradient_circle hd h1]
  obtain ⟨h2, h3⟩ := hJ.eLpNorm_le
  have hf := hJ.isSmooth.stronglyMeasurable.aestronglyMeasurable (μ := T.volume)
  have hγ : AEStronglyMeasurable (fun x => ‖gaugeForm T g x‖) T.volume := by
    simp only [← norm_gradient_circle hd h1]
    exact (MetricBundle.isSmooth_trivial.2 hg).stronglyMeasurable_gradient.norm.aestronglyMeasurable
  obtain ⟨K, hK, hK1⟩ := MetricBundle.exists_isJet_of_eLpNorm_le hτ hs (a := ‖J‖₊)
    (b := ‖J‖₊ + a * b) ((eLpNorm_congr_norm_ae (ae_of_all _ fun x => by
      rw [hP1, h1, mul_one])).trans_le h2) (by
      have := SeibergWitten.holderTriple_four
      refine (eLpNorm_mono_real hle).trans ((eLpNorm_add_le
        hJ.isSmooth.stronglyMeasurable_gradient.norm.aestronglyMeasurable
        (hγ.mul hf.norm) one_le_two).trans ?_)
      rw [eLpNorm_norm, ENNReal.coe_add, ENNReal.coe_mul]
      refine add_le_add h3 ((eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) hf.norm hγ).trans ?_)
      rw [eLpNorm_norm, eLpNorm_norm]
      exact mul_le_mul' ha hb)
  refine ⟨K, hK, hK1.trans_eq ?_⟩
  push_cast
  ring

end FurtherProofs.MonopoleKnot
