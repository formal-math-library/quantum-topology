/-
Calculus of gauge transformations of connection forms on `ℝ⁴` and of their rescalings.
-/
import Canon.Lemmas.Gauge.Uhlenbeck.Jets
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Gauge transformations and rescalings

The action of smooth periodic gauge transformations on smooth periodic forms, and the passage from
the unit cube to the unit ball by the map `x ↦ c + ρ x` with `c` the centre of the cube.

## Main results

* `Gauge.Uhlenbeck.gaugeAct_mul`: the action of a product is the composite of the actions.
* `Gauge.Uhlenbeck.GaugeGroup.gaugeAct_mem`: the action keeps the values in the Lie algebra.
* `Gauge.Uhlenbeck.gaugeAct_comp_affine`: the action commutes with rescaling.
* `Gauge.Uhlenbeck.setIntegral_unitBall_comp_affine_le`: the integral over the unit ball of a
  rescaled function is at most `ρ⁻⁴` times the integral over the unit cube.
-/

open MeasureTheory Filter Set
open scoped ContDiff Topology

noncomputable section

namespace Gauge.Uhlenbeck

variable {𝔹 : Type*} [CStarAlgebra 𝔹]

section Derivatives

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The Leibniz rule for partial derivatives. -/
theorem pd_mul {f g : (Fin 4 → ℝ) → 𝔹} {x : Fin 4 → ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin 4) :
    pd j (fun y => f y * g y) x = pd j f x * g x + f x * pd j g x := by
  simp only [pd, fderiv_fun_mul' hf hg]
  simp [add_comm]

/-- The partial derivative of a function composed with `y ↦ c + ρ y`. -/
theorem pd_comp_affine {f : (Fin 4 → ℝ) → W} (hf : Differentiable ℝ f) (c : Fin 4 → ℝ) (ρ : ℝ)
    (j : Fin 4) (x : Fin 4 → ℝ) :
    pd j (fun y => f (c + ρ • y)) x = ρ • pd j f (c + ρ • x) := by
  have h : HasFDerivAt (fun y : Fin 4 → ℝ => c + ρ • y)
      (ρ • ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) x :=
    ((hasFDerivAt_id x).const_smul ρ).const_add c
  rw [pd, (show fderiv ℝ (fun y => f (c + ρ • y)) x = _ from
    ((hf _).hasFDerivAt.comp x h).fderiv)]
  simp [pd]

/-- Two continuously differentiable functions that agree on the closed unit ball have the same
partial derivatives there. -/
theorem pd_eqOn_unitBall {f g : (Fin 4 → ℝ) → W} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (h : EqOn f g unitBall) (j : Fin 4) : EqOn (pd j f) (pd j g) unitBall := by
  have hcf : Continuous (pd j f) := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcg : Continuous (pd j g) := (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  intro x hx
  have hin : ∀ᶠ t in 𝓝[<] (1 : ℝ), pd j f (t • x) = pd j g (t • x) := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have hlt : sqSum (t • x) < 1 := by
      have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
      rw [sqSum_smul]
      calc t ^ 2 * sqSum x ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left hx (sq_nonneg t)
        _ < 1 := by linarith
    have hev : f =ᶠ[𝓝 (t • x)] g :=
      Filter.eventually_of_mem ((isOpen_lt contDiff_sqSum.continuous continuous_const).mem_nhds hlt)
        fun y hy => h (le_of_lt (show sqSum y < 1 from hy))
    simp only [pd, hev.fderiv_eq]
  have hlim : ∀ {F : (Fin 4 → ℝ) → W}, Continuous F →
      Tendsto (fun t : ℝ => F (t • x)) (𝓝[<] (1 : ℝ)) (𝓝 (F x)) := fun hF => by
    have := (hF.comp (continuous_id.smul continuous_const : Continuous fun t : ℝ => t • x)).tendsto
      (1 : ℝ)
    simpa [Function.comp_def] using this.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique ((hlim hcf).congr' hin) (hlim hcg)

/-- Constant functions are smooth and periodic. -/
theorem smoothPeriodic_const (v : W) : SmoothPeriodic fun _ : Fin 4 → ℝ => v :=
  ⟨contDiff_const, fun _ _ => rfl⟩

end Derivatives

/-- Products of smooth periodic functions are smooth and periodic. -/
theorem SmoothPeriodic.mul {f g : (Fin 4 → ℝ) → 𝔹} (hf : SmoothPeriodic f)
    (hg : SmoothPeriodic g) : SmoothPeriodic fun x => f x * g x :=
  ⟨hf.1.mul hg.1, fun x m => by simp [hf.2 x m, hg.2 x m]⟩

/-- The curvature of a smooth periodic form is smooth and periodic. -/
theorem smoothPeriodic_curv {A : Fin 4 → (Fin 4 → ℝ) → 𝔹} (hA : ∀ i, SmoothPeriodic (A i))
    (i j : Fin 4) : SmoothPeriodic (curv A i j) :=
  (((hA j).pd i).sub ((hA i).pd j)).add (((hA i).mul (hA j)).sub ((hA j).mul (hA i)))

/-- The constant gauge transformation `1` acts trivially. -/
theorem gaugeAct_one (A : Fin 4 → (Fin 4 → ℝ) → 𝔹) :
    gaugeAct (fun _ => (1 : 𝔹)) A = A := by
  funext i x
  simp [gaugeAct, pd]

/-- The action of a product of gauge transformations is the composite of the actions. -/
theorem gaugeAct_mul {u v : (Fin 4 → ℝ) → 𝔹} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (huU : ∀ x, u x ∈ unitary 𝔹) (A : Fin 4 → (Fin 4 → ℝ) → 𝔹) :
    gaugeAct (fun x => u x * v x) A = gaugeAct v (gaugeAct u A) := by
  funext i x
  simp only [gaugeAct, pd_mul (hu x) (hv x), star_mul, mul_add, add_mul, mul_assoc]
  rw [← mul_assoc (star (u x)) (u x), Unitary.star_mul_self_of_mem (huU x), one_mul]
  abel

/-- Two forms transformed by the same gauge transformation differ by the conjugate of their
difference. -/
theorem gaugeAct_sub (u : (Fin 4 → ℝ) → 𝔹) (A B : Fin 4 → (Fin 4 → ℝ) → 𝔹) (i : Fin 4)
    (x : Fin 4 → ℝ) :
    gaugeAct u B i x - gaugeAct u A i x = star (u x) * (B i x - A i x) * u x := by
  simp [gaugeAct, mul_sub, sub_mul]

/-- A gauge transformation with values in the group carries a form with values in the Lie algebra
to such a form. -/
theorem GaugeGroup.gaugeAct_mem {G : Submonoid 𝔹} {𝔤 : Submodule ℝ 𝔹} (hG : GaugeGroup G 𝔤)
    {A : Fin 4 → (Fin 4 → ℝ) → 𝔹} {u : (Fin 4 → ℝ) → 𝔹} (hu : Differentiable ℝ u)
    (huG : ∀ x, u x ∈ G) (i : Fin 4) {x : Fin 4 → ℝ} (hA : A i x ∈ 𝔤) :
    gaugeAct u A i x ∈ 𝔤 := by
  refine 𝔤.add_mem (hG.conj_mem _ (huG x) _ hA) ?_
  have hc : HasDerivAt (fun s : ℝ => x + s • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add x
  have hd : HasDerivAt (fun s : ℝ => u (x + s • Pi.single i (1 : ℝ))) (pd i u x) 0 := by
    have h := (hu (x + (0 : ℝ) • Pi.single i (1 : ℝ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
    simpa [Function.comp_def, pd] using h
  simpa using hG.logDeriv_mem _ 0 _ (fun s => huG _) hd

/-- Rescaling commutes with gauge transformations: if `A = ρ • A' (c + ρ ·)` at a point, the same
holds there for the transforms. -/
theorem gaugeAct_comp_affine {u : (Fin 4 → ℝ) → 𝔹} (hu : Differentiable ℝ u)
    {A A' : Fin 4 → (Fin 4 → ℝ) → 𝔹} (c : Fin 4 → ℝ) (ρ : ℝ) (i : Fin 4) {x : Fin 4 → ℝ}
    (h : A i x = ρ • A' i (c + ρ • x)) :
    gaugeAct (fun y => u (c + ρ • y)) A i x = ρ • gaugeAct u A' i (c + ρ • x) := by
  simp only [gaugeAct, pd_comp_affine hu, h, mul_smul_comm, smul_mul_assoc, smul_add]

/-- The closed unit ball is compact. -/
theorem isCompact_unitBall : IsCompact unitBall := by
  refine (isCompact_Icc (a := fun _ : Fin 4 => (-1 : ℝ)) (b := fun _ => 1)).of_isClosed_subset
    (isClosed_le contDiff_sqSum.continuous continuous_const) fun x hx => ?_
  have h : ∀ k, |x k| ≤ 1 := fun k => (sq_le_one_iff_abs_le_one _).1 ((sq_le_sqSum x k).trans hx)
  exact ⟨fun k => (abs_le.1 (h k)).1, fun k => (abs_le.1 (h k)).2⟩

/-- The volume of the unit ball is at most sixteen. -/
theorem volume_real_unitBall_le : volume.real unitBall ≤ 16 := by
  refine (measureReal_mono (s₂ := Icc (fun _ : Fin 4 => (-1 : ℝ)) fun _ => 1)
    (fun x hx => ?_) measure_Icc_lt_top.ne).trans (le_of_eq ?_)
  · have h : ∀ k, |x k| ≤ 1 := fun k =>
      (sq_le_one_iff_abs_le_one _).1 ((sq_le_sqSum x k).trans hx)
    exact ⟨fun k => (abs_le.1 (h k)).1, fun k => (abs_le.1 (h k)).2⟩
  · simp [measureReal_def, Real.volume_Icc_pi]
    norm_num

/-- The integral over the unit ball of a function rescaled by `x ↦ c + ρ x`, `c` the centre of
the cube, is at most `ρ⁻⁴` times the integral over the cube. -/
theorem setIntegral_unitBall_comp_affine_le {h : (Fin 4 → ℝ) → ℝ} (hc : Continuous h)
    (h0 : ∀ x, 0 ≤ h x) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) (1 / 4)) :
    ∫ x in unitBall, h ((fun _ => 1 / 2) + ρ • x) ≤ (ρ ^ 4)⁻¹ * ∫ x in cube, h x := by
  set c : Fin 4 → ℝ := fun _ => 1 / 2 with hcdef
  have hi : Integrable (cube.indicator h) :=
    (integrableOn_cube hc).integrable_indicator measurableSet_cube
  have hi' : Integrable fun x : Fin 4 → ℝ => cube.indicator h (c + ρ • x) :=
    (hi.comp_add_left c).comp_smul hρ.1.ne'
  have hle : ∀ x, unitBall.indicator (fun y => h (c + ρ • y)) x ≤
      cube.indicator h (c + ρ • x) := fun x => by
    by_cases hx : x ∈ unitBall
    · have hmem : c + ρ • x ∈ cube := by
        have hk : ∀ k, -1 ≤ x k ∧ x k ≤ 1 := fun k =>
          abs_le.1 ((sq_le_one_iff_abs_le_one _).1 ((sq_le_sqSum x k).trans hx))
        constructor <;> intro k <;>
          simp only [hcdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            Pi.one_apply] <;> nlinarith [hk k, hρ.1, hρ.2]
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hx]
      exact Set.indicator_nonneg (fun y _ => h0 y) _
  have hm : MeasurableSet (unitBall : Set (Fin 4 → ℝ)) := isCompact_unitBall.isClosed.measurableSet
  have hball : IntegrableOn (fun y => h (c + ρ • y)) unitBall :=
    (hc.comp (by fun_prop)).continuousOn.integrableOn_compact isCompact_unitBall
  calc ∫ x in unitBall, h (c + ρ • x)
      = ∫ x, unitBall.indicator (fun y => h (c + ρ • y)) x := (integral_indicator hm).symm
    _ ≤ ∫ x, cube.indicator h (c + ρ • x) :=
        integral_mono (hball.integrable_indicator hm) hi' hle
    _ = _ := by
        rw [Measure.integral_comp_smul_of_nonneg volume (fun y => cube.indicator h (c + y)) ρ
          (hR := hρ.1.le), Module.finrank_pi, Fintype.card_fin,
          integral_add_left_eq_self (fun y => cube.indicator h y) c,
          integral_indicator measurableSet_cube, smul_eq_mul]

end Gauge.Uhlenbeck
