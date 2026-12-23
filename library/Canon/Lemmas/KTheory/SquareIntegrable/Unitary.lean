/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.StrongFamily
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Unitary operators on square integrable functions

A measurable family of unitary operators on a separable Hilbert space `H` multiplies the square
integrable `H`-valued functions unitarily, and continuously in a parameter when almost every
value is continuous in it.  A measure preserving bijection composes unitarily.

## Main results

* `MeasureTheory.multiplier`: the multiplication by a measurable family of unitary operators.
* `MeasureTheory.isStrongOn_multiplier`: its continuity in a parameter.
* `MeasureTheory.compUnitary`: the composition with a measure preserving bijection.
-/

open Filter MeasureTheory KTheory
open scoped Topology ENNReal

noncomputable section

namespace MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SecondCountableTopology H] {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A family of unitary operators whose values and adjoint values at each vector are measurable. -/
structure IsMeasurableFamily (m : Ω → unitary (H →L[ℂ] H)) : Prop where
  /-- The values are measurable. -/
  apply : ∀ v : H, StronglyMeasurable fun ω => (m ω : H →L[ℂ] H) v
  /-- The adjoint values are measurable. -/
  star_apply : ∀ v : H, StronglyMeasurable fun ω => (star (m ω) : H →L[ℂ] H) v

/-- The pointwise values on a measurable function are measurable. -/
theorem IsMeasurableFamily.comp_apply {m : Ω → unitary (H →L[ℂ] H)} (hm : IsMeasurableFamily m)
    {g : Ω → H} (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun ω => (m ω : H →L[ℂ] H) (g ω)) μ := by
  borelize H
  have hu := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun (v : H) ω => (m ω : H →L[ℂ] H) v) (fun ω => (m ω : H →L[ℂ] H).continuous) hm.apply
  refine ⟨fun ω => (m ω : H →L[ℂ] H) (hg.mk g ω),
    hu.comp_measurable (hg.stronglyMeasurable_mk.measurable.prodMk measurable_id), ?_⟩
  filter_upwards [hg.ae_eq_mk] with ω hω
  rw [hω]

omit [SecondCountableTopology H] in
/-- The adjoint family is measurable. -/
theorem IsMeasurableFamily.star {m : Ω → unitary (H →L[ℂ] H)} (hm : IsMeasurableFamily m) :
    IsMeasurableFamily fun ω => star (m ω) :=
  ⟨hm.star_apply, fun v => by simpa using hm.apply v⟩

omit [SecondCountableTopology H] in
/-- A constant family is measurable. -/
theorem isMeasurableFamily_const (u : unitary (H →L[ℂ] H)) :
    IsMeasurableFamily fun _ : Ω => u :=
  ⟨fun _ => stronglyMeasurable_const, fun _ => stronglyMeasurable_const⟩

/-- The pointwise values on a square integrable function are square integrable. -/
theorem IsMeasurableFamily.memLp_apply {m : Ω → unitary (H →L[ℂ] H)} (hm : IsMeasurableFamily m)
    (ξ : Lp H 2 μ) : MemLp (fun ω => (m ω : H →L[ℂ] H) (ξ ω)) 2 μ :=
  (Lp.memLp ξ).of_le (hm.comp_apply (Lp.aestronglyMeasurable ξ))
    (Eventually.of_forall fun ω => (Unitary.norm_map (m ω) (ξ ω)).le)

/-- The linear map of multiplication by a measurable family of unitary operators. -/
def multiplierLinear {m : Ω → unitary (H →L[ℂ] H)} (hm : IsMeasurableFamily m) :
    Lp H 2 μ →L[ℂ] Lp H 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun ξ => (hm.memLp_apply ξ).toLp _
      map_add' := fun ξ η => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add ξ η] with ω hω
        simp only [hω, Pi.add_apply, map_add]
      map_smul' := fun c ξ => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c ξ] with ω hω
        simp only [hω, Pi.smul_apply, map_smul] }
    1 fun ξ => by
      rw [one_mul]
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [(hm.memLp_apply ξ).coeFn_toLp] with ω hω
      change ‖((hm.memLp_apply ξ).toLp _ : Ω → H) ω‖ ≤ _
      rw [hω, Unitary.norm_map]

/-- The values of the multiplication. -/
theorem coeFn_multiplierLinear {m : Ω → unitary (H →L[ℂ] H)} (hm : IsMeasurableFamily m)
    (ξ : Lp H 2 μ) :
    multiplierLinear hm ξ =ᵐ[μ] fun ω => (m ω : H →L[ℂ] H) (ξ ω) :=
  (hm.memLp_apply ξ).coeFn_toLp

/-- A linear map that preserves inner products and has a right inverse is unitary. -/
theorem mem_unitary_of_inner_map {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {T S : E →L[ℂ] E} (hin : ∀ x y, inner ℂ (T x) (T y) = inner ℂ x y)
    (hTS : ∀ x, T (S x) = x) : T ∈ unitary (E →L[ℂ] E) := by
  have h : ContinuousLinearMap.adjoint T = S := ContinuousLinearMap.ext fun y =>
    ext_inner_left ℂ fun x => by
      rw [ContinuousLinearMap.adjoint_inner_right, ← hin x (S y), hTS]
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, h]
  refine ⟨ContinuousLinearMap.ext fun x => ?_, ContinuousLinearMap.ext fun x => hTS x⟩
  refine ext_inner_left ℂ fun y => ?_
  rw [mul_apply_eq_comp, one_apply_eq_self, ← hin y (S (T x)), hTS, hin]

/-- **The multiplication by a measurable family of unitary operators.** -/
def multiplier {m : Ω → unitary (H →L[ℂ] H)} (hm : IsMeasurableFamily m) :
    unitary (Lp H 2 μ →L[ℂ] Lp H 2 μ) :=
  ⟨multiplierLinear hm, mem_unitary_of_inner_map (S := multiplierLinear hm.star)
    (fun x y => by
      rw [L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_multiplierLinear hm x, coeFn_multiplierLinear hm y] with ω hx hy
      rw [hx, hy, Unitary.inner_map_map])
    fun ξ => Lp.ext (by
      filter_upwards [coeFn_multiplierLinear hm (multiplierLinear hm.star ξ),
        coeFn_multiplierLinear hm.star ξ] with ω h₁ h₂
      rw [h₁, h₂, Unitary.coe_star, apply_star_apply])⟩

/-- The values of the unitary multiplication. -/
theorem coeFn_multiplier {m : Ω → unitary (H →L[ℂ] H)} (hm : IsMeasurableFamily m)
    (ξ : Lp H 2 μ) :
    ((multiplier hm : unitary (Lp H 2 μ →L[ℂ] Lp H 2 μ)) : Lp H 2 μ →L[ℂ] Lp H 2 μ) ξ =ᵐ[μ] fun ω => (m ω : H →L[ℂ] H) (ξ ω) :=
  coeFn_multiplierLinear hm ξ

variable [TopologicalSpace X]

/-- **Multiplications are strongly continuous** in a parameter when almost every value is
continuous in it. -/
theorem isStrongOn_multiplier [FirstCountableTopology X] {s : Set X}
    {m : X → Ω → unitary (H →L[ℂ] H)} (hm : ∀ x, IsMeasurableFamily (m x))
    (hc : ∀ x₀ ∈ s, ∀ᵐ ω ∂μ, ∀ v : H,
      ContinuousWithinAt (fun x => (m x ω : H →L[ℂ] H) v) s x₀) :
    IsStrongOn (fun x => (multiplier (hm x) : unitary (Lp H 2 μ →L[ℂ] Lp H 2 μ))) s := by
  intro ξ x₀ hx₀
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 ?_
  have h2 : ∀ g : Ω → H, AEStronglyMeasurable g μ → eLpNorm g 2 μ =
      (∫⁻ ω, ‖g ω‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := fun g _ => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    norm_num
  have hmeas : ∀ x, AEStronglyMeasurable
      (fun ω => (m x ω : H →L[ℂ] H) (ξ ω) - (m x₀ ω : H →L[ℂ] H) (ξ ω)) μ := fun x =>
    ((hm x).comp_apply (Lp.aestronglyMeasurable ξ)).sub
      ((hm x₀).comp_apply (Lp.aestronglyMeasurable ξ))
  have hlim : Tendsto
      (fun x => ∫⁻ ω, ‖(m x ω : H →L[ℂ] H) (ξ ω) - (m x₀ ω : H →L[ℂ] H) (ξ ω)‖ₑ ^ (2 : ℝ) ∂μ)
      (𝓝[s] x₀) (𝓝 0) := by
    rw [← lintegral_zero (μ := μ)]
    refine tendsto_lintegral_filter_of_dominated_convergence'
      (fun ω => (2 * ‖ξ ω‖ₑ) ^ (2 : ℝ))
      (Eventually.of_forall fun x => (hmeas x).enorm.pow_const _)
      (Eventually.of_forall fun x => Eventually.of_forall fun ω => ?_) ?_ ?_
    · refine ENNReal.rpow_le_rpow (enorm_sub_le.trans ?_) (by norm_num)
      rw [two_mul]
      refine add_le_add (le_of_eq ?_) (le_of_eq ?_) <;>
        simp [← ofReal_norm, Unitary.norm_map]
    · simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 2 by norm_num)]
      rw [lintegral_const_mul' _ _ (by norm_num)]
      refine ENNReal.mul_ne_top (by norm_num) ?_
      have h := Lp.eLpNorm_lt_top ξ
      rw [h2 _ (Lp.aestronglyMeasurable ξ)] at h
      exact fun htop => by
        rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h
        exact lt_irrefl _ h
    · filter_upwards [hc x₀ hx₀] with ω hω
      have h1 := tendsto_iff_norm_sub_tendsto_zero.1 (hω (ξ ω))
      have h3 := ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto (0 : ℝ≥0∞)).comp
        (ENNReal.tendsto_ofReal h1 |>.trans (by rw [ENNReal.ofReal_zero]))
      simpa [Function.comp_def, ← ofReal_norm] using h3
  have h0 := ((ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0).comp hlim
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h0
  refine h0.congr fun x => ?_
  rw [Function.comp_apply, ← h2 _ (hmeas x)]
  refine eLpNorm_congr_ae ?_
  filter_upwards [coeFn_multiplier (hm x) ξ, coeFn_multiplier (hm x₀) ξ] with ω h₁ h₂
  simp only [Pi.sub_apply]
  rw [h₁, h₂]

omit [SecondCountableTopology H] in
/-- The composition with a measure preserving bijection, as a unitary operator. -/
def compUnitary {f f' : Ω → Ω} (hf : MeasurePreserving f μ μ) (hf' : MeasurePreserving f' μ μ)
    (h : ∀ ω, f' (f ω) = ω) : unitary (Lp H 2 μ →L[ℂ] Lp H 2 μ) :=
  ⟨(Lp.compMeasurePreservingₗᵢ ℂ f hf).toContinuousLinearMap,
    mem_unitary_of_inner_map (S := (Lp.compMeasurePreservingₗᵢ ℂ f' hf').toContinuousLinearMap)
      (fun x y => (Lp.compMeasurePreservingₗᵢ ℂ f hf).inner_map_map x y)
      fun ξ => Lp.ext (by
        change Lp.compMeasurePreserving f hf (Lp.compMeasurePreserving f' hf' ξ) =ᵐ[μ] ξ
        filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving f' hf' ξ) hf,
          hf.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving ξ hf')] with ω h₁ h₂
        rw [h₁, Function.comp_apply, h₂, Function.comp_apply, h])⟩

omit [SecondCountableTopology H] in
/-- The values of the composition. -/
theorem coeFn_compUnitary {f f' : Ω → Ω} (hf : MeasurePreserving f μ μ)
    (hf' : MeasurePreserving f' μ μ) (h : ∀ ω, f' (f ω) = ω) (ξ : Lp H 2 μ) :
    ((compUnitary hf hf' h : unitary (Lp H 2 μ →L[ℂ] Lp H 2 μ)) : Lp H 2 μ →L[ℂ] Lp H 2 μ) ξ =ᵐ[μ] fun ω => ξ (f ω) :=
  Lp.coeFn_compMeasurePreserving ξ hf

omit [SecondCountableTopology H] in
/-- **Compositions are strongly continuous** in a continuous family of continuous bijections. -/
theorem isStrongOn_compUnitary [TopologicalSpace Ω] [BorelSpace Ω] [R1Space Ω]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] {f f' : X → Ω → Ω}
    (hc : Continuous fun q : X × Ω => f q.1 q.2) (hf : ∀ x, MeasurePreserving (f x) μ μ)
    (hf' : ∀ x, MeasurePreserving (f' x) μ μ) (h : ∀ x ω, f' x (f x ω) = ω) (s : Set X) :
    IsStrongOn (fun x => (compUnitary (hf x) (hf' x) (h x) :
      unitary (Lp H 2 μ →L[ℂ] Lp H 2 μ))) s := fun ξ => by
  let g : C(X, C(Ω, Ω)) := (ContinuousMap.mk _ hc).curry
  exact (Continuous.compMeasurePreservingLp (continuous_const (y := ξ)) g.continuous hf
    (by norm_num)).continuousOn

end MeasureTheory
