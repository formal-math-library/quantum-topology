/-
Limits of approximate solutions on orbifolds with ends have smooth transforms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Green
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.CurvatureBound
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndPairs
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SliceLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.EndGap
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.ClassGap
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.SliceSolution
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.SlowCutoff
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Ends

/-!
# Limits of approximate solutions on orbifolds with ends

Let a connection be equal to irreducible critical connections of the slices far out.  Add to it
forms with compact support which converge uniformly and are a Cauchy sequence in `L²_2`, and let the
left side of the perturbed equation of anti-self-duality tend to zero in `L²`.  Then the limit has a
smooth transform, which solves the equation and has the same limits at the ends.

The curvatures of the approximate solutions need not be bounded by one constant, but they are so up
to forms which are bounded in `L⁴`, and this is enough for the estimates in a slice.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_forall_hasGap`: connections near one with
  irreducible limits have a gap, with one constant.
* `FurtherProofs.Orbifold.Perturbation.exists_isSolution_of_tendstoUniformly`: **smooth
  transforms of limits.**
-/

open scoped Quaternion ENNReal NNReal Topology
open Set MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace formBracket norm_le_sum_norm norm_lie_le selfDualForm)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (isDiracSymbol_valueSymbol toForm valueSymbol)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- Uniform limits of a Cauchy sequence in `L²` are limits in `L²` and in `L⁴`. -/
private theorem tendsto_eLpNorm_sub {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] {b : ℕ → X → V} {b₀ : X → V} (hb : ∀ n, AEStronglyMeasurable (b n) μ)
    (h0 : TendstoUniformly b b₀ atTop)
    (h2 : Tendsto (fun n : ℕ × ℕ => eLpNorm (b n.1 - b n.2) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (b₀ - b n) 2 μ) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (b₀ - b n) 4 μ) atTop (𝓝 0) := by
  have h3 : Tendsto (fun n => eLpNorm (b₀ - b n) 2 μ) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun c hc => ?_
    obtain ⟨l, hl⟩ := eventually_atTop_prod_self'.1 (ENNReal.tendsto_nhds_zero.1 h2 c hc)
    filter_upwards [eventually_ge_atTop l] with n hn
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun k => b k - b n)
      (fun k => (hb k).sub (hb n)) _ (ae_of_all _ fun x =>
        (h0.tendsto_at x).sub_const (b n x))).trans ?_
    refine liminf_le_of_le (by isBoundedDefault) fun d hd => ?_
    obtain ⟨k, hk, hkl⟩ := (hd.and (eventually_ge_atTop l)).exists
    exact hk.trans (hl k hkl n hn)
  refine ⟨h3, ENNReal.tendsto_nhds_zero.2 fun c hc => ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.1 h0 1 one_pos,
    h3.eventually_le_const (ENNReal.pow_pos hc 2)] with n h4 h5
  refine (ENNReal.pow_le_pow_left_iff four_ne_zero).1 ?_
  calc eLpNorm (b₀ - b n) 4 μ ^ 4 = ∫⁻ x, ‖(b₀ - b n) x‖ₑ ^ 4 ∂μ :=
        PropertyP.eLpNorm_pow_eq_lintegral _ _ 4
    _ ≤ ∫⁻ x, ‖(b₀ - b n) x‖ₑ ^ 2 ∂μ := lintegral_mono fun x => by
        refine pow_le_pow_right_of_le_one' ?_ (by norm_num)
        rw [← ofReal_norm, ENNReal.ofReal_le_one]
        exact (dist_eq_norm (b₀ x) (b n x)).symm.trans_le (h4 x).le
    _ = eLpNorm (b₀ - b n) 2 μ ^ 2 := (PropertyP.eLpNorm_pow_eq_lintegral _ _ 2).symm
    _ ≤ (c ^ 2) ^ 2 := pow_le_pow_left' h5 2
    _ = c ^ 4 := (pow_mul c 2 2).symm

namespace QuaternionBundle

variable {A a : M → FormSpace} {S C κ : ℝ≥0}

/-- The bracket of the curvature and a section, if the curvature is bounded up to a function in
`L⁴`. -/
private theorem eLpNorm_curvatureBracket_le {η : M → ℍ[ℝ]} {ζ : M → FormSpace}
    (hη : F.IsCovariantJet A η ζ) (hS : T.IsSobolevPiece univ S) (hA : ∀ x i, (A x i).re = 0)
    (hC : eLpNorm η 2 T.volume ≤ C * eLpNorm ζ 2 T.volume) {L : ℝ≥0} {f : M → ℝ}
    (hf : AEStronglyMeasurable f T.volume)
    (hL : ∀ i x, ‖F.selfDualCurvature A i x‖ ≤ L + ‖f x‖) (hκ : eLpNorm f 4 T.volume ≤ κ) :
    eLpNorm (F.curvatureBracket A η) 2 T.volume ≤
      (6 * (L * C + κ * ((S + 1) * (C + 3))) : ℝ≥0) * eLpNorm ζ 2 T.volume := by
  have h1 (x : M) : ‖F.curvatureBracket A η x‖ ≤
      6 * ‖((L : ℝ) • fun x => ‖η x‖) x + ‖f x‖ * ‖η x‖‖ := by
    have h (i : Fin 3) : ‖⁅F.selfDualCurvature A i x, η x⁆‖ ≤ 2 * (L + ‖f x‖) * ‖η x‖ :=
      (norm_lie_le _ _).trans (by gcongr; exact hL i x)
    refine (norm_le_sum_norm _).trans ?_
    rw [Fin.sum_univ_succ]
    refine (add_le_add norm_zero.le (Finset.sum_le_sum fun i _ => h i)).trans_eq ?_
    rw [Pi.smul_apply, smul_eq_mul,
      Real.norm_of_nonneg (by positivity : 0 ≤ L * ‖η x‖ + ‖f x‖ * ‖η x‖)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h2 := PropertyP.eLpNorm_mul_le_two (μ := T.volume) hf.enorm hη.memLp.1.enorm
  rw [eLpNorm_enorm, eLpNorm_enorm] at h2
  have h3 : eLpNorm (fun x => ‖f x‖ * ‖η x‖) 2 T.volume =
      eLpNorm (fun x => ‖f x‖ₑ * ‖η x‖ₑ) 2 T.volume :=
    eLpNorm_congr_enorm_ae (ae_of_all _ fun x => by simp)
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ h1) 2).trans ((mul_le_mul' le_rfl
    (eLpNorm_add_le (hη.memLp.1.norm.const_smul (L : ℝ)) (hf.norm.mul hη.memLp.1.norm)
      one_le_two)).trans ?_)
  set a := eLpNorm ζ 2 T.volume
  calc _ ≤ 6 * (L * (C * a) + κ * ((S + 1) * (C * a + 3 * a))) := by
        rw [eLpNorm_const_smul, eLpNorm_norm, ENNReal.ofReal_ofNat]
        gcongr
        · simp
        · refine h3.trans_le (h2.trans (mul_le_mul' hκ ((hη.eLpNorm_four_le hS hA).trans ?_)))
          gcongr
    _ = _ := by
        push_cast
        ring

variable [I.Boundaryless]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The self-dual curvature of the sum of a connection and a small form. -/
private theorem norm_selfDualCurvature_add_le (hA : F.IsConnection A) (ha : F.IsConnection a)
    {K : ℝ} {x : M} (hK : ‖A x‖ ≤ K) (h1 : ‖a x‖ ≤ 1) (i : Fin 3) :
    ‖F.selfDualCurvature (A + a) i x‖ ≤ ‖F.selfDualCurvature A i x‖ +
      (4 * ‖F.forms.gradient a x‖ + 32 * K) + 2 := by
  have h2 : F.selfDualCurvature (A + a) i x = _ :=
    selfDualCurvature_add (hA.1.isDiffAt x) (ha.1.isDiffAt x) i
  have h3 (k : Fin 4) : ‖valueSymbol ℍ[ℝ] k (F.forms.deriv k a x)‖ ≤ ‖F.forms.gradient a x‖ := by
    rw [isDiracSymbol_valueSymbol.norm_map]
    exact PiLp.norm_apply_le (F.forms.gradient a x) k
  have h4 : ‖F.deformation A a x‖ ≤ 4 * ‖F.forms.gradient a x‖ + 32 * K := by
    rw [deformation_eq]
    refine norm_add_le_of_le ((norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun k _ => h3 k).trans_eq (by simp)))
        ((PropertyP.norm_formBracket_le _ _).trans ?_)
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (norm_nonneg _) h1).trans hK)
      (by norm_num)
  rw [h2]
  refine norm_add_le_of_le (norm_add_le_of_le le_rfl ((PiLp.norm_apply_le _ _).trans h4))
    ((PiLp.norm_apply_le ((1 / 2 : ℝ) • formBracket (a x) (a x)) i.succ).trans
      ((PropertyP.norm_half_formBracket_self_le (a x)).trans ?_))
  nlinarith [norm_nonneg (a x)]

end QuaternionBundle

/-- The derivative of a section of class `L²_2` is in `L⁴`. -/
private theorem MetricBundle.eLpNorm_gradient_le [I.Boundaryless] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {a : M → V}
    (ha : F.IsSmooth a) (hc : HasCompactSupport a) {S : ℝ≥0} (hS : T.IsSobolevPiece univ S)
    (h : ∫⁻ x, F.orderSize 2 a x ^ 2 ∂T.volume ≤ 1) :
    eLpNorm (F.gradient a) 4 T.volume ≤ (S + 1 : ℝ≥0) := by
  have h1 := (MetricBundle.isSmooth_gradient ha).lintegral_pow_four_le hS
    (hasCompactSupport_gradient hc) (subset_univ _)
  have h2 : ∫⁻ x, (‖F.gradient a x‖ₑ ^ 2 + ∑ i, ‖F.forms.deriv i (F.gradient a) x‖ₑ ^ 2)
      ∂T.volume ≤ 1 := by
    refine (lintegral_mono fun x => ?_).trans h
    have h3 : ∑ i, ‖F.forms.deriv i (F.gradient a) x‖ₑ ^ 2 =
        ‖F.forms.gradient (F.gradient a) x‖ₑ ^ 2 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
      exact Finset.sum_congr rfl fun i _ => by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, gradient_apply]
    rw [h3, orderSize_succ, orderSize_succ, orderSize_zero]
    refine le_trans ?_ (pow_le_pow_left' le_add_self 2)
    rw [add_sq']
    exact le_self_add
  refine (ENNReal.pow_le_pow_left_iff four_ne_zero).1 ?_
  calc eLpNorm (F.gradient a) 4 T.volume ^ 4 = ∫⁻ x, ‖F.gradient a x‖ₑ ^ 4 ∂T.volume :=
        PropertyP.eLpNorm_pow_eq_lintegral _ _ 4
    _ ≤ S * 1 ^ 2 := h1.trans (by gcongr)
    _ ≤ _ := by
        rw [one_pow, mul_one]
        exact_mod_cast (le_self_add : S ≤ S + 1).trans (le_self_pow₀ le_add_self four_ne_zero)

namespace Perturbation

variable [I.Boundaryless] {A₀ : M → FormSpace} {P : Perturbation F}

/-- The self-dual curvature of the sum of a form with compact support and a connection which solves
the equation far out. -/
private theorem exists_norm_selfDualCurvature_le {τ : M → ℝ} (hτ : T.IsExhaustion τ)
    (hA₀ : F.IsConnection A₀) {R : ℝ} (hR : ∀ x, R < τ x → P.equation A₀ x = 0) {b : M → FormSpace}
    (hb : F.IsConnection b) (hc : HasCompactSupport b) :
    ∃ L : ℝ≥0, ∀ i x, ‖F.selfDualCurvature (A₀ + b) i x‖ ≤ L := by
  obtain ⟨D, hD⟩ := (hc.isCompact.union (hτ.isCompact_le R)).exists_bound_of_continuousOn
    (F.isSmooth_selfDualCurvature (hA₀.add hb).1).continuous_norm.continuousOn
  have h1 (A : M → FormSpace) (i : Fin 3) (x : M) : ‖F.selfDualCurvature A i x‖ ≤
      ‖selfDualForm (F.selfDualCurvature A) x‖ :=
    PiLp.norm_apply_le (selfDualForm (F.selfDualCurvature A) x) i.succ
  refine ⟨max D.toNNReal P.bound, fun i x => ?_⟩
  rw [NNReal.coe_max]
  by_cases hx : x ∈ tsupport b ∪ {x | τ x ≤ R}
  · exact ((h1 _ i x).trans ((norm_norm _).symm.trans_le ((hD x hx).trans
      (Real.le_coe_toNNReal D)))).trans (le_max_left _ _)
  · obtain ⟨hxb, hxR⟩ := not_or.1 hx
    have h2 : F.selfDualCurvature (A₀ + b) i x = F.selfDualCurvature A₀ i x := by
      refine (QuaternionBundle.selfDualCurvature_add (hA₀.1.isDiffAt x) (hb.1.isDiffAt x)
        i).trans ?_
      rw [QuaternionBundle.deformation_eq_zero _ (notMem_tsupport_iff_eventuallyEq.1 hxb),
        image_eq_zero_of_notMem_tsupport hxb]
      simp
    rw [h2]
    refine ((h1 A₀ i x).trans ?_).trans (le_max_right _ _)
    rw [eq_neg_of_add_eq_zero_left (hR x (not_le.1 hxR)), norm_neg]
    exact NNReal.coe_le_coe.2 (enorm_le_coe.1 (P.enorm_le x hA₀))

variable [T2Space M] [SigmaCompactSpace M]

/-- Limits of approximate solutions in `L²`. -/
private theorem isLimitSolution_of_tendsto {a : ℕ → M → FormSpace} (ha : ∀ n, F.IsConnection (a n))
    (hA₀ : AEStronglyMeasurable A₀ T.volume)
    (h : Tendsto (fun n => eLpNorm (A₀ - a n) 2 T.volume) atTop (𝓝 0))
    (h' : Tendsto (fun n => eLpNorm (P.equation (a n)) 2 T.volume) atTop (𝓝 0)) :
    P.IsLimitSolution A₀ := by
  refine P.isLimitSolution_of_convergesLocally ha (fun K hK =>
    ⟨fun n => (ha n).1.memLp_restrict 2 hK, ?_, ?_⟩) (PropertyP.ConvergesLocally.of_two fun K hK =>
      ⟨fun n => ((F.isSmooth_selfDualCurvature (ha n).1).add
        (P.isSmooth (ha n))).memLp_restrict 2 hK, .zero, ?_⟩)
  · obtain ⟨n, hn⟩ := (h.eventually_le_const one_pos).exists
    have h1 : MemLp (A₀ - a n) 2 T.volume :=
      ⟨hA₀.sub (ha n).1.stronglyMeasurable.aestronglyMeasurable, hn.trans_lt ENNReal.one_lt_top⟩
    simpa using ((ha n).1.memLp_restrict 2 hK).add (h1.restrict K)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => ?_
    rw [eLpNorm_sub_comm]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ => zero_le)
      fun n => ?_
    rw [sub_zero]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self

variable (P) in
/-- The solution in the slice through an approximate solution, if the bounds of the latter are
given. -/
private theorem exists_forall_isSolution_add (hE : finrank ℝ E = 4) {χ : ℕ → M → ℝ}
    (hχ : T.IsSlowCutoff χ) {τ : M → ℝ} (hτ : T.IsExhaustion τ) {N S : ℝ≥0}
    (hN : F.imaginaryForms.IsCurvatureBound N) (hS : T.IsSobolevPiece univ S) (R C L κ : ℝ≥0) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ (A b : M → FormSpace) (f : M → ℝ), F.IsConnection A →
      (∀ x, ‖A x‖ ≤ R) → F.HasGap A C → (∃ L' : ℝ≥0, ∀ i x, ‖F.selfDualCurvature A i x‖ ≤ L') →
      AEStronglyMeasurable f T.volume → (∀ i x, ‖F.selfDualCurvature A i x‖ ≤ L + ‖f x‖) →
      eLpNorm f 4 T.volume ≤ κ → eLpNorm (P.equation A) 2 T.volume ≤ δ →
      F.IsWeakTransform A₀ A b 1 → eLpNorm b 2 T.volume ≤ δ → eLpNorm b 4 T.volume ≤ δ →
      P.IsLimitSolution A₀ →
      ∃ w u, F.IsConnection w ∧ F.IsWeakTransform A₀ A w u ∧ F.IsCoclosed A w ∧
        F.IsSolution P.toFun (A + w) ∧ MemLp w 2 T.volume ∧ MemLp w 4 T.volume := by
  set K : ℝ≥0 := (S + 1) * (1 + 16 * N + 32 * R)
  set Q : ℝ≥0 := 6 * (L * C + κ * ((S + 1) * (C + 3)))
  set δ : ℝ≥0 := (4 * (K + 1))⁻¹
  have hδ : 0 < δ := by positivity
  obtain ⟨θ, hθ, hsmall⟩ : ∃ θ : ℝ≥0, 0 < θ ∧
      K * (θ + (P.majorant.bound + Q + 1) * θ + 2 * δ ^ 2 + 2 * 0 * δ) < δ := by
    have h1 : Continuous fun θ : ℝ≥0 =>
        K * (θ + (P.majorant.bound + Q + 1) * θ + 2 * δ ^ 2 + 2 * 0 * δ) := by fun_prop
    have h2 : K * (2 * δ ^ 2) < δ := by
      have h3 : (δ * (4 * (K + 1)) : ℝ) = 1 := by
        exact_mod_cast inv_mul_cancel₀ (by positivity : 4 * (K + 1) ≠ 0)
      have h4 : (0 : ℝ) < δ := hδ
      rw [← NNReal.coe_lt_coe]
      push_cast
      nlinarith [mul_pos h4 h4]
    obtain ⟨θ, h5, h6⟩ := ((((h1.tendsto 0).eventually (gt_mem_nhds
      (by simpa using h2))).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi 0))).exists
    exact ⟨θ, h6, h5⟩
  have hle {x : ℝ≥0∞} (hx : x ≤ (min θ δ : ℝ≥0)) : x ≤ θ ∧ x ≤ δ :=
    ⟨hx.trans (ENNReal.coe_le_coe.2 (min_le_left _ _)),
      hx.trans (ENNReal.coe_le_coe.2 (min_le_right _ _))⟩
  refine ⟨min θ δ, lt_min hθ hδ, fun A b f hA hR hgap ⟨L', hL'⟩ hf hL hκ hPA hb hb2 hb4 hA₀ => ?_⟩
  obtain ⟨w, u, hw, hu, hwc, hsol, hw2, hw4⟩ := hA₀.exists_isSolution_add hE hχ hτ hN hA hR hgap hL'
    (K := K) (N := Q) (ν := 0)
    (fun a g ha ha0 hg hag => by
      obtain ⟨j, hj, -, hjn⟩ := QuaternionBundle.exists_jet_of_isWeakSolution hτ hN hA hR ha ha0 hg
        hag
      rw [← eLpNorm_congr_ae hj]
      refine (eLpNorm_mono fun x => (toForm.norm_map _).le).trans
        ((F.imaginaryForms.isEmbedded hS j).trans ?_)
      rw [ENNReal.coe_mul, mul_assoc]
      refine mul_le_mul' le_rfl (hjn.trans ?_)
      rw [← eLpNorm_congr_ae hj, mul_add (_ : ℝ≥0∞)]
      exact add_le_add (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2
        (le_add_of_le_left le_self_add))) le_rfl)
    (fun η ζ hη hηζ => by
      rw [ENNReal.coe_zero, zero_mul, add_zero]
      exact QuaternionBundle.eLpNorm_curvatureBracket_le hη hS hA.2 hηζ hf hL hκ)
    (hle hPA).1 hsmall hb (hle hb2).1 (hle hb4).2
  have hwm := hw.1.stronglyMeasurable.aestronglyMeasurable (μ := T.volume)
  exact ⟨w, u, hw, hu, hwc, hsol, ⟨hwm, (hw2.trans hb2).trans_lt ENNReal.coe_lt_top⟩,
    hwm, hw4.trans_lt ENNReal.coe_lt_top⟩

end Perturbation

variable [I.Boundaryless] [T2Space M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} (W : F.Ends N ε)
  (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
  {B : ∀ k, {B // (N k).term.IsCritical B}} (hB : ∀ k, (N k).bundle.IsIrreducible (B k).1)
include hW hB

/-- **Connections near one with irreducible limits** have a gap, with one constant. -/
theorem QuaternionBundle.Ends.exists_forall_hasGap : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ A ∈ W.constant B,
    ∃ C, ∀ A' : M → FormSpace, F.IsConnection A' → (∀ x, ‖A' x - A x‖ ≤ δ) → F.HasGap A' C := by
  have hτ := W.isEndSystem
  obtain ⟨δ, hδ, h⟩ := hτ.exists_hasGap_of_near
    (fun t U hU hne => hτ.exists_lt hU (hW U hU hne) t)
    (fun k => (W.endAt k).isIdentification) (𝓧 := fun k => {(B k).1}) (fun k => finite_singleton _)
    fun k y hy => by
      rw [mem_singleton_iff.1 hy]
      exact ⟨(B k).2.1, fun φ hφ => hB k φ hφ.isSmooth hφ.re_eq_zero⟩
  refine ⟨δ, hδ, fun A ⟨hA, R, hAB⟩ => (h R).imp fun C hC A' hA' hAA' => hC A' hA' fun k s hs =>
    ⟨_, rfl, 1, one_mem _, fun y => le_trans ?_ (hAA' ((W.endAt k).map (s, y)))⟩⟩
  have h1 : (N k).bundle.gaugeTransform 1 (fun y => WithLp.toLp 2 fun j : Fin 3 =>
      A' ((W.endAt k).map (s, y)) j.succ) y - (B k).1 y = WithLp.toLp 2 fun j : Fin 3 =>
        (A' ((W.endAt k).map (s, y)) - A ((W.endAt k).map (s, y))) j.succ := by
    rw [gaugeTransform_one, hAB k s y hs]
    rfl
  refine (congrArg norm h1).trans_le ?_
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, Fin.sum_univ_succ (n := 3)]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- **Smooth transforms of limits of approximate solutions.** -/
theorem Perturbation.exists_isSolution_of_tendstoUniformly [SigmaCompactSpace M]
    (P : Perturbation F) (hE : finrank ℝ E = 4) {A₀ : M → FormSpace} (hA₀ : A₀ ∈ W.constant B)
    (hP₀ : ∃ R, ∀ x, R < W.time x → P.equation A₀ x = 0) {b : ℕ → M → FormSpace}
    (hb : ∀ n, F.IsConnection (b n)) (hc : ∀ n, HasCompactSupport (b n)) {b₀ : M → FormSpace}
    (h0 : TendstoUniformly b b₀ atTop)
    (h2 : Tendsto (fun n : ℕ × ℕ => ∫⁻ x, F.forms.orderSize 2 (b n.1 - b n.2) x ^ 2 ∂T.volume)
      atTop (𝓝 0))
    (h : Tendsto (fun n => eLpNorm (P.equation (A₀ + b n)) 2 T.volume) atTop (𝓝 0)) :
    ∃ c u, F.IsSolution P.toFun c ∧ c ∈ W.near B ∧ F.IsWeakGauge (A₀ + b₀) c u := by
  have hτ := W.isEndSystem
  obtain ⟨S, hS⟩ := hτ.exists_isSobolevPiece_univ
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℝ≥0, F.imaginaryForms.IsCurvatureBound N₀ :=
    let ⟨N₀, hN₀⟩ := hτ.exists_isCurvatureBound fun k => (W.toEnd k).isSliceBundle_imaginaryForms
    ⟨⟨N₀, hN₀.nonneg⟩, hN₀⟩
  obtain ⟨χ, hχ⟩ := hτ.exists_isSlowCutoff
  obtain ⟨δ₁, hδ₁, hgap⟩ := W.exists_forall_hasGap hW hB
  -- a late member of the sequence
  obtain ⟨m, hm⟩ : ∃ m, ∀ n ≥ m, (∀ x, ‖b n x - b m x‖ ≤ min δ₁ 1) ∧
      ∫⁻ x, F.forms.orderSize 2 (b n - b m) x ^ 2 ∂T.volume ≤ 1 := by
    obtain ⟨m₁, h3⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 h0 (min δ₁ 1 / 2)
      (by positivity))
    obtain ⟨m₂, h4⟩ := eventually_atTop_prod_self'.1 (h2.eventually_le_const one_pos)
    refine ⟨max m₁ m₂, fun n hn => ⟨fun x => ?_,
      h4 n ((le_max_right _ _).trans hn) _ (le_max_right _ _)⟩⟩
    have h5 := h3 n ((le_max_left _ _).trans hn) x
    have h6 := h3 _ (le_max_left m₁ m₂) x
    rw [← dist_eq_norm]
    linarith [dist_triangle_left (b n x) (b (max m₁ m₂) x) (b₀ x)]
  have hA (n : ℕ) : A₀ + b n ∈ W.constant B :=
    QuaternionBundle.Ends.add_mem_constant hA₀ (hb n) (hc n)
  have hd (n : ℕ) : F.IsConnection (b n - b m) := (hb n).sub (hb m)
  have hsum (n : ℕ) : A₀ + b n = (A₀ + b m) + (b n - b m) := by abel
  have hm1 (n : ℕ) (hn : m ≤ n) (x : M) : ‖(b n - b m) x‖ ≤ 1 :=
    ((hm n hn).1 x).trans (by exact_mod_cast min_le_right δ₁ 1)
  obtain ⟨C, hC⟩ := hgap _ (hA m)
  obtain ⟨R, hR⟩ := (QuaternionBundle.Ends.isField_of_mem_constant (hA m)).2
  have hL (n : ℕ) : ∃ L : ℝ≥0, ∀ i x, ‖F.selfDualCurvature (A₀ + b n) i x‖ ≤ L :=
    hP₀.elim fun R hR => exists_norm_selfDualCurvature_le hτ.isExhaustion hA₀.1 hR (hb n) (hc n)
  obtain ⟨L, hLm⟩ := hL m
  obtain ⟨δ, hδ, hsol⟩ := P.exists_forall_isSolution_add (A₀ := A₀ + b₀) hE hχ hτ.isExhaustion hN₀
    hS (R.toNNReal + 1) C (L + 32 * R.toNNReal + 2) (4 * (S + 1))
  -- the limit
  have hbm (n : ℕ) : AEStronglyMeasurable (b n) T.volume :=
    (hb n).1.stronglyMeasurable.aestronglyMeasurable
  have h2' : Tendsto (fun n : ℕ × ℕ => eLpNorm (b n.1 - b n.2) 2 T.volume) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun c hc => ?_
    filter_upwards [h2.eventually_le_const (ENNReal.pow_pos hc 2)] with n hn
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (le_trans (le_of_eq_of_le
      (PropertyP.eLpNorm_pow_eq_lintegral _ _ 2) (lintegral_mono fun x => ?_)) hn)
    exact pow_le_pow_left' (F.forms.enorm_le_orderSize 2 _ x) 2
  obtain ⟨hlim2, hlim4⟩ := tendsto_eLpNorm_sub hbm h0 h2'
  have hb₀ : AEStronglyMeasurable b₀ T.volume :=
    aestronglyMeasurable_of_tendsto_ae atTop hbm (ae_of_all _ h0.tendsto_at)
  have hre (x : M) (i : Fin 4) : (b₀ x i).re = 0 :=
    tendsto_nhds_unique (((Quaternion.continuous_re.comp (PiLp.continuous_apply 2 _ i)).tendsto
      (b₀ x)).comp (h0.tendsto_at x)) (by simp [Function.comp_def, (hb _).2 x i])
  obtain ⟨n, hn, hn2, hn4, hnP⟩ := ((eventually_ge_atTop m).and
    ((hlim2.eventually_le_const (ENNReal.coe_pos.2 hδ)).and
    ((hlim4.eventually_le_const (ENNReal.coe_pos.2 hδ)).and
      (h.eventually_le_const (ENNReal.coe_pos.2 hδ))))).exists
  have h₀ : F.IsWeakTransform (A₀ + b₀) (A₀ + b n) (b₀ - b n) 1 := by
    have h3 := QuaternionBundle.isWeakTransform_one (F := F) (A := A₀ + b n) (b₀ := b₀ - b n)
      ⟨hb₀.sub (hbm n), hn2.trans_lt ENNReal.coe_lt_top⟩ fun x i => by simp [hre, (hb n).2 x i]
    have h4 : A₀ + b₀ = fun x => (A₀ + b n) x + (b₀ - b n) x := by
      funext x
      simp
    rwa [← h4] at h3
  have hAm (x : M) : ‖(A₀ + b m) x‖ ≤ R.toNNReal := (hR x).trans (Real.le_coe_toNNReal R)
  obtain ⟨L', hL'⟩ := hL n
  obtain ⟨w, u, hw, hu, hwc, hsol, hw2, hw4⟩ := hsol (A₀ + b n) (b₀ - b n)
    (fun x => 4 * ‖F.forms.gradient (b n - b m) x‖) (hA n).1
    (fun x => hsum n ▸ norm_add_le_of_le (hAm x) (hm1 n hn x))
    (hC _ (hA n).1 fun x => by
      rw [Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub]
      exact ((hm n hn).1 x).trans (by exact_mod_cast min_le_left δ₁ 1)) ⟨L', hL'⟩
    ((hd n).1.stronglyMeasurable_gradient.norm.const_mul 4).aestronglyMeasurable
    (fun i x => by
      rw [hsum n]
      refine (QuaternionBundle.norm_selfDualCurvature_add_le (hA m).1 (hd n) (hAm x) (hm1 n hn x)
        i).trans ?_
      rw [Real.norm_of_nonneg (by positivity)]
      push_cast
      linarith [hLm i x])
    (by
      rw [ENNReal.coe_mul]
      refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := 4) (ae_of_all _ fun x => ?_)
        4).trans (mul_le_mul' le_rfl
          (MetricBundle.eLpNorm_gradient_le (hd n).1 ((hc n).sub (hc m)) hS (hm n hn).2))
      simp) hnP h₀ hn2 hn4
    (isLimitSolution_of_tendsto (fun n => (hA n).1)
      (hA₀.1.1.stronglyMeasurable.aestronglyMeasurable.add hb₀)
      (by simpa only [add_sub_add_left_eq_sub] using hlim2) h)
  exact ⟨A₀ + b n + w, u, hsol, P.add_mem_near (hA n) hL' hw hw2 hw4 (isSolution_iff.1 hsol).2 hwc,
    hu.isWeakGauge⟩

end FurtherProofs.Orbifold
