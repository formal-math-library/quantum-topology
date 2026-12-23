/-
The energy of solutions on a cylinder with a short gap of the perturbation and a hole.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SteepLevels
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.GapOperator

/-!
# The energy on a cylinder with a short gap

On the product of the line with a closed three-manifold let the perturbation be a term of the
connections on the slices, which is switched off in a short interval of times.  The equation may
fail on a hole, on which the term vanishes.  The energy of a solution in the direction of time off
the hole is bounded by the charge there and by the values of the function of the term at both ends,
up to a multiple of the length of the gap.

## Main definitions

* `FurtherProofs.PropertyP.SliceTerm.IsHole S O`: the set `O` is a hole for the term `S`.

## Main results

* `FurtherProofs.PropertyP.IsConnectionOver.integral_mixed_le_of_hole`: the energy.
* `FurtherProofs.PropertyP.SliceTerm.IsQuietSystem.tendsto_function_sub`: the values at the ends.
* `FurtherProofs.PropertyP.SliceTerm.IsQuietSystem.exists_eq_chernSimons_sub`: the charge.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open InstantonFloer (isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [T2Space N] [CompactSpace N] {G : Type*} [Group G]
  [MulAction G N] {q : G → ℍ[ℝ]} {f : Fin 3 → (y : N) → TangentSpace J y}
  {hf : IsLocalFrameOn J E ∞ f univ} {B : Fin 4 → ℝ × N → ℍ[ℝ]} {ρ : ℝ → ℝ} {a b r : ℝ}
  {O : Set (ℝ × N)}

/-- The set `O` is a hole of the cylinder for the slice term `S`: it lies close to the time zero,
the term vanishes there, and the term does not depend on the connection near it. -/
structure SliceTerm.IsHole (S : SliceTerm hf q) (O : Set (ℝ × N)) : Prop where
  measurableSet : MeasurableSet O
  abs_le : ∀ p ∈ O, |p.1| ≤ 1 / 2
  toFun_eq_zero : ∀ A, ∀ p ∈ O, ∀ i, S.toFun A i p.2 = 0
  exists_cutoff : ∃ η : N → ℝ, ContMDiff J 𝓘(ℝ) ∞ η ∧ (∀ (g : G) y, η (g • y) = η y) ∧
    (∀ y, η y ∈ Icc 0 1) ∧ (∀ p ∈ O, η p.2 = 0) ∧
      ∀ A A' : Fin 3 → N → ℍ[ℝ], (∀ i y, η y = 1 → A i y = A' i y) → S.toFun A = S.toFun A'

omit [BoundarylessManifold J N] [T2Space N] [CompactSpace N] in
theorem SliceTerm.isHole_empty (S : SliceTerm hf q) : S.IsHole ∅ where
  measurableSet := .empty
  abs_le := by simp
  toFun_eq_zero := by simp
  exists_cutoff := ⟨1, contMDiff_const, fun _ _ => rfl, fun _ => right_mem_Icc.2 zero_le_one,
    by simp, fun A A' h => congrArg S.toFun (funext₂ fun i y => h i y rfl)⟩

/-- **The energy in the direction of time** of a solution off the hole `O` of a cylinder with a
short gap. -/
theorem IsConnectionOver.integral_mixed_le_of_hole (hB : IsConnectionOver J q univ B)
    (S : SliceTerm hf q) (hρ : IsGap a ρ) (hO : S.IsHole O)
    (h : ∀ p ∉ O, ∀ i, curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ p +
      curvature (isLocalFrameOn_cylinderFrame hf) B (i + 1).succ (i + 2).succ p +
        ρ p.1 • S.toFun (timeSlice B p.1) i p.2 = 0)
    (hr : ∀ t, |t| < a → ∫ y, ∑ i, ‖S.toFun (timeSlice B t) i y‖ ^ 2 ∂frameVolume f ≤ r)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ t in -b..b, ∫ y, Oᶜ.indicator (fun p => ∑ i : Fin 3,
        ‖curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ p‖ ^ 2) (t, y) ∂frameVolume f ≤
      2 * ((∫ t in -b..b, ∫ y, Oᶜ.indicator (chargeDensity (isLocalFrameOn_cylinderFrame hf) B)
        (t, y) ∂frameVolume f) - (S.function (timeSlice B b) - S.function (timeSlice B (-b)))) +
          2 * a * r := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have hb : -b ≤ b := by linarith
  set e : ℝ × N → ℝ := fun p => ∑ i : Fin 3,
    ‖curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ p‖ ^ 2
  set F : ℝ → ℝ := fun t => ∫ y, Oᶜ.indicator e (t, y) ∂frameVolume f
  set c : ℝ → ℝ := fun t => ∫ y, Oᶜ.indicator
    (chargeDensity (isLocalFrameOn_cylinderFrame hf) B) (t, y) ∂frameVolume f
  set w : ℝ → ℝ := fun t => S.function (timeSlice B t)
  have hc (i k) (p : ℝ × N) : ContinuousAt (curvature (isLocalFrameOn_cylinderFrame hf) B i k) p :=
    hB.continuousAt_curvature hf isOpen_univ (mem_univ _) i k
  have h1 : IntegrableOn F (Ioc (-b) b) :=
    ((integrable_restrict_prod hf (F := e) fun p _ =>
        tendsto_finsetSum _ fun i _ => Tendsto.pow (hc 0 _ p).norm 2).indicator
          hO.measurableSet.compl).integral_prod_left
  have h2 : IntegrableOn c (Ioc (-b) b) :=
    ((integrable_restrict_prod hf (F := chargeDensity (isLocalFrameOn_cylinderFrame hf) B)
      fun p _ => (tendsto_finsetSum _ fun i _ => (hc _ _ p).inner (hc _ _ p)).neg).indicator
        hO.measurableSet.compl).integral_prod_left
  have hw (t) : HasDerivAt w (∫ y, ∑ i, ⟪S.toFun (timeSlice B t) i y,
      curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ (t, y)⟫ ∂frameVolume f) t :=
    hB.hasDerivAt_function S isOpen_univ (mem_univ t)
  have hBt : ∀ t, IsConnection J q (timeSlice B t) :=
    (hB.isConnectionPath contDiff_id fun _ => mem_univ _).isConnection
  have hi {F : N → ℝ} (hF : Continuous F) : Integrable F (frameVolume f) :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hF0 : ∀ t, 0 ≤ F t := fun t => integral_nonneg fun y =>
    indicator_nonneg (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) _
  -- the slices
  have hO' : ∀ t, MeasurableSet {y | (t, y) ∈ Oᶜ} := fun t =>
    hO.measurableSet.compl.preimage measurable_prodMk_left
  have h3 : ∀ t (u : ℝ × N → ℝ), ∫ y, Oᶜ.indicator u (t, y) ∂frameVolume f =
      ∫ y in {y | (t, y) ∈ Oᶜ}, u (t, y) ∂frameVolume f := fun t u => by
    rw [← integral_indicator (hO' t)]
    rfl
  have hS (t) : Continuous fun y => ∑ i, ‖S.toFun (timeSlice B t) i y‖ ^ 2 :=
    continuous_finsetSum _ fun i _ => (S.isConnection (hBt t) i).1.continuous.norm.pow 2
  have he (t) : Continuous fun y => e (t, y) := continuous_finsetSum _ fun i _ =>
    (hB.continuous_curvature_zero_succ hf isOpen_univ (mem_univ t) i).norm.pow 2
  have hSe (t) : Continuous fun y => ∑ i, ⟪S.toFun (timeSlice B t) i y,
      curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ (t, y)⟫ :=
    continuous_finsetSum _ fun i _ => (S.isConnection (hBt t) i).1.continuous.inner
      (hB.continuous_curvature_zero_succ hf isOpen_univ (mem_univ t) i)
  have h4 : ∀ t, deriv w t = ∫ y in {y | (t, y) ∈ Oᶜ}, ∑ i, ⟪S.toFun (timeSlice B t) i y,
      curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ (t, y)⟫ ∂frameVolume f := fun t => by
    rw [(hw t).deriv, setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
      Finset.sum_eq_zero fun i _ => by
        rw [hO.toFun_eq_zero _ (t, y) (not_not.1 hy), inner_zero_left]]
  have h5 : ∀ t, c t = F t + ρ t * deriv w t := fun t => by
    rw [h4, ← integral_const_mul, show F t = _ from h3 t e, show c t = _ from h3 t _,
      ← integral_add (hi (he t)).integrableOn ((hi (hSe t)).const_mul _).integrableOn]
    refine setIntegral_congr_fun (hO' t) fun y hy => ?_
    rw [chargeDensity, ← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h5 := h (t, y) hy i
    rw [add_right_comm, add_eq_zero_iff_eq_neg'] at h5
    rw [h5, inner_neg_right, neg_neg, inner_add_right, real_inner_self_eq_norm_sq, inner_smul_right,
      real_inner_comm]
  have key : ∀ t, 2 * deriv w t ≤ 2 * c t - F t + (Ioo (-a) a).indicator (fun _ => r) t :=
    fun t => by
      by_cases ht : |t| < a
      · have h6 : |deriv w t| ≤ (r + F t) / 2 := by
          rw [h4]
          refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
            (.of_forall fun y => abs_nonneg _)
            (((hi (hS t)).add (hi (he t))).div_const 2).integrableOn
            (.of_forall fun y => ?_)).trans ?_)
          · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            simp only [Pi.add_apply, e, ← Finset.sum_add_distrib, Finset.sum_div]
            refine Finset.sum_le_sum fun i _ => (abs_real_inner_le_norm _ _).trans ?_
            rw [le_div_iff₀' two_pos, ← mul_assoc]
            exact two_mul_le_add_sq _ _
          · rw [integral_div]
            simp only [Pi.add_apply]
            rw [integral_add (hi (hS t)).integrableOn (hi (he t)).integrableOn,
              show F t = _ from h3 t e]
            have h7 := setIntegral_le_integral (s := {y | (t, y) ∈ Oᶜ}) (hi (hS t))
              (.of_forall fun y => Finset.sum_nonneg fun _ _ => by positivity)
            linarith [hr t ht]
        rw [indicator_of_mem (show t ∈ Ioo (-a) a from abs_lt.1 ht), h5]
        have h7 := (le_abs_self _).trans_eq (abs_mul (1 - ρ t) (deriv w t))
        have h8 := mul_le_mul (hρ.abs_sub_le t) h6 (abs_nonneg _) zero_le_one
        linarith
      · rw [indicator_of_notMem (show t ∉ Ioo (-a) a from fun h => ht (abs_lt.2 h)), h5,
          hρ.eq_one (not_lt.1 ht)]
        linarith [hF0 t]
  have h6 : IntegrableOn (fun t => 2 * c t - F t) (Ioc (-b) b) := (h2.const_mul 2).sub h1
  have h7 : Integrable ((Ioo (-a) a).indicator fun _ => r) :=
    (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp))
  have h8 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hb
    (g := fun t => 2 * w t) (g' := fun t => 2 * deriv w t)
    (φ := fun t => 2 * c t - F t + (Ioo (-a) a).indicator (fun _ => r) t)
    (fun t _ => ((hw t).continuousAt.const_mul 2).continuousWithinAt)
    (fun t _ => ((hw t).differentiableAt.hasDerivAt.const_mul 2).hasDerivWithinAt) ?_
      fun t _ => key t
  · rw [intervalIntegral.integral_of_le hb, integral_add h6 h7.integrableOn,
      integral_sub (h2.const_mul 2) h1, integral_const_mul] at h8
    rw [intervalIntegral.integral_of_le hb, intervalIntegral.integral_of_le hb]
    have h9 : ∫ t in Ioc (-b) b, (Ioo (-a) a).indicator (fun _ => r) t = 2 * a * r := by
      rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 (Ioo_subset_Ioc_self.trans
        (Ioc_subset_Ioc (neg_le_neg hab) hab)), setIntegral_const, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      ring
    linarith
  · rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact h6.add h7.integrableOn

section Ends

open InstantonFloer.Closed (Form OrientedFrame chernSimons starCurvature)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  {G κ : Type*} [Group G] [MulAction G N] [Finite G] {q : G → ℍ[ℝ]}
  {S : SliceTerm f.isFrame q} {x : κ → Form N} {B : Fin 4 → ℝ × N → ℍ[ℝ]} {k l : κ}

/-- The values of both functions on a slice near a critical point. -/
theorem SliceTerm.IsQuietSystem.exists_values_of_isNearSlice (hS : S.IsQuietSystem x)
    (ht : IsTwist f.toFun q) {β : ℝ} (hβ : ∀ A, IsConnection (𝓡 3) q A → |S.function A| ≤ β)
    (hB : IsConnectionOver (𝓡 3) q univ B) {u : ℝ → N → ℍ[ℝ]} {C : ℝ → Form N}
    (hu : ∀ t, u t ∈ gaugeGroup (𝓡 3) q)
    (hCu : ∀ t, C t = gaugeTransform f.toFun (u t) (timeSlice B t)) {t ε : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (h : IsNearSlice q f.isFrame B (x k) t ε) :
    (∃ n : ℤ, |chernSimons f (C t) - (chernSimons f (x k) + Nat.card G * n)| ≤
      9 * (frameVolume f.toFun).real univ * ε) ∧
    |S.function (timeSlice B t) - S.function (x k)| ≤
      3 * S.bound * (frameVolume f.toFun).real univ * ε := by
  have hBs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (B i) := fun i p =>
    hB.contMDiffAt i p (mem_univ _)
  have hBt : IsConnection (𝓡 3) q (timeSlice B t) :=
    (hB.isConnectionPath contDiff_id fun _ => mem_univ _).isConnection t
  obtain ⟨w, hw, h1⟩ := h.exists_gauge
  have hx0 : starCurvature f (x k) = 0 := funext fun i => funext fun y => by
    have h2 := (hS.isCritical k).2 i y
    rw [hS.toFun_eq_zero k, Pi.zero_apply, Pi.zero_apply, add_zero] at h2
    exact h2
  obtain ⟨⟨n, hn⟩, h2⟩ := exists_abs_chernSimons_sub_le_of_near ht hβ hBt (hS.isCritical k).1
    hx0 hw hε hε1 h1 fun i y => (norm_starCurvature_timeSlice_le hBs t i y).trans
      (h.energyDensity_le y)
  obtain ⟨n', hn'⟩ := exists_chernSimons_gaugeTransform_eq ht hBt (hu t)
  refine ⟨⟨n + n', ?_⟩, h2⟩
  rw [hCu, hn']
  convert hn using 2
  push_cast
  ring

/-- The values of the function of the term at the ends. -/
theorem SliceTerm.IsQuietSystem.tendsto_function_sub (hS : S.IsQuietSystem x)
    (ht : IsTwist f.toFun q) {β : ℝ} (hβ : ∀ A, IsConnection (𝓡 3) q A → |S.function A| ≤ β)
    (hB : IsConnectionOver (𝓡 3) q univ B)
    (hk : ∀ ε > 0, ∀ᶠ t in atTop, IsNearSlice q f.isFrame B (x k) (-t) ε)
    (hl : ∀ ε > 0, ∀ᶠ t in atTop, IsNearSlice q f.isFrame B (x l) t ε) :
    Tendsto (fun b => S.function (timeSlice B b) - S.function (timeSlice B (-b))) atTop
      (𝓝 (S.function (x l) - S.function (x k))) := by
  obtain ⟨u, C, hu, -, hCu, -⟩ := hB.exists_temporalGauge ht
  set V := (frameVolume f.toFun).real univ
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h3⟩ := exists_pos_mul_lt hε (6 * S.bound * V)
  have h4 : 6 * S.bound * V * min δ 1 ≤ 6 * S.bound * V * δ :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  have hδ1 : 0 < min δ 1 := lt_min hδ one_pos
  filter_upwards [hk _ hδ1, hl _ hδ1] with b h5 h6
  have h7 := abs_le.1
    (hS.exists_values_of_isNearSlice ht hβ hB hu hCu hδ1.le (min_le_right _ _) h5).2
  have h8 := abs_le.1
    (hS.exists_values_of_isNearSlice ht hβ hB hu hCu hδ1.le (min_le_right _ _) h6).2
  rw [Real.dist_eq]
  refine abs_lt.2 ?_
  constructor <;> linarith

/-- **The charge and the values at the ends** of a connection on the cylinder which runs from `x k`
to `x l`. -/
theorem SliceTerm.IsQuietSystem.exists_eq_chernSimons_sub (hS : S.IsQuietSystem x)
    (ht : IsTwist f.toFun q) {β : ℝ} (hβ : ∀ A, IsConnection (𝓡 3) q A → |S.function A| ≤ β)
    (hB : IsConnectionOver (𝓡 3) q univ B)
    (hk : ∀ ε > 0, ∀ᶠ t in atTop, IsNearSlice q f.isFrame B (x k) (-t) ε)
    (hl : ∀ ε > 0, ∀ᶠ t in atTop, IsNearSlice q f.isFrame B (x l) t ε) {c : ℝ}
    (hc : Tendsto (fun b => ∫ t in -b..b, ∫ y, chargeDensity
      (isLocalFrameOn_cylinderFrame f.isFrame) B (t, y) ∂frameVolume f.toFun) atTop
        (𝓝 (2 * Real.pi ^ 2 * c))) :
    (∃ n : ℤ, chernSimons f (x l) - chernSimons f (x k) + Nat.card G * n = c) ∧
      Tendsto (fun b => S.function (timeSlice B b) - S.function (timeSlice B (-b))) atTop
        (𝓝 (S.function (x l) - S.function (x k))) := by
  obtain ⟨u, C, hu, hC, hCu, hCv⟩ := hB.exists_temporalGauge ht
  set V := (frameVolume f.toFun).real univ
  have hval := fun (k : κ) (t ε : ℝ) => hS.exists_values_of_isNearSlice (k := k) (t := t) (ε := ε)
    ht hβ hB hu hCu
  refine ⟨?_, hS.tendsto_function_sub ht hβ hB hk hl⟩
  have hG : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h1 := ((Homeomorph.addLeft
    (chernSimons f (x l) - chernSimons f (x k))).isClosedEmbedding.comp
      ((Homeomorph.mulLeft₀ _ hG).isClosedEmbedding.comp
        Int.isClosedEmbedding_coe_real)).isClosed_range
  refine h1.closure_subset (Metric.mem_closure_range_iff.2 fun ε hε => ?_)
  have h2 : Tendsto (fun b => chernSimons f (C b) - chernSimons f (C (-b))) atTop (𝓝 c) := by
    have h3 := hc.const_mul (2 * Real.pi ^ 2)⁻¹
    rw [inv_mul_cancel_left₀ (by positivity)] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with b hb
    rw [hB.integral_chargeDensity_eq_chernSimons hu hC hCu hCv (by linarith),
      inv_mul_cancel_left₀ (by positivity)]
  obtain ⟨δ, hδ, h3⟩ := exists_pos_mul_lt (half_pos hε) (18 * V)
  have h3' : 18 * V * min δ 1 ≤ 18 * V * δ :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  have hδ1 : 0 < min δ 1 := lt_min hδ one_pos
  obtain ⟨b, h4, h5, h6⟩ := ((hk _ hδ1).and ((hl _ hδ1).and
    (Metric.tendsto_nhds.1 h2 _ (half_pos hε)))).exists
  obtain ⟨n, hn⟩ := (hval k (-b) _ hδ1.le (min_le_right _ _) h4).1
  obtain ⟨n', hn'⟩ := (hval l b _ hδ1.le (min_le_right _ _) h5).1
  refine ⟨n' - n, ?_⟩
  rw [Real.dist_eq] at h6 ⊢
  have h7 := abs_le.1 hn
  have h8 := abs_le.1 hn'
  have h9 := abs_lt.1 h6
  refine abs_lt.2 ?_
  simp only [Function.comp_apply, Homeomorph.coe_addLeft, Homeomorph.coe_mulLeft₀, Int.cast_sub]
  constructor <;> linarith

end Ends

end FurtherProofs.PropertyP
