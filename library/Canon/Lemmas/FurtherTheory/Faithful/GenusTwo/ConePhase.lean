/-
Phases along the smooth curves of a cone come from one function.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ConeLimit

/-!
# Phases on a cone

Let phases be given along the smooth curves of a cone that may run through the tip, so that near
every point off the tip they come, up to constant factors, from one function.  Then they come from
one function on the whole cone off the tip: the phases along the rays that are `1` at the tip.  For
the change of such phases along a path does not change when the path is scaled, and for small
scales it tends to `1`.

## Main definitions

* `FurtherTheory.Faithful.Tip.IsPhaseSystem`: such phases.

## Main results

* `FurtherTheory.Faithful.Tip.IsPhaseSystem.exists_function`: the function.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful.Tip

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {A : Type*} [CommGroup A]
  [TopologicalSpace A]

/-- Phases along smooth curves in the cone `K` with its tip, near the tip: there is a continuous one
along every curve, and near every point off the tip they come from a function. -/
structure IsPhaseSystem (K : Set W) (r : ℝ) (Ph : (ℝ → W) → (ℝ → A) → Prop) : Prop where
  exists_phase : ∀ w : ℝ → W, ContDiff ℝ ∞ w →
    (∀ t, w t ∈ Metric.ball (0 : W) r ∧ (w t = 0 ∨ w t ∈ K)) → ∃ e : ℝ → A, Continuous e ∧ Ph w e
  exists_local : ∀ y ∈ K ∩ Metric.ball (0 : W) r, ∃ U ∈ 𝓝 y, ∃ β : W → A, ∀ w e, Ph w e →
    ∀ t, w t ∈ U → ∀ᶠ s in 𝓝 t, e s / β (w s) = e t / β (w t)

variable {K : Set W} {r : ℝ} {Ph : (ℝ → W) → (ℝ → A) → Prop}

/-- Phases along two curves that run through the same points near a time, in times that depend
continuously on each other, differ by a constant near that time. -/
theorem IsPhaseSystem.eventually_div_eq (h : IsPhaseSystem K r Ph) {w w' : ℝ → W} {e e' : ℝ → A}
    (hw : Ph w e) (hw' : Ph w' e') {t : ℝ} (ht : w t ∈ K ∩ Metric.ball (0 : W) r) {τ : ℝ → ℝ}
    (hτ : ContinuousAt τ t) (hwτ : ∀ᶠ s in 𝓝 t, w' (τ s) = w s) :
    ∀ᶠ s in 𝓝 t, e s / e' (τ s) = e t / e' (τ t) := by
  obtain ⟨U, hU, β, hβ⟩ := h.exists_local _ ht
  have h1 := hβ w e hw t (mem_of_mem_nhds hU)
  have h2 := hτ.eventually (hβ w' e' hw' (τ t) (hwτ.self_of_nhds ▸ mem_of_mem_nhds hU))
  filter_upwards [h1, h2, hwτ] with s hs hs' hs''
  rw [hs'', hwτ.self_of_nhds] at hs'
  rw [div_eq_div_iff_mul_eq_mul] at hs hs' ⊢
  have h3 : (e s * e' (τ t)) * (β (w t) * β (w s)) = (e t * e' (τ s)) * (β (w t) * β (w s)) := by
    calc (e s * e' (τ t)) * (β (w t) * β (w s)) = (e s * β (w t)) * (e' (τ t) * β (w s)) := by
          simp only [mul_comm, mul_left_comm]
      _ = (e t * β (w s)) * (e' (τ s) * β (w t)) := by rw [hs, hs']
      _ = _ := by simp only [mul_comm, mul_left_comm]
  exact mul_right_cancel h3

/-- The curve that runs from the tip along the ray through `y` up to the scale `c`. -/
def rayCurve (c : ℝ) (y : W) (t : ℝ) : W := (c * expNegInvGlue t) • y

/-- The time at which this curve passes the scale `x`. -/
def rayTime (c x : ℝ) : ℝ := (Real.log (c / x))⁻¹

theorem rayTime_pos {c x : ℝ} (hx : x ∈ Ioo 0 c) : 0 < rayTime c x :=
  inv_pos.2 (Real.log_pos ((one_lt_div hx.1).2 hx.2))

theorem expNegInvGlue_rayTime {c x : ℝ} (hx : x ∈ Ioo 0 c) :
    c * expNegInvGlue (rayTime c x) = x := by
  have hc : 0 < c := hx.1.trans hx.2
  rw [expNegInvGlue, if_neg (not_le.2 (rayTime_pos hx)), rayTime, inv_inv, Real.exp_neg,
    Real.exp_log (div_pos hc hx.1)]
  field_simp

theorem rayTime_expNegInvGlue {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    rayTime c (c * expNegInvGlue t) = t := by
  rw [expNegInvGlue, if_neg (not_le.2 ht), rayTime, div_mul_cancel_left₀ hc.ne', Real.exp_neg,
    inv_inv, Real.log_exp, inv_inv]

theorem continuousAt_rayTime {c x : ℝ} (hx : x ∈ Ioo 0 c) : ContinuousAt (rayTime c) x :=
  ((continuousAt_const.div continuousAt_id hx.1.ne').log
    (div_pos (hx.1.trans hx.2) hx.1).ne').inv₀
    (Real.log_pos ((one_lt_div hx.1).2 hx.2)).ne'

theorem expNegInvGlue_lt_one (t : ℝ) : expNegInvGlue t < 1 := by
  rw [expNegInvGlue]
  split_ifs with h
  · exact one_pos
  · exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 (inv_pos.2 (not_le.1 h)))

theorem tendsto_rayTime {c : ℝ} (hc : 0 < c) : Tendsto (rayTime c) (𝓝[>] 0) (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp
    ((tendsto_inv_nhdsGT_zero.const_mul_atTop hc).congr fun x => (div_eq_mul_inv c x).symm))

/-- Phases along the rays of a cone. -/
structure RayPhases (K : Set W) (r : ℝ) (Ph : (ℝ → W) → (ℝ → A) → Prop) where
  /-- The scale up to which the ray runs. -/
  scale : W → ℝ
  /-- The phase along the ray. -/
  phase : W → ℝ → A
  one_lt_scale : ∀ y ∈ K ∩ Metric.ball (0 : W) r, 1 < scale y
  scale_mul_lt : ∀ y ∈ K ∩ Metric.ball (0 : W) r, scale y * ‖y‖ < r
  continuous_phase : ∀ y ∈ K ∩ Metric.ball (0 : W) r, Continuous (phase y)
  isPhase : ∀ y ∈ K ∩ Metric.ball (0 : W) r, Ph (rayCurve (scale y) y) (phase y)

/-- A phase system has phases along the rays. -/
theorem IsPhaseSystem.nonempty_rayPhases (hK : SmoothCone K) (h : IsPhaseSystem K r Ph) :
    Nonempty (RayPhases K r Ph) := by
  have h1 : ∀ y : W, ∃ (c : ℝ) (e : ℝ → A), y ∈ K ∩ Metric.ball (0 : W) r →
      1 < c ∧ c * ‖y‖ < r ∧ Continuous e ∧ Ph (rayCurve c y) e := fun y => by
    by_cases hy : y ∈ K ∩ Metric.ball (0 : W) r
    · have hyr := mem_ball_zero_iff.1 hy.2
      obtain ⟨c, hc1, hc⟩ : ∃ c : ℝ, 1 < c ∧ c * ‖y‖ < r := by
        rcases (norm_nonneg y).eq_or_lt with h0 | h0
        · exact ⟨2, one_lt_two, by rw [← h0, mul_zero]; exact h0 ▸ hyr⟩
        · obtain ⟨c, hc1, hc⟩ := exists_between ((one_lt_div h0).2 hyr)
          exact ⟨c, hc1, (lt_div_iff₀ h0).1 hc⟩
      obtain ⟨e, he, hPh⟩ := h.exists_phase (rayCurve c y)
        ((contDiff_const.mul expNegInvGlue.contDiff).smul contDiff_const) fun t => by
          refine ⟨?_, ?_⟩
          · have h2 := mul_nonneg (one_pos.trans hc1).le (expNegInvGlue.nonneg t)
            rw [mem_ball_zero_iff, rayCurve, norm_smul, Real.norm_of_nonneg h2]
            refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (norm_nonneg y)) hc
            exact mul_le_of_le_one_right (one_pos.trans hc1).le (expNegInvGlue_lt_one t).le
          · rcases le_or_gt t 0 with ht | ht
            · exact Or.inl (by rw [rayCurve, expNegInvGlue.zero_of_nonpos ht, mul_zero, zero_smul])
            · exact Or.inr (hK.smul_mem _ (mul_pos (one_pos.trans hc1)
                (expNegInvGlue.pos_of_pos ht)) y hy.1)
      exact ⟨c, e, fun _ => ⟨hc1, hc, he, hPh⟩⟩
    · exact ⟨0, fun _ => 1, fun hy' => absurd hy' hy⟩
  choose c e hce using h1
  exact ⟨⟨c, e, fun y hy => (hce y hy).1, fun y hy => (hce y hy).2.1, fun y hy => (hce y hy).2.2.1,
    fun y hy => (hce y hy).2.2.2⟩⟩

namespace RayPhases

variable (D : RayPhases K r Ph)

/-- The phases along the rays that are `1` at the tip, as a function on the cone. -/
def value (y : W) : A := D.phase y (rayTime (D.scale y) 1) / D.phase y 0

/-- The function is parallel along the rays and tends to `1` at the tip. -/
theorem value_smul [IsTopologicalGroup A] [T2Space A] (hK : SmoothCone K)
    (h : IsPhaseSystem K r Ph) {y : W}
    (hy : y ∈ K ∩ Metric.ball (0 : W) r) {μ : ℝ} (hμ : μ ∈ Ioc (0 : ℝ) 1) :
    D.value (μ • y) = D.phase y (rayTime (D.scale y) μ) / D.phase y 0 := by
  have hμy : μ • y ∈ K ∩ Metric.ball (0 : W) r := ⟨hK.smul_mem μ hμ.1 y hy.1, by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hμ.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg y) hμ.2).trans_lt (mem_ball_zero_iff.1 hy.2)⟩
  have hc := D.one_lt_scale y hy
  have hc' := D.one_lt_scale _ hμy
  set c := D.scale y
  set c' := D.scale (μ • y)
  have h1 : (1 : ℝ) ∈ Ioo 0 c' := ⟨one_pos, hc'⟩
  -- the scale at the time `t` on the second ray
  have hscale : ∀ t ∈ Ioc 0 (rayTime c' 1), c' * expNegInvGlue t ≤ 1 := fun t ht =>
    (mul_le_mul_of_nonneg_left (expNegInvGlue.monotone ht.2) (one_pos.trans hc').le).trans_eq
      (expNegInvGlue_rayTime h1)
  have hin : ∀ t ∈ Ioc 0 (rayTime c' 1), μ * (c' * expNegInvGlue t) ∈ Ioo 0 c := fun t ht =>
    ⟨mul_pos hμ.1 (mul_pos (one_pos.trans hc') (expNegInvGlue.pos_of_pos ht.1)),
      (mul_le_one₀ hμ.2 (mul_nonneg (one_pos.trans hc').le (expNegInvGlue.nonneg t))
        (hscale t ht)).trans_lt hc⟩
  have hcont : Continuous fun t => μ * (c' * expNegInvGlue t) :=
    continuous_const.mul (continuous_const.mul (expNegInvGlue.contDiff (n := 0)).continuous)
  have key : ∀ t ∈ Ioc 0 (rayTime c' 1), D.phase (μ • y) t /
      D.phase y (rayTime c (μ * (c' * expNegInvGlue t))) =
      D.phase (μ • y) (rayTime c' 1) / D.phase y (rayTime c μ) := fun t ht => by
    have h2 := eq_of_eventually_eq (f := fun t => D.phase (μ • y) t /
      D.phase y (rayTime c (μ * (c' * expNegInvGlue t)))) isPreconnected_Ioc (fun t ht => ?_) ht
      (right_mem_Ioc.2 (rayTime_pos h1))
    · rwa [expNegInvGlue_rayTime h1, mul_one] at h2
    · refine h.eventually_div_eq (D.isPhase _ hμy) (D.isPhase _ hy) (τ := fun t =>
        rayTime c (μ * (c' * expNegInvGlue t))) ?_
        ((continuousAt_rayTime (hin t ht)).comp (f := fun t => μ * (c' * expNegInvGlue t))
          hcont.continuousAt) ?_
      · refine ⟨hK.smul_mem _ (mul_pos (one_pos.trans hc') (expNegInvGlue.pos_of_pos ht.1)) _
          hμy.1, ?_⟩
        rw [mem_ball_zero_iff, rayCurve, norm_smul, Real.norm_of_nonneg
          (mul_nonneg (one_pos.trans hc').le (expNegInvGlue.nonneg t))]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hscale t ht)).trans_lt
          (mem_ball_zero_iff.1 hμy.2)
      · filter_upwards [hcont.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (hin t ht))]
          with s hs
        rw [rayCurve, expNegInvGlue_rayTime hs, rayCurve, smul_smul, mul_comm μ]
  have hlim : Tendsto (fun t => D.phase (μ • y) t /
      D.phase y (rayTime c (μ * (c' * expNegInvGlue t)))) (𝓝[>] 0)
      (𝓝 (D.phase (μ • y) 0 / D.phase y 0)) := by
    refine (((D.continuous_phase _ hμy).tendsto 0).mono_left nhdsWithin_le_nhds).div'
      (((D.continuous_phase _ hy).tendsto 0).comp ((tendsto_rayTime (one_pos.trans hc)).comp
        (tendsto_nhdsWithin_iff.2 ⟨((hcont.tendsto 0).mono_left nhdsWithin_le_nhds).trans_eq
          (by rw [expNegInvGlue.zero, mul_zero, mul_zero]), ?_⟩)))
    filter_upwards [self_mem_nhdsWithin] with t ht using
      mul_pos hμ.1 (mul_pos (one_pos.trans hc') (expNegInvGlue.pos_of_pos ht))
  have h3 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (by
    filter_upwards [Ioc_mem_nhdsGT (rayTime_pos h1)] with t ht using (key t ht).symm))
  rw [div_eq_div_iff_mul_eq_mul] at h3
  rw [value, div_eq_div_iff_mul_eq_mul]
  exact h3.symm.trans (mul_comm _ _)

/-- Along a ray the function is parallel to every local function. -/
theorem value_div_eq [IsTopologicalGroup A] [T2Space A] (hK : SmoothCone K)
    (h : IsPhaseSystem K r Ph) {y : W} (hy : y ∈ K ∩ Metric.ball (0 : W) r) {U : Set W} {β : W → A}
    (hβ : ∀ w e, Ph w e → ∀ t, w t ∈ U → ∀ᶠ s in 𝓝 t, e s / β (w s) = e t / β (w t)) {μ ν : ℝ}
    (hμ : μ ∈ Ioc (0 : ℝ) 1) (hν : ν ∈ Ioc (0 : ℝ) 1) (hU : ∀ x ∈ uIcc μ ν, x • y ∈ U) :
    D.value (μ • y) / β (μ • y) = D.value (ν • y) / β (ν • y) := by
  have hc := D.one_lt_scale y hy
  have hsub : uIcc μ ν ⊆ Ioo 0 (D.scale y) := fun x hx =>
    ⟨(lt_min hμ.1 hν.1).trans_le hx.1, (hx.2.trans (max_le hμ.2 hν.2)).trans_lt hc⟩
  have key := eq_of_eventually_eq
    (f := fun x : ℝ => D.phase y (rayTime (D.scale y) x) / β (x • y)) isPreconnected_uIcc
    (fun x hx => ?_) (left_mem_uIcc (a := μ) (b := ν)) right_mem_uIcc
  · rw [D.value_smul hK h hy hμ, D.value_smul hK h hy hν, div_right_comm, key, div_right_comm]
  · have h1 : ∀ x ∈ Ioo 0 (D.scale y), rayCurve (D.scale y) y (rayTime (D.scale y) x) = x • y :=
      fun x hx => by rw [rayCurve, expNegInvGlue_rayTime hx]
    have h2 := (continuousAt_rayTime (hsub hx)).eventually
      (hβ _ _ (D.isPhase y hy) _ ((h1 x (hsub hx)).symm ▸ hU x hx))
    filter_upwards [h2, isOpen_Ioo.mem_nhds (hsub hx)] with x' hx' hx''
    rwa [h1 x' hx'', h1 x (hsub hx)] at hx'

/-- Scaling a path does not change how far the function is from being parallel along it. -/
theorem change_eq [IsTopologicalGroup A] [T2Space A] (hK : SmoothCone K)
    (h : IsPhaseSystem K r Ph) {q : ℝ → W} (hq : Continuous q)
    (hqK : ∀ t, q t ∈ K ∩ Metric.ball (0 : W) r) {E : Ioc (0 : ℝ) 1 → ℝ → A}
    (hE : ∀ x : Ioc (0 : ℝ) 1, Ph (fun t => x.1 • q t) (E x)) (x x' : Ioc (0 : ℝ) 1) {a c : ℝ}
    (hac : a ≤ c) :
    (E x c / D.value (x.1 • q c)) / (E x a / D.value (x.1 • q a)) =
      (E x' c / D.value (x'.1 • q c)) / (E x' a / D.value (x'.1 • q a)) := by
  let g : Ioc (0 : ℝ) 1 → ℝ → A := fun x t => E x t / D.value (x.1 • q t)
  have : PreconnectedSpace (Ioc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioc
  refine PreconnectedSpace.induction₂' (fun x x' => g x c / g x a = g x' c / g x' a)
    (fun x₀ => ?_) ⟨fun _ _ _ => Eq.trans⟩ x x'
  have key : ∀ t₀ ∈ Icc a c, ∀ᶠ z : Ioc (0 : ℝ) 1 × ℝ in 𝓝 (x₀, t₀),
      ∀ᶠ s in 𝓝 z.2, g z.1 s / g x₀ s = g z.1 z.2 / g x₀ z.2 := fun t₀ _ => by
    have hy : x₀.1 • q t₀ ∈ K ∩ Metric.ball (0 : W) r := ⟨hK.smul_mem _ x₀.2.1 _ (hqK t₀).1, by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg x₀.2.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) x₀.2.2).trans_lt
        (mem_ball_zero_iff.1 (hqK t₀).2)⟩
    obtain ⟨U, hU, β, hβ⟩ := h.exists_local _ hy
    obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, ∀ x : Ioc (0 : ℝ) 1, ∀ t, dist x x₀ < ε → dist t t₀ < ε →
        x.1 • q t ∈ U := by
      have h1 : Continuous fun z : Ioc (0 : ℝ) 1 × ℝ => z.1.1 • q z.2 :=
        (continuous_subtype_val.comp continuous_fst).smul (hq.comp continuous_snd)
      obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 (h1.continuousAt.preimage_mem_nhds
        (x := (x₀, t₀)) hU)
      exact ⟨ε, hε, fun x t hx ht => h2 (show dist (x, t) (x₀, t₀) < ε by
        rw [Prod.dist_eq]
        exact max_lt hx ht)⟩
    filter_upwards [Metric.ball_mem_nhds (x₀, t₀) hε] with ⟨x, t⟩ hz
    have hz' : dist (x, t) (x₀, t₀) < ε := hz
    rw [Prod.dist_eq] at hz'
    have hx : dist x x₀ < ε := (le_max_left _ _).trans_lt hz'
    have ht : dist t t₀ < ε := (le_max_right _ _).trans_lt hz'
    -- on the box the function is parallel in the direction of the rays
    have hray : ∀ s, dist s t₀ < ε → D.value (x.1 • q s) / β (x.1 • q s) =
        D.value (x₀.1 • q s) / β (x₀.1 • q s) := fun s hs => by
      refine D.value_div_eq hK h (hqK s) hβ x.2 x₀.2 fun μ hμ => ?_
      have hμ' : μ ∈ Ioc (0 : ℝ) 1 :=
        ⟨(lt_min x.2.1 x₀.2.1).trans_le hμ.1, hμ.2.trans (max_le x.2.2 x₀.2.2)⟩
      refine hεU ⟨μ, hμ'⟩ s ?_ hs
      refine lt_of_le_of_lt ?_ hx
      rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
      rw [uIcc_comm] at hμ
      exact abs_sub_left_of_mem_uIcc hμ
    have h1 := hβ _ _ (hE x) t (hεU x t hx ht)
    have h2 := hβ _ _ (hE x₀) t (hεU x₀ t (by rwa [dist_self]) ht)
    have h3 : ∀ s, dist s t₀ < ε → g x s / g x₀ s =
        (E x s / β (x.1 • q s)) / (E x₀ s / β (x₀.1 • q s)) := fun s hs => by
      have h4 := hray s hs
      rw [div_eq_div_iff_mul_eq_mul] at h4
      simp only [g]
      rw [div_div_div_eq, div_div_div_eq, div_eq_div_iff_mul_eq_mul]
      calc E x s * D.value (x₀.1 • q s) * (β (x.1 • q s) * E x₀ s)
          = E x s * E x₀ s * (D.value (x₀.1 • q s) * β (x.1 • q s)) := by
            simp only [mul_assoc, mul_comm, mul_left_comm]
        _ = E x s * E x₀ s * (D.value (x.1 • q s) * β (x₀.1 • q s)) := by rw [h4]
        _ = _ := by simp only [mul_assoc, mul_comm, mul_left_comm]
    filter_upwards [h1, h2, Metric.isOpen_ball.mem_nhds (show t ∈ Metric.ball t₀ ε from ht)]
      with s hs hs' hs''
    rw [h3 s hs'', h3 t ht, hs, hs']
  filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun x t => ∀ᶠ s in 𝓝 t, g x s / g x₀ s = g x t / g x₀ t) key] with x hx
  have h1 := eq_of_eventually_eq (f := fun t => g x t / g x₀ t) isPreconnected_Icc hx
    (right_mem_Icc.2 hac) (left_mem_Icc.2 hac)
  rw [div_eq_div_iff_div_eq_div] at h1
  exact ⟨h1.symm, h1⟩

/-- A phase along a part of a ray that leads to the tip: divided by the function it is the value of
the phase at the tip. -/
theorem div_value_eq [IsTopologicalGroup A] [T2Space A] (hK : SmoothCone K)
    (h : IsPhaseSystem K r Ph) {y : W} (hy : y ∈ K ∩ Metric.ball (0 : W) r) {w : ℝ → W} {e : ℝ → A}
    (hwe : Ph w e) (he : Continuous e) {J : Set ℝ} (hJ : IsPreconnected J) (hJo : IsOpen J)
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hσJ : ∀ t ∈ J, σ t ∈ Ioc (0 : ℝ) 1 ∧ w t = σ t • y)
    {l : Filter ℝ} [l.NeBot] (hJl : J ∈ l) {a : ℝ} (hl : l ≤ 𝓝 a) (hσl : Tendsto σ l (𝓝[>] 0))
    {t : ℝ} (ht : t ∈ J) : e t / D.value (w t) = e a := by
  have hc := D.one_lt_scale y hy
  have h1 : ∀ t ∈ J, e t / D.value (w t) =
      e t / D.phase y (rayTime (D.scale y) (σ t)) * D.phase y 0 := fun t ht => by
    rw [(hσJ t ht).2, D.value_smul hK h hy (hσJ t ht).1, div_div_eq_mul_div, mul_div_right_comm]
  have h2 : ∀ s ∈ J, ∀ t ∈ J, e s / D.value (w s) = e t / D.value (w t) := fun s hs t ht => by
    rw [h1 s hs, h1 t ht]
    congr 1
    refine eq_of_eventually_eq (f := fun t => e t / D.phase y (rayTime (D.scale y) (σ t))) hJ
      (fun t ht => ?_) hs ht
    have h3 : σ t ∈ Ioo 0 (D.scale y) := ⟨(hσJ t ht).1.1, (hσJ t ht).1.2.trans_lt hc⟩
    refine h.eventually_div_eq hwe (D.isPhase y hy)
      (τ := fun t => rayTime (D.scale y) (σ t)) ?_
      ((continuousAt_rayTime h3).comp (f := σ) hσ.continuousAt) ?_
    · rw [(hσJ t ht).2]
      refine ⟨hK.smul_mem _ (hσJ t ht).1.1 _ hy.1, ?_⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hσJ t ht).1.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg y) (hσJ t ht).1.2).trans_lt
        (mem_ball_zero_iff.1 hy.2)
    · filter_upwards [hJo.mem_nhds ht] with s hs
      rw [rayCurve, expNegInvGlue_rayTime ⟨(hσJ s hs).1.1, (hσJ s hs).1.2.trans_lt hc⟩,
        (hσJ s hs).2]
  have h3 : Tendsto (fun t => e t / D.phase y (rayTime (D.scale y) (σ t)) * D.phase y 0) l
      (𝓝 (e a / D.phase y 0 * D.phase y 0)) :=
    (((he.tendsto a).mono_left hl).div' (((D.continuous_phase y hy).tendsto 0).comp
      ((tendsto_rayTime (one_pos.trans hc)).comp hσl))).mul_const _
  rw [div_mul_cancel] at h3
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h3
  filter_upwards [hJl] with s hs
  rw [← h1 s hs, h2 t ht s hs]

/-- The function is parallel along every path. -/
theorem div_value_path [IsTopologicalGroup A] [T2Space A] [CompleteSpace W] (hK : SmoothCone K)
    (h : IsPhaseSystem K r Ph) {q : ℝ → W} (hq : ContDiff ℝ ∞ q)
    (hqK : ∀ t, q t ∈ K ∩ Metric.ball (0 : W) r) {y z : W} (hy : ∀ t < 2 / 5, q t = y)
    (hz : ∀ t > 3 / 5, q t = z) {e : ℝ → A} (he : Ph q e) :
    e (13 / 20) / D.value z = e (7 / 20) / D.value y := by
  have hq' := hq.continuous
  have hball : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ t, x • q t ∈ K ∩ Metric.ball (0 : W) r := fun x hx t =>
    ⟨hK.smul_mem _ hx.1 _ (hqK t).1, by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hx.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hx.2).trans_lt
        (mem_ball_zero_iff.1 (hqK t).2)⟩
  -- phases along the scaled paths
  have hE : ∀ x : Ioc (0 : ℝ) 1, ∃ E : ℝ → A, Ph (fun t => x.1 • q t) E := fun x => by
    obtain ⟨E, -, hE⟩ := h.exists_phase (fun t => x.1 • q t) (contDiff_const.smul hq) fun t =>
      ⟨(hball x.1 x.2 t).2, Or.inr (hball x.1 x.2 t).1⟩
    exact ⟨E, hE⟩
  choose E hE using hE
  -- loops through the tip that contain the scaled paths
  let F : ℝ → W := fun t => bump t • q t
  have hF : ContDiff ℝ ∞ F := contDiff_bump.smul hq
  have hF0 : ∀ t ∉ Ioo (0 : ℝ) 1, F t = 0 := fun t ht => by
    simp only [F, bump_eq_zero ht, zero_smul]
  have hsize : ∀ j, loopSize j ∈ Ioc (0 : ℝ) 1 := fun j =>
    ⟨loopSize_pos j, pow_le_one₀ (by norm_num) (by norm_num)⟩
  let G : ℕ → ℝ → W := fun j t => loopSize j • F t
  have hG0 : ∀ j, ∀ t ∉ Ioo (0 : ℝ) 1, G j t = 0 := fun j t ht => by
    simp only [G, hF0 t ht, smul_zero]
  have hGK : ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, G j t ∈ K ∩ Metric.ball (0 : W) r := fun j t ht => by
    simp only [G, F, smul_smul]
    exact hball _ ⟨mul_pos (hsize j).1 (bump_pos ht),
      mul_le_one₀ (hsize j).2 (bump_pos ht).le (bump_le_one t)⟩ t
  obtain ⟨f, hf, hfG⟩ := h.exists_phase (chain G) (contDiff_chain
    (fun j => contDiff_const.smul hF) fun m => by
      obtain ⟨B, hB, hBF⟩ := exists_norm_iteratedFDeriv_le hF hF0 m
      refine ⟨B, hB, fun j t => ?_⟩
      rw [iteratedFDeriv_const_smul_apply' (hF.of_le (by exact_mod_cast le_top)).contDiffAt,
        norm_smul, Real.norm_of_nonneg (loopSize_pos j).le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hBF t) (loopSize_pos j).le) fun t => by
    rcases chain_mem hG0 t with h | ⟨j, u, hu, h⟩
    · exact h ▸ ⟨Metric.mem_ball_self (Metric.pos_of_mem_ball (hqK 0).2), Or.inl rfl⟩
    · exact h ▸ ⟨(hGK j u hu).2, Or.inr (hGK j u hu).1⟩
  -- the times of the `j`-th loop
  let T : ℕ → ℝ → ℝ := fun j u => (u + 1) / 2 ^ (j + 1)
  have hT : ∀ j, Continuous (T j) := fun j => by simp only [T]; fun_prop
  have hTmono : ∀ j, StrictMono (T j) := fun j u v huv => by
    simp only [T]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  let S : ℕ → ℝ → ℝ := fun j t => 2 ^ (j + 1) * t - 1
  have hS : ∀ j, Continuous (S j) := fun j => by simp only [S]; fun_prop
  have hTS : ∀ j t, T j (S j t) = t := fun j t => by simp only [T, S]; field_simp; ring
  have hST : ∀ j u, S j (T j u) = u := fun j u => by simp only [T, S]; field_simp; ring
  have hyK : y ∈ K ∩ Metric.ball (0 : W) r := hy 0 (by norm_num) ▸ hqK 0
  have hzK : z ∈ K ∩ Metric.ball (0 : W) r := hz 1 (by norm_num) ▸ hqK 1
  -- both ends of the `j`-th loop run along rays
  have hend : ∀ y' ∈ K ∩ Metric.ball (0 : W) r, ∀ u₁ u₂ a u : ℝ, Ioo u₁ u₂ ⊆ Ioo 0 1 →
      (∀ t ∈ Ioo u₁ u₂, q t = y') → a ∈ Icc u₁ u₂ → bump a = 0 → u ∈ Ioo u₁ u₂ → bump u = 1 →
      ∀ j, f (T j u) / D.value (loopSize j • y') = f (T j a) := by
    intro y' hy' u₁ u₂ a u h01 hqy ha hba hu hbu j
    have hSJ : ∀ t ∈ Ioo (T j u₁) (T j u₂), S j t ∈ Ioo u₁ u₂ := fun t ht => by
      rw [← hTS j t] at ht
      exact ⟨(hTmono j).lt_iff_lt.1 ht.1, (hTmono j).lt_iff_lt.1 ht.2⟩
    have hσJ : ∀ t ∈ Ioo (T j u₁) (T j u₂), loopSize j * bump (S j t) ∈ Ioc (0 : ℝ) 1 ∧
        chain G t = (loopSize j * bump (S j t)) • y' := fun t ht => by
      have h1 := hSJ t ht
      have h2 := chain_eq hG0 (j := j) (Ioo_subset_Icc_self (h01 h1))
      rw [show (S j t + 1) / 2 ^ (j + 1) = t from hTS j t] at h2
      refine ⟨⟨mul_pos (hsize j).1 (bump_pos (h01 h1)),
        mul_le_one₀ (hsize j).2 (bump_pos (h01 h1)).le (bump_le_one _)⟩, h2.trans ?_⟩
      simp only [G, F, smul_smul, hqy _ h1]
    have hne : (𝓝[Ioo (T j u₁) (T j u₂)] (T j a)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot,
        closure_Ioo ((hTmono j) (hu.1.trans hu.2)).ne]
      exact ⟨(hTmono j).monotone ha.1, (hTmono j).monotone ha.2⟩
    have hσ : Continuous fun t => loopSize j * bump (S j t) :=
      continuous_const.mul (contDiff_bump.continuous.comp (hS j))
    have h1 := D.div_value_eq hK h hy' hfG hf isPreconnected_Ioo isOpen_Ioo hσ hσJ
      (l := 𝓝[Ioo (T j u₁) (T j u₂)] (T j a)) self_mem_nhdsWithin nhdsWithin_le_nhds
      (tendsto_nhdsWithin_iff.2 ⟨((hσ.tendsto _).mono_left nhdsWithin_le_nhds).trans_eq
        (by rw [hST, hba, mul_zero]), by
        filter_upwards [self_mem_nhdsWithin] with t ht using (hσJ t ht).1.1⟩)
      (t := T j u) ⟨hTmono j hu.1, hTmono j hu.2⟩
    rwa [chain_eq hG0 (Ioo_subset_Icc_self (h01 hu)), show G j u = loopSize j • y' by
      simp only [G, F, hbu, one_smul, hqy u hu]] at h1
  have hleft := hend y hyK 0 (2 / 5) 0 (7 / 20) (Ioo_subset_Ioo_right (by norm_num))
    (fun t ht => hy t ht.2) (by norm_num) (bump_eq_zero (by simp)) (by norm_num)
    (bump_eq_one (by norm_num))
  have hright := hend z hzK (3 / 5) 1 1 (13 / 20) (Ioo_subset_Ioo_left (by norm_num))
    (fun t ht => hz t ht.1) (by norm_num) (bump_eq_zero (by simp)) (by norm_num)
    (bump_eq_one (by norm_num))
  -- the middle of the `j`-th loop is a scaled path
  have hmid : ∀ j, E ⟨loopSize j, hsize j⟩ (13 / 20) / f (T j (13 / 20)) =
      E ⟨loopSize j, hsize j⟩ (7 / 20) / f (T j (7 / 20)) := fun j => by
    refine eq_of_eventually_eq (f := fun u => E ⟨loopSize j, hsize j⟩ u / f (T j u))
      (J := Ioo (1 / 3) (2 / 3)) isPreconnected_Ioo (fun u hu => ?_) (by norm_num) (by norm_num)
    refine h.eventually_div_eq (hE _) hfG (hball _ (hsize j) u) (hT j).continuousAt ?_
    filter_upwards [isOpen_Ioo.mem_nhds hu] with s hs
    rw [show T j s = (s + 1) / 2 ^ (j + 1) from rfl,
      chain_eq hG0 ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    simp only [G, F, bump_eq_one (Ioo_subset_Icc_self hs), one_smul]
  have hqa : q (7 / 20) = y := hy _ (by norm_num)
  have hqc : q (13 / 20) = z := hz _ (by norm_num)
  let one : Ioc (0 : ℝ) 1 := ⟨1, one_pos, le_rfl⟩
  have hκ : ∀ j, (E one (13 / 20) / D.value z) / (E one (7 / 20) / D.value y) =
      f (T j 1) / f (T j 0) := fun j => by
    have h1 := D.change_eq hK h hq' hqK hE one ⟨loopSize j, hsize j⟩
      (show (7 / 20 : ℝ) ≤ 13 / 20 by norm_num)
    rw [hqa, hqc, one_smul, one_smul] at h1
    have h2 := hmid j
    rw [div_eq_div_iff_div_eq_div] at h2
    rw [h1, ← hleft j, ← hright j, div_div_div_comm, h2, div_div_div_comm]
  have hT0 : ∀ u : ℝ, Tendsto (fun j => T j u) atTop (𝓝 0) := fun u => by
    have h1 : Tendsto (fun j : ℕ => (u + 1) / 2 * (1 / 2 : ℝ) ^ j) atTop (𝓝 ((u + 1) / 2 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at h1
    exact h1.congr fun j => by simp only [T, pow_succ, one_div, inv_pow]; field_simp
  have h1 : (E one (13 / 20) / D.value z) / (E one (7 / 20) / D.value y) = 1 := by
    have h2 : Tendsto (fun j => f (T j 1) / f (T j 0)) atTop (𝓝 (f 0 / f 0)) :=
      ((hf.tendsto 0).comp (hT0 1)).div' ((hf.tendsto 0).comp (hT0 0))
    rw [div_self'] at h2
    exact tendsto_nhds_unique (tendsto_const_nhds.congr hκ) h2
  have h2 : e (13 / 20) / E one (13 / 20) = e (7 / 20) / E one (7 / 20) := by
    refine eq_of_eventually_eq (f := fun u => e u / E one u) (J := univ) isPreconnected_univ
      (fun u _ => ?_) (mem_univ _) (mem_univ _)
    exact h.eventually_div_eq he (hE one) (hqK u) (τ := id) continuousAt_id
      (Eventually.of_forall fun s => one_smul ℝ (q s))
  rw [div_eq_one] at h1
  calc e (13 / 20) / D.value z
      = e (13 / 20) / E one (13 / 20) * (E one (13 / 20) / D.value z) := by
        rw [div_mul_div_cancel]
    _ = e (7 / 20) / D.value y := by rw [h1, h2, div_mul_div_cancel]

end RayPhases

/-- **Phases on a cone come from one function.**  Along every smooth curve through the cone with its
tip the phases are, off the tip, this function up to a locally constant factor, and the function has
a limit at the tip. -/
theorem IsPhaseSystem.exists_function [IsTopologicalGroup A] [T2Space A] [CompleteSpace W]
    (hK : SmoothCone K) (hr : 0 < r) (h : IsPhaseSystem K r Ph) :
    ∃ b : W → A, (∃ l : A, Tendsto b (𝓝[K] 0) (𝓝 l)) ∧ ∀ w e, Ph w e → ContDiff ℝ ∞ w →
      (∀ t, w t ∈ Metric.ball (0 : W) r ∧ (w t = 0 ∨ w t ∈ K)) →
      ∀ t, w t ∈ K → ∀ᶠ s in 𝓝 t, e s / b (w s) = e t / b (w t) := by
  obtain ⟨D⟩ := h.nonempty_rayPhases hK
  have key : ∀ w e, Ph w e → ContDiff ℝ ∞ w →
      (∀ t, w t ∈ Metric.ball (0 : W) r ∧ (w t = 0 ∨ w t ∈ K)) →
      ∀ t, w t ∈ K → ∀ᶠ s in 𝓝 t, e s / D.value (w s) = e t / D.value (w t) := by
    intro w e he hw hwK t₀ ht₀
    have hnear : ∀ᶠ s in 𝓝 t₀, w s ∈ K := by
      by_cases h0 : w t₀ = 0
      · exact Eventually.of_forall fun s => (hwK s).2.elim (fun h => h ▸ h0 ▸ ht₀) id
      · filter_upwards [hw.continuous.continuousAt.eventually_ne h0] with s hs using
          (hwK s).2.resolve_left hs
    obtain ⟨ε, hε, hεK⟩ := Metric.eventually_nhds_iff_ball.1 hnear
    filter_upwards [Metric.ball_mem_nhds t₀ hε] with s hs
    -- the path from `w t₀` to `w s`
    let τ : ℝ → ℝ := fun u => t₀ + Real.smoothTransition (5 * u - 2) * (s - t₀)
    have hτ : ContDiff ℝ ∞ τ := contDiff_const.add ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul contDiff_const)
    have hτK : ∀ u, w (τ u) ∈ K ∩ Metric.ball (0 : W) r := fun u => ⟨hεK _ (by
      rw [Metric.mem_ball, Real.dist_eq, show τ u - t₀ =
        Real.smoothTransition (5 * u - 2) * (s - t₀) by simp only [τ]; ring, abs_mul,
        abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans_lt hs),
      (hwK _).1⟩
    have hτ0 : ∀ u < 2 / 5, τ u = t₀ := fun u hu => by
      simp only [τ, Real.smoothTransition.zero_of_nonpos (x := 5 * u - 2) (by linarith), zero_mul,
        add_zero]
    have hτ1 : ∀ u > 3 / 5, τ u = s := fun u hu => by
      simp only [τ, Real.smoothTransition.one_of_one_le (x := 5 * u - 2) (by linarith), one_mul,
        add_sub_cancel]
    obtain ⟨f, -, hf⟩ := h.exists_phase (w ∘ τ) (hw.comp hτ) fun u => hwK (τ u)
    have h1 := D.div_value_path hK h (hw.comp hτ) hτK
      (fun u hu => by rw [Function.comp_apply, hτ0 u hu])
      (fun u hu => by rw [Function.comp_apply, hτ1 u hu]) hf
    have h2 : f (13 / 20) / e (τ (13 / 20)) = f (7 / 20) / e (τ (7 / 20)) :=
      eq_of_eventually_eq (f := fun u => f u / e (τ u)) (J := univ) isPreconnected_univ
        (fun u _ => h.eventually_div_eq hf he (hτK u) hτ.continuous.continuousAt
          (Eventually.of_forall fun _ => rfl)) (mem_univ _) (mem_univ _)
    rw [hτ0 (7 / 20) (by norm_num), hτ1 (13 / 20) (by norm_num), div_eq_div_iff_div_eq_div] at h2
    rw [div_eq_div_iff_div_eq_div] at h1 ⊢
    rw [← h2, h1]
  refine ⟨D.value, HasPhases.exists_tendsto hK hr fun w hw hwK => ?_, key⟩
  obtain ⟨e, he, hPh⟩ := h.exists_phase w hw hwK
  exact ⟨e, he, key w e hPh hw hwK⟩

end FurtherTheory.Faithful.Tip

end
