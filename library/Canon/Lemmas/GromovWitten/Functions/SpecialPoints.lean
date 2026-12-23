/-
Values at the critical points and nodes of a varying model curve.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.FamilyLimit.Holomorphic

/-!
# Values at the special points

A family of holomorphic functions on model curves that tend to `D(w₀)` converges at the special
points: at the critical points of the models, and at the two critical points of a neck taken
together, where the node may be smoothed or not, in the family and in the limit.

## Main results

* `IsHolomorphicFamily.eventually_norm_sub_le`: near a node.
* `IsHolomorphicFamily.tendsto_sum_specialPoint`: at the special points.
-/

open Set Metric Filter Topology Function

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C}

/-- A special point is the model point of its number. -/
theorem specialPoint_eq_modelPoint {w : Param F.crit C.nodes n} (hw : ‖w‖ < 1 / 8)
    (s : Cut F.crit C.nodes) :
    F.specialPoint w hw s = F.modelPoint w hw (pieceSource w s) (F.specialValue w s) := by
  have hs : pieceSource w (pieceSource w s) = pieceSource w s :=
    F.pieceSource_self w ⟨_, (specialValue_mem hw s).1⟩
  refine (modelPoint_eq ?_).symm
  rw [hs, modelCoord_of_source hs]
  rfl

variable {α ι : Type*} {w : α → Param F.crit C.nodes n} {hw : ∀ a, ‖w a‖ < 1 / 8}
  {p : α → ι → F.core} {p₀ : ι → F.core} {Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ}
  {w₀ : Param F.crit C.nodes n}

namespace IsHolomorphicFamily

variable [Finite ι] {u : Ultrafilter α}

/-- **Near a node that is not smoothed in the limit** the functions are near the value of the limit
there, also where the node is smoothed in the family. -/
theorem eventually_norm_sub_le (h : IsHolomorphicFamily (u : Filter α) w₀ hw p p₀ Φ)
    (hw₀ : ‖w₀‖ < 1 / 8) {k : Fin C.nodes} (hk : (w₀.2.1 k).2 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ᶠ a in (u : Filter α), ∀ (b : Bool) (z : ℂ), ((w a).2.1 k).2 = 0 ∨ z ≠ 0 →
      ‖z‖ ≤ r → ‖((w a).2.1 k).2 / z‖ ≤ r →
      ‖Φ a (F.modelPoint (w a) (hw a) (.inr (k, b)) z) - pieceLim u Φ w₀ (.inr (k, b)) 0‖ ≤ ε := by
  set c := pieceLim u Φ w₀ (.inr (k, false)) 0 with hc
  have hcb : ∀ b, pieceLim u Φ w₀ (.inr (k, b)) 0 = c := fun b => by
    rcases b with _ | _
    exacts [rfl, (h.pieceLim_zero hw₀ hk).symm]
  simp only [hcb]
  have hdom : ∀ b, (0 : ℂ) ∈ modelDom w₀ (.inr (k, b) : Cut F.crit C.nodes) := fun b =>
    ⟨Or.inl hk, by
      simp only [pieceRadius, hk, zero_div, add_zero, zero_add]
      linarith [(Param.norm_node_lt hw₀ k).1]⟩
  have hcont : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ b, ‖pieceLim u Φ w₀ (.inr (k, b)) z - c‖ < ε / 2 :=
    eventually_all.2 fun b => by
      have h1 := (h.differentiableAt_pieceLim hw₀ (hdom b)).continuousAt.sub
        (continuousAt_const (y := c))
      refine h1.norm.eventually_lt continuousAt_const ?_
      simpa [hcb] using half_pos hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hcont
  obtain ⟨r, hr0, hr⟩ := exists_between (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 2))
  have hrδ := hr.trans_le (min_le_left _ _)
  have hr2 := hr.trans_le (min_le_right _ _)
  have hsph : ∀ b, sphere (0 : ℂ) r ⊆ modelCore w₀ (.inr (k, b) : Cut F.crit C.nodes) := by
    intro b y hy
    have hy' : ‖y‖ = r := mem_sphere_zero_iff_norm.1 hy
    refine ⟨⟨Or.inl hk, ?_⟩, norm_pos_iff.1 (hy' ▸ hr0)⟩
    simp only [pieceRadius, hk, zero_div, add_zero]
    linarith [norm_add_le y (w₀.2.1 k).1, (Param.norm_node_lt hw₀ k).1]
  have hlim : ∀ᶠ a in (u : Filter α), ∀ b, ∀ z ∈ sphere (0 : ℂ) r,
      ‖Φ a (F.modelPoint (w a) (hw a) (.inr (k, b)) z) - c‖ ≤ ε := eventually_all.2 fun b => by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 ((h.tendstoUniformlyOn_modelLim
      (.inr (k, b))).2 _ (hsph b) (isCompact_sphere 0 r)) (ε / 2) (half_pos hε)] with a ha z hz
    have h1 := ha z hz
    have h2 := hball (mem_ball_zero_iff.2 (show ‖z‖ < δ by
      rwa [mem_sphere_zero_iff_norm.1 hz])) b
    rw [pieceLim_eq (hsph b hz)] at h2
    rw [dist_comm, dist_eq_norm] at h1
    linarith [norm_sub_le_norm_sub_add_norm_sub (Φ a (F.modelPoint (w a) (hw a) (.inr (k, b)) z))
      (modelLim u Φ (.inr (k, b)) z) c]
  refine ⟨r, hr0, ?_⟩
  filter_upwards [hlim, h.eventually_model] with a ha hd b z hz hzr htr
  set t := ((w a).2.1 k).2
  have hrd : ∀ b, ∀ z : ℂ, t = 0 ∨ z ≠ 0 → ‖z‖ < 1 / 2 → ‖t / z‖ < 1 / 2 →
      z ∈ modelDom (w a) (.inr (k, b) : Cut F.crit C.nodes) := by
    intro b z hz h₁ h₂
    refine ⟨hz, ?_⟩
    simp only [pieceRadius]
    linarith [norm_add_le (z + t / z) ((w a).2.1 k).1, norm_add_le z (t / z),
      (Param.norm_node_lt (hw a) k).1]
  have hdiff : ∀ z, (∀ᶠ y in 𝓝 z, y ∈ modelDom (w a) (.inr (k, b) : Cut F.crit C.nodes)) →
      DifferentiableAt ℂ (fun z => Φ a (F.modelPoint (w a) (hw a) (.inr (k, b)) z) - c) z :=
    fun z hz => (mdifferentiableAt_iff_differentiableAt.1 ((hd _ z).comp z
      (mdifferentiableAt_modelPoint hz))).sub_const c
  by_cases ht : t = 0
  · refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball 0 r)
      (f := fun z => Φ a (F.modelPoint (w a) (hw a) (.inr (k, b)) z) - c) isBounded_ball
      (DifferentiableOn.diffContOnCl fun y hy => (hdiff y ?_).differentiableWithinAt)
      (fun y hy => ha b y (frontier_ball_subset_sphere hy))
      (by rwa [closure_ball _ hr0.ne', mem_closedBall_zero_iff])
    rw [closure_ball _ hr0.ne', mem_closedBall_zero_iff] at hy
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const
      (hy.trans_lt hr2)] with v hv using hrd b v (Or.inl ht) hv (by simp [ht])
  have hz0 := hz.resolve_left ht
  -- the inner circle is the outer one of the other branch
  have hflip : ∀ y : ℂ, y ≠ 0 → ‖y‖ < 1 / 2 → ‖t / y‖ < 1 / 2 →
      F.modelPoint (w a) (hw a) (.inr (k, true)) y =
        F.modelPoint (w a) (hw a) (.inr (k, false)) (t / y) := fun y hy h₁ h₂ =>
    (modelPoint_eq (y := ⟨_, modelPoint_mem (hrd true y (Or.inr hy) h₁ h₂)⟩) rfl).trans
      (modelPoint_eq (by simp [pieceSource, modelCoord, t, ht])).symm
  have hcirc : ∀ y : ℂ, y ≠ 0 → ‖y‖ ≤ r → ‖t / y‖ ≤ r → ‖y‖ = r ∨ ‖t / y‖ = r →
      ‖Φ a (F.modelPoint (w a) (hw a) (.inr (k, b)) y) - c‖ ≤ ε := by
    rintro y hy h₁ h₂ (h₃ | h₃)
    · exact ha b y (mem_sphere_zero_iff_norm.2 h₃)
    · have hty : t / y ≠ 0 := div_ne_zero ht hy
      rcases b with _ | _
      · have h4 := hflip (t / y) hty (h₂.trans_lt hr2) (by
          rw [div_div_cancel₀ ht]
          exact h₁.trans_lt hr2)
        rw [div_div_cancel₀ ht] at h4
        rw [← h4]
        exact ha true _ (mem_sphere_zero_iff_norm.2 h₃)
      · rw [hflip y hy (h₁.trans_lt hr2) (h₂.trans_lt hr2)]
        exact ha false _ (mem_sphere_zero_iff_norm.2 h₃)
  by_cases hzU : ‖z‖ < r ∧ ‖t / z‖ < r
  swap
  · rw [not_and_or, not_lt, not_lt] at hzU
    exact hcirc z hz0 hzr htr (hzU.imp hzr.antisymm htr.antisymm)
  set U : Set ℂ := {y | ‖y‖ < r ∧ ‖t‖ < r * ‖y‖} with hU
  have hmem : ∀ y : ℂ, ‖t‖ ≤ r * ‖y‖ → y ≠ 0 ∧ ‖t / y‖ ≤ r := fun y hy => by
    have h0 : y ≠ 0 := fun h0 => by
      rw [h0, norm_zero, mul_zero] at hy
      exact ht (norm_le_zero_iff.1 hy)
    exact ⟨h0, by rwa [norm_div, div_le_iff₀ (norm_pos_iff.2 h0)]⟩
  have hUo : IsOpen U := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (continuous_const.mul continuous_norm))
  have hUc : closure U ⊆ {y | ‖y‖ ≤ r ∧ ‖t‖ ≤ r * ‖y‖} :=
    closure_minimal (fun y hy => ⟨hy.1.le, hy.2.le⟩) ((isClosed_le continuous_norm
      continuous_const).inter (isClosed_le continuous_const (continuous_const.mul continuous_norm)))
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := U)
    (f := fun z => Φ a (F.modelPoint (w a) (hw a) (.inr (k, b)) z) - c)
    (isBounded_ball.subset fun y hy => mem_ball_zero_iff.2 hy.1)
    (DifferentiableOn.diffContOnCl fun y hy => (hdiff y ?_).differentiableWithinAt)
    (fun y hy => ?_) (subset_closure ⟨hzU.1, ?_⟩)
  · obtain ⟨hy0, hyt⟩ := hmem y (hUc hy).2
    have hct : ContinuousAt (fun v : ℂ => ‖t / v‖) y := by fun_prop (disch := exact hy0)
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const
      ((hUc hy).1.trans_lt hr2), hct.eventually_lt continuousAt_const (hyt.trans_lt hr2),
      eventually_ne_nhds hy0] with v hv hv' hv0 using hrd b v (Or.inr hv0) hv hv'
  · obtain ⟨h₁, h₂⟩ := hUc hy.1
    obtain ⟨hy0, hyt⟩ := hmem y h₂
    refine hcirc y hy0 h₁ hyt (or_iff_not_imp_left.2 fun hne => ?_)
    by_contra hne'
    refine hy.2 (hUo.interior_eq.symm ▸ ⟨h₁.lt_of_ne hne, ?_⟩)
    have h3 := hyt.lt_of_ne hne'
    rwa [norm_div, div_lt_iff₀ (norm_pos_iff.2 hy0)] at h3
  · have h3 := hzU.2
    rwa [norm_div, div_lt_iff₀ (norm_pos_iff.2 hz0)] at h3

variable {hw₀ : ‖w₀‖ < 1 / 8}

/-- The values at the critical points of the models converge. -/
theorem tendsto_specialPoint_inl (h : IsHolomorphicFamily (u : Filter α) w₀ hw p p₀ Φ)
    (j : Fin F.crit) : Tendsto (fun a => Φ a (F.specialPoint (w a) (hw a) (.inl j))) (u : Filter α)
      (𝓝 (limitFun u Φ w₀ hw₀ p₀ (F.specialPoint w₀ hw₀ (.inl j)))) := by
  have hmem : (0 : ℂ) ∈ modelCore w₀ (.inl j : Cut F.crit C.nodes) :=
    pieceDom_subset_modelDom (specialValue_mem (F := F) hw₀ (.inl j)).1
  simp only [specialPoint_eq_modelPoint, pieceSource, specialValue]
  rw [h.limitFun_modelPoint hmem]
  exact h.tendsto_modelValue hmem tendsto_const_nhds

/-- The values at the critical points of a neck converge to the value at a node that is not
smoothed in the limit. -/
theorem tendsto_specialPoint_inr (h : IsHolomorphicFamily (u : Filter α) w₀ hw p p₀ Φ)
    {k : Fin C.nodes} (hk : (w₀.2.1 k).2 = 0) (b : Bool) :
    Tendsto (fun a => Φ a (F.specialPoint (w a) (hw a) (.inr (k, b)))) (u : Filter α)
      (𝓝 (limitFun u Φ w₀ hw₀ p₀ (F.specialPoint w₀ hw₀ (.inr (k, b))))) := by
  rw [h.limitFun_specialPoint hk, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, hev⟩ := h.eventually_norm_sub_le hw₀ hk (half_pos hε)
  have ht : ∀ᶠ a in (u : Filter α), ‖((w a).2.1 k).2‖ < r ^ 2 :=
    (((by fun_prop : Continuous fun v : Param F.crit C.nodes n => ‖(v.2.1 k).2‖).tendsto
      w₀).comp h.tendsto).eventually (gt_mem_nhds (by rw [hk, norm_zero]; positivity))
  filter_upwards [hev, ht] with a ha ht
  set z := F.specialValue (w a) (.inr (k, b)) with hz
  have hz2 : z ^ 2 = ((w a).2.1 k).2 := F.specialValue_inr (w a) k b
  have hzr : ‖z‖ ≤ r := by
    rw [← hz2, norm_pow] at ht
    exact (lt_of_pow_lt_pow_left₀ 2 hr.le ht).le
  have hdiv : ((w a).2.1 k).2 / z = z := by
    rcases eq_or_ne z 0 with h0 | h0
    · simp [h0]
    · rw [← hz2, sq, mul_div_assoc, div_self h0, mul_one]
  have hor : ((w a).2.1 k).2 = 0 ∨ z ≠ 0 := by
    rw [← hz2]
    exact (eq_or_ne z 0).imp (fun h0 => by rw [h0]; simp) id
  obtain ⟨b', hb'⟩ : ∃ b', pieceSource (w a) (.inr (k, b) : Cut F.crit C.nodes) = .inr (k, b') :=
    ⟨_, rfl⟩
  have hlim : pieceLim u Φ w₀ (.inr (k, b')) 0 = pieceLim u Φ w₀ (.inr (k, b)) 0 := by
    have := h.pieceLim_zero hw₀ hk
    rcases b with _ | _ <;> rcases b' with _ | _ <;> simp [this]
  rw [specialPoint_eq_modelPoint, hb', dist_eq_norm, ← hlim]
  exact (ha b' z hor hzr (by rwa [hdiv])).trans_lt (half_lt_self hε)

/-- At a neck that stays smoothed the values at the two critical points together converge. -/
theorem tendsto_sum_specialPoint_inr (h : IsHolomorphicFamily (u : Filter α) w₀ hw p p₀ Φ)
    {k : Fin C.nodes} (hk : (w₀.2.1 k).2 ≠ 0) {G : ℂ → ℂ} (hG : Continuous G) :
    Tendsto (fun a => ∑ b, G (Φ a (F.specialPoint (w a) (hw a) (.inr (k, b))))) (u : Filter α)
      (𝓝 (∑ b, G (limitFun u Φ w₀ hw₀ p₀ (F.specialPoint w₀ hw₀ (.inr (k, b)))))) := by
  have ht : Tendsto (fun a => ((w a).2.1 k).2) (u : Filter α) (𝓝 (w₀.2.1 k).2) :=
    ((by fun_prop : Continuous fun v : Param F.crit C.nodes n => (v.2.1 k).2).tendsto w₀).comp
      h.tendsto
  have hsrc : ∀ {v : Param F.crit C.nodes n} {hv : ‖v‖ < 1 / 8}, (v.2.1 k).2 ≠ 0 →
      ∀ {G' : F.Carrier v hv → ℂ}, ∑ b, G (G' (F.specialPoint v hv (.inr (k, b)))) =
        G (G' (F.modelPoint v hv (.inr (k, false)) (-halfPow (v.2.1 k).2))) +
          G (G' (F.modelPoint v hv (.inr (k, false)) (halfPow (v.2.1 k).2))) := by
    intro v hv hv0 G'
    simp [specialPoint_eq_modelPoint, pieceSource, specialValue, hv0]
  -- the square roots converge, up to the sign
  obtain ⟨s, hs⟩ : ∃ s, Tendsto (fun a => halfPow ((w a).2.1 k).2) (u : Filter α) (𝓝 s) := by
    have hbd : ∀ᶠ a in (u : Filter α),
        halfPow ((w a).2.1 k).2 ∈ closedBall (0 : ℂ) 1 := Eventually.of_forall fun a => by
      have h1 : ‖halfPow ((w a).2.1 k).2‖ ^ 2 < 1 := by
        rw [← norm_pow, halfPow_sq]
        exact (Param.norm_node_lt (hw a) k).2.trans (by norm_num)
      rw [mem_closedBall_zero_iff]
      nlinarith [norm_nonneg (halfPow ((w a).2.1 k).2)]
    obtain ⟨s, -, hs⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds
      (u.map fun a => halfPow ((w a).2.1 k).2) (le_principal_iff.2 hbd)
    exact ⟨s, hs⟩
  have hs2 : s ^ 2 = halfPow (w₀.2.1 k).2 ^ 2 := by
    rw [halfPow_sq]
    refine tendsto_nhds_unique ((hs.pow 2).congr fun a => halfPow_sq _) ht
  have hmem : ∀ z : ℂ, z ^ 2 = (w₀.2.1 k).2 →
      z ∈ modelCore w₀ (.inr (k, false) : Cut F.crit C.nodes) := by
    intro z hz
    have hz0 : z ≠ 0 := fun h0 => hk (by rw [← hz, h0]; simp)
    have h1 := (specialValue_mem (F := F) hw₀ (.inr (k, false))).1
    refine ⟨⟨Or.inr hz0, ?_⟩, hz0⟩
    have hz1 : ‖z‖ ^ 2 < 1 / 8 := by
      rw [← norm_pow, hz]
      exact (Param.norm_node_lt hw₀ k).2
    have hdiv : (w₀.2.1 k).2 / z = z := by rw [← hz, sq, mul_div_assoc, div_self hz0, mul_one]
    simp only [pieceRadius, hdiv]
    have h2 := norm_add_le (z + z) (w₀.2.1 k).1
    have h3 := norm_add_le z z
    have h4 := (Param.norm_node_lt hw₀ k).1
    nlinarith [norm_nonneg z]
  have hlim : ∀ z : α → ℂ, ∀ z₀ : ℂ, Tendsto z (u : Filter α) (𝓝 z₀) → z₀ ^ 2 = (w₀.2.1 k).2 →
      Tendsto (fun a => G (Φ a (F.modelPoint (w a) (hw a) (.inr (k, false)) (z a)))) (u : Filter α)
        (𝓝 (G (limitFun u Φ w₀ hw₀ p₀ (F.modelPoint w₀ hw₀ (.inr (k, false)) z₀)))) := by
    intro z z₀ hz hz₀
    rw [h.limitFun_modelPoint (hmem z₀ hz₀)]
    exact (hG.tendsto _).comp (h.tendsto_modelValue (hmem z₀ hz₀) hz)
  have h1 := hlim _ _ hs (by rw [hs2, halfPow_sq])
  have h2 := hlim _ _ hs.neg (by rw [neg_sq, hs2, halfPow_sq])
  rw [hsrc hk]
  refine Tendsto.congr' ((ht.eventually_ne hk).mono fun a ha => (hsrc ha).symm) ?_
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hs2 with rfl | rfl
  · exact h2.add h1
  · rw [neg_neg] at h2
    rw [add_comm]
    exact h2.add h1

/-- **The values at all special points together converge.** -/
theorem tendsto_sum_specialPoint (h : IsHolomorphicFamily (u : Filter α) w₀ hw p p₀ Φ)
    {G : ℂ → ℂ} (hG : Continuous G) :
    Tendsto (fun a => ∑ s, G (Φ a (F.specialPoint (w a) (hw a) s))) (u : Filter α)
      (𝓝 (∑ s, G (limitFun u Φ w₀ hw₀ p₀ (F.specialPoint w₀ hw₀ s)))) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine (tendsto_finsetSum _ fun j _ => (hG.tendsto _).comp (h.tendsto_specialPoint_inl j)).add
    (tendsto_finsetSum _ fun k _ => ?_)
  by_cases hk : (w₀.2.1 k).2 = 0
  · exact tendsto_finsetSum _ fun b _ => (hG.tendsto _).comp (h.tendsto_specialPoint_inr hk b)
  · exact h.tendsto_sum_specialPoint_inr hk hG

end IsHolomorphicFamily

end StableMappingClass.Moduli.CoverDiscs
