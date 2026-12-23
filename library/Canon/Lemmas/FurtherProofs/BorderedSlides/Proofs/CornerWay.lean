/-
Ways along the edges of a region off a closed set.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.FingerWay

/-!
# Ways along the edges of a region

If a closed set misses two consecutive edges of a region, then the sides of the edges before and
after them lie in one component of the complement of the curves and the set.  So a finger can be led
along the two edges without meeting the set, and the square that it cuts off stays on one side.

## Main definitions

* `FurtherProofs.BorderedSlides.SideIn`: a side of a circle lies in a component.
* `FurtherProofs.BorderedSlides.CornerIn`: the quadrant of a dart lies in a component.

## Main results

* `FurtherProofs.BorderedSlides.CornerIn.edgeStep`: an edge off the set keeps the component.
* `FurtherProofs.BorderedSlides.CornerIn.sideIn`: its side lies in the component.
* `FurtherProofs.BorderedSlides.mem_of_onEdge_edgeStep`: the second alpha edge of a square.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem Canon.Floer.Heegaard.Nice
open Canon.Floer.Heegaard.CurveSystem.CurveFrame

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Canon.ManifoldOrientation (𝓡 2) S} {m k : ℕ}
  {H : CurveSystem S m k} (F : H.CurveFrame o) (Z : Set S) (z₀ : S)

/-- Near a time, a side of a circle lies in the component of a point off a set. -/
def SideIn (a : Bool) (i : Fin m) (u : ℝ) (v : Bool) : Prop :=
  ∀ᶠ s in 𝓝[>] 0, F.band a i (u, sgn v * s) ∈ connectedComponentIn (H.complement \ Z) z₀

/-- Near its crossing, the quadrant of a dart lies in the component of a point off a set. -/
def CornerIn (d : H.Dart) : Prop :=
  ∀ a i t σ v, F.DartAt a i t σ v d →
    ∀ᶠ u in 𝓝[≠] 0, 0 < sgn σ * u → SideIn F Z z₀ a i (t + u) v

variable {F Z z₀} {z₁ : S}

/-- Two components with a common side are equal. -/
theorem SideIn.component_eq {a : Bool} {i : Fin m} {u : ℝ} {v : Bool}
    (h : SideIn F Z z₀ a i u v) (h' : SideIn F Z z₁ a i u v) :
    connectedComponentIn (H.complement \ Z) z₀ = connectedComponentIn (H.complement \ Z) z₁ := by
  obtain ⟨s, hs, hs'⟩ := (h.and h').exists
  exact (connectedComponentIn_eq hs).trans (connectedComponentIn_eq hs').symm

/-- There are times near the crossing with a side in the component of a corner. -/
theorem CornerIn.exists_sideIn {a : Bool} {i : Fin m} {t : ℝ} {σ v : Bool} {d : H.Dart}
    (h : CornerIn F Z z₀ d) (hd : F.DartAt a i t σ v d) {p : ℝ → Prop} (hp : ∀ᶠ u in 𝓝 0, p u) :
    ∃ u, 0 < sgn σ * u ∧ p u ∧ SideIn F Z z₀ a i (t + u) v := by
  obtain ⟨w, ⟨⟨hw, hpos⟩, hpw⟩⟩ := ((((tendsto_sgn_mul σ).eventually (h a i t σ v hd)).and
    (eventually_sgn_mul_pos σ)).and ((tendsto_sgn_mul σ).eventually
      (hp.filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨_, hpos, hpw, hw hpos⟩

variable [T2Space S]

/-- Along a piece of a circle off the crossings and the set a side stays in one component. -/
theorem SideIn.congr (hZ : IsClosed Z) {a : Bool} {i : Fin m} {u u' : ℝ} {v : Bool}
    (h : ∀ x ∈ uIcc u u', x ∉ F.times a i ∧ F.core a i x ∉ Z) (hu : SideIn F Z z₀ a i u v) :
    SideIn F Z z₀ a i u' v := by
  refine isPreconnected_uIcc.induction₂' (fun x y => SideIn F Z z₀ a i x v → SideIn F Z z₀ a i y v)
    (fun x hx => ?_) (fun x y z _ _ _ h₁ h₂ => h₂ ∘ h₁) left_mem_uIcc right_mem_uIcc hu
  obtain ⟨ε, hε, hbox⟩ := F.exists_box (h x hx).1 hZ.isOpen_compl (h x hx).2
  have hT : IsPreconnected ((fun q : ℝ × ℝ => F.band a i (q.1, sgn v * q.2)) ''
      (Ioo (x - ε) (x + ε) ×ˢ Ioo 0 ε)) :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ ((F.continuous_band a i).comp
      (continuous_fst.prodMk (continuous_const.mul continuous_snd))).continuousOn
  have hsub : (fun q : ℝ × ℝ => F.band a i (q.1, sgn v * q.2)) ''
      (Ioo (x - ε) (x + ε) ×ˢ Ioo 0 ε) ⊆ H.complement \ Z := by
    rintro _ ⟨⟨y, w⟩, ⟨⟨h1, h2⟩, hw, hwε⟩, rfl⟩
    have hb := hbox y (sgn v * w) (abs_lt.2 ⟨by linarith, by linarith⟩) (by
      rw [abs_mul, show |sgn v| = 1 by cases v <;> simp, one_mul, abs_of_pos hw]
      exact hwε)
    exact ⟨F.band_mem_complement (mul_ne_zero (by cases v <;> simp) hw.ne') hb.2, hb.1⟩
  have key : ∀ y ∈ Ioo (x - ε) (x + ε), ∀ y' ∈ Ioo (x - ε) (x + ε),
      SideIn F Z z₀ a i y v → SideIn F Z z₀ a i y' v := fun y hy y' hy' hyc => by
    obtain ⟨s, hs, hsε⟩ := (hyc.and (Ioo_mem_nhdsGT hε)).exists
    filter_upwards [Ioo_mem_nhdsGT hε] with w hw
    rw [connectedComponentIn_eq hs]
    exact hT.subset_connectedComponentIn ⟨(y, s), ⟨hy, hsε⟩, rfl⟩ hsub ⟨(y', w), ⟨hy', hw⟩, rfl⟩
  have hx' : x ∈ Ioo (x - ε) (x + ε) := ⟨by linarith, by linarith⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hx'.1 hx'.2)] with y hy
  exact ⟨key x hx' y hy, key y hy x hx'⟩

omit [T2Space S] in
/-- Every corner off a closed set lies in a component. -/
theorem exists_cornerIn (F : H.CurveFrame o) (hZ : IsClosed Z) {d : H.Dart} (hd : (d.1 : S) ∉ Z) :
    ∃ z₁, CornerIn F Z z₁ d := by
  set c := dartChart F.isTransverse d.1
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ball (c.chart d.1) r ⊆ c.chart.symm ⁻¹' Zᶜ :=
    Metric.isOpen_iff.1 (hZ.isOpen_compl.preimage c.continuous_symm) _ (by
      show c.chart.symm (c.chart d.1) ∉ Z
      rwa [c.chart.left_inv c.mem_source])
  have hQ : Convex ℝ (openQuadrant d.2 ∩ ball (c.chart d.1) r) :=
    (convex_openQuadrant d.2).inter (convex_ball _ _)
  have hsub : c.chart.symm '' (openQuadrant d.2 ∩ ball (c.chart d.1) r) ⊆ H.complement \ Z := by
    rintro _ ⟨v, ⟨hv, hvr⟩, rfl⟩
    exact ⟨c.symm_mem_complement (fun h => by simp [openQuadrant, h] at hv)
      (fun h => by simp [openQuadrant, h] at hv), hball hvr⟩
  have hnear : ∀ {a i t σ v}, F.DartAt a i t σ v d → ∀ᶠ u in 𝓝[≠] (0 : ℝ), ∀ᶠ w in 𝓝[≠] (0 : ℝ),
      0 < sgn σ * u → 0 < sgn v * w →
        F.band a i (t + u, w) ∈ c.chart.symm '' (openQuadrant d.2 ∩ ball (c.chart d.1) r) := by
    intro a i t σ v h
    have hc : Continuous fun q : ℝ × ℝ => F.band a i (t + q.1, q.2) := (F.continuous_band a i).comp
      ((continuous_const.add continuous_fst).prodMk continuous_snd)
    have h0 : F.band a i (t + 0, 0) = d.1 := by
      rw [add_zero]
      exact h.1.symm
    have hW : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), F.band a i (t + q.1, q.2) ∈
        c.chart.source ∩ c.chart ⁻¹' ball (c.chart d.1) r := by
      refine hc.continuousAt.preimage_mem_nhds ((c.chart.isOpen_inter_preimage isOpen_ball).mem_nhds
        ?_)
      show F.band a i (t + 0, 0) ∈ _
      rw [h0]
      exact ⟨c.mem_source, mem_ball_self hr⟩
    filter_upwards [h.2, hW.curry_nhds.filter_mono nhdsWithin_le_nhds] with u hu hu'
    filter_upwards [hu, hu'.filter_mono nhdsWithin_le_nhds] with w hw hw' hσ hv
    exact ⟨_, ⟨(hw hσ hv).2, hw'.2⟩, c.chart.left_inv hw'.1⟩
  obtain ⟨i, t, σ, v, h⟩ := F.exists_dartAt true d
  obtain ⟨u, hu, hpos⟩ := (((tendsto_sgn_mul σ).eventually (hnear h)).and
    (eventually_sgn_mul_pos σ)).exists
  obtain ⟨w, hw, hwpos⟩ := (((tendsto_sgn_mul v).eventually hu).and
    (eventually_sgn_mul_pos v)).exists
  refine ⟨F.band true i (t + sgn σ * u, sgn v * w), fun a i t σ v h' => ?_⟩
  filter_upwards [hnear h'] with u' hu' hσ
  filter_upwards [(tendsto_sgn_mul v).eventually hu', eventually_sgn_mul_pos v] with w' hw' hv'
  exact (hQ.isPreconnected.image _ c.continuous_symm.continuousOn).subset_connectedComponentIn
    (hw hpos hwpos) hsub (hw' hσ hv')

/-- A corner with a side in a component lies in it. -/
theorem cornerIn_of_sideIn (F : H.CurveFrame o) (hZ : IsClosed Z) {d : H.Dart}
    (hd : (d.1 : S) ∉ Z) {a : Bool} {i : Fin m} {t : ℝ} {σ v : Bool} (h : F.DartAt a i t σ v d)
    {u : ℝ} (hu : 0 < sgn σ * u) (hfree : ∀ x, 0 < sgn σ * x → sgn σ * x ≤ sgn σ * u →
      t + x ∉ F.times a i ∧ F.core a i (t + x) ∉ Z)
    (hs : SideIn F Z z₀ a i (t + u) v) : CornerIn F Z z₀ d := by
  obtain ⟨z₁, h₁⟩ := exists_cornerIn F hZ hd
  obtain ⟨u₁, hpos, hlt, hu₁⟩ := h₁.exists_sideIn h
    (p := fun x => sgn σ * x < sgn σ * u) ((continuous_const.mul continuous_id).continuousAt
      |>.eventually_lt continuousAt_const (by simpa using hu))
  have := hs.congr hZ (u' := t + u₁) fun x hx => by
    have h0 := hfree (x - t)
    rw [add_sub_cancel] at h0
    rcases mem_uIcc.1 hx with hx | hx <;> cases σ <;> simp at hpos hlt hu h0 ⊢ <;>
      exact h0 (by linarith) (by linarith)
  intro a' i' t' σ' v' h'
  filter_upwards [h₁ a' i' t' σ' v' h'] with x hx hσ
  unfold SideIn
  rw [this.component_eq hu₁]
  exact hx hσ

/-- **An edge off the set keeps the component** of its corners. -/
theorem CornerIn.edgeStep (hZ : IsClosed Z) {a : Bool} {d : H.Dart} (h : CornerIn F Z z₀ d)
    (hd : ((F.edgeStep a d).1 : S) ∉ Z)
    (hfree : ∀ i u v, F.OnEdge a i u v d → F.core a i u ∉ Z) :
    CornerIn F Z z₀ (F.edgeStep a d) := by
  obtain ⟨i, t, t', σ, v, hlt, hf, hd₁, hd₂⟩ := joined_edgeStep (F := F) a d
  obtain ⟨u, hpos, hu, hs⟩ := h.exists_sideIn hd₁
    (p := fun x => sgn σ * x < sgn σ * (t' - t)) ((continuous_const.mul continuous_id).continuousAt
      |>.eventually_lt continuousAt_const (by simpa using hlt))
  have key : ∀ x, 0 < sgn σ * (x - t) → 0 < sgn σ * (t' - x) →
      x ∉ F.times a i ∧ F.core a i x ∉ Z := fun x h1 h2 => by
    refine ⟨hf x h1 h2, hfree i x v ⟨hf x h1 h2, t, σ, h1, fun y h3 h4 => hf y h3 ?_, hd₁⟩⟩
    linarith
  refine cornerIn_of_sideIn F hZ hd hd₂ (u := t + u - t') ?_ (fun x h1 h2 => ?_) ?_
  · rw [sgn_not]
    linarith
  · rw [sgn_not] at h1 h2
    exact key _ (by linarith) (by linarith)
  · rwa [add_sub_cancel]

/-- An edge off the set has its side in the component of its corner. -/
theorem CornerIn.sideIn (hZ : IsClosed Z) {a : Bool} {d : H.Dart} (h : CornerIn F Z z₀ d)
    (hfree : ∀ i u v, F.OnEdge a i u v d → F.core a i u ∉ Z) {i : Fin m} {u : ℝ} {v : Bool}
    (hu : F.OnEdge a i u v d) : SideIn F Z z₀ a i u v := by
  obtain ⟨hn, t, σ, hlt, hft, hd⟩ := hu
  obtain ⟨u₁, hpos, hu₁, hs⟩ := h.exists_sideIn hd
    (p := fun x => sgn σ * x < sgn σ * (u - t)) ((continuous_const.mul continuous_id).continuousAt
      |>.eventually_lt continuousAt_const (by simpa using hlt))
  refine hs.congr hZ fun x hx => ?_
  have hx' : 0 < sgn σ * (x - t) ∧ sgn σ * x ≤ sgn σ * u := by
    rcases mem_uIcc.1 hx with hx | hx <;> cases σ <;> simp at hpos hu₁ hlt ⊢ <;>
      constructor <;> linarith
  have key : ∀ y, 0 < sgn σ * (y - t) → sgn σ * y ≤ sgn σ * u → y ∉ F.times a i := fun y h1 h2 => by
    rcases h2.lt_or_eq with h2 | h2
    · exact hft y h1 (by linarith)
    · rwa [mul_left_cancel₀ (by cases σ <;> simp) h2]
  exact ⟨key x hx'.1 hx'.2, hfree i x v ⟨key x hx'.1 hx'.2, t, σ, hx'.1,
    fun y h1 h2 => key y h1 (by linarith), hd⟩⟩

/-- **The other end of an edge.** -/
theorem onEdge_edgeStep {a : Bool} {i : Fin m} {u : ℝ} {v : Bool} {d : H.Dart}
    (h : F.OnEdge a i u v d) : F.OnEdge a i u v (F.edgeStep a d) := by
  obtain ⟨hu, t, σ, hlt, hfree, hd⟩ := h
  obtain ⟨i', t₁, t₂, σ', v', hlt', hfree', hd₁, hd₂⟩ := joined_edgeStep (F := F) a d
  obtain ⟨rfl, rfl, rfl, n, rfl⟩ := hd₁.rep_eq hd
  have hd₂' := hd₂.add_int n
  have hpos : 0 < sgn σ * (t₂ + n - u) := by
    by_contra! hle
    rcases hle.lt_or_eq with hle | hle
    · exact hfree _ (by linarith) (by linarith) hd₂'.mem_times
    · rcases mul_eq_zero.1 hle with h0 | h0
      · cases σ <;> simp at h0
      · exact hu (sub_eq_zero.1 h0 ▸ hd₂'.mem_times)
  refine ⟨hu, t₂ + n, !σ, by rw [sgn_not]; linarith, fun x h1 h2 hx => ?_, hd₂'⟩
  rw [sgn_not] at h1 h2
  refine hfree' (x - n) (by linarith) (by linarith) ?_
  rwa [← F.times_add_int n, sub_add_cancel]

/-- **The second alpha edge of a square in a set.**  Let a closed set `K` end at the beta circles
and at the closed set `Z`.  If `K` holds the alpha edge of `y`, and `Z` misses this edge and the
next two edges of the face, then `K` holds the second of them. -/
theorem mem_of_onEdge_edgeStep (F : H.CurveFrame o) (hZ : IsClosed Z) {K : Set S} (hK : IsClosed K)
    (hfr : frontier K ⊆ H.betaUnion ∪ Z) {y : H.Dart} (hy : (y.1 : S) ∉ Z)
    (hB : ((F.edgeStep false y).1 : S) ∉ Z)
    (hA : ∀ i u v, F.OnEdge true i u v y → F.core true i u ∈ K \ Z)
    (hb : ∀ i u v, F.OnEdge false i u v y → F.core false i u ∉ Z)
    (hω : ∀ i u v, F.OnEdge true i u v (F.edgeStep false y) → F.core true i u ∉ Z) {i : Fin m}
    {u : ℝ} {v : Bool} (h : F.OnEdge true i u v (F.edgeStep false y)) : F.core true i u ∈ K := by
  have hlim : ∀ i u v, Tendsto (fun s => F.band true i (u, sgn v * s)) (𝓝[>] 0)
      (𝓝 (F.core true i u)) := fun i u v => by
    refine (((F.continuous_band true i).comp (continuous_const.prodMk (continuous_const.mul
      continuous_id))).tendsto' 0 _ ?_).mono_left nhdsWithin_le_nhds
    simp [CurveFrame.core]
  obtain ⟨z₀, h₀⟩ := exists_cornerIn F hZ hy
  obtain ⟨i₁, t₁, σ₁, v₁, hd⟩ := F.exists_dartAt true y
  obtain ⟨u₁, hu₁, hpos⟩ := (((tendsto_sgn_mul σ₁).eventually hd.eventually_onEdge).and
    (eventually_sgn_mul_pos σ₁)).exists
  have h₁ := hu₁ hpos
  -- a point of the closed set off the curves and `Z` is inside it
  have hint : ∀ z ∈ K, z ∉ H.betaUnion → z ∉ Z → z ∈ interior K := fun z hz hzb hzZ => by
    by_contra hi
    exact (hfr ((hK.frontier_eq).symm.subset ⟨hz, hi⟩)).elim hzb hzZ
  obtain ⟨s, hs, hsK⟩ := ((h₀.sideIn hZ (fun i u v h => (hA i u v h).2) h₁).and
    ((hlim _ _ _).eventually (isOpen_interior.mem_nhds (hint _ (hA _ _ _ h₁).1 (fun hf => h₁.1
      ⟨F.core_mem_circleUnion true _ _, hf⟩) (hA _ _ _ h₁).2)))).exists
  have hsub : connectedComponentIn (H.complement \ Z) z₀ ⊆ interior K :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_interior
      hK.isOpen_compl (disjoint_compl_right.mono_left interior_subset) (fun z hz => by
        have hzc := connectedComponentIn_subset _ _ hz
        exact or_iff_not_imp_right.2 fun hzK =>
          hint z (not_not.1 hzK) (fun hb => hzc.1 (.inr hb)) hzc.2) ⟨_, hs, hsK⟩
  exact hK.mem_of_tendsto (hlim i u v) (((h₀.edgeStep hZ hB hb).sideIn hZ hω h).mono fun _ hs =>
    interior_subset (hsub hs))

end FurtherProofs.BorderedSlides

end
