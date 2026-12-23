/-
A bigon on a lower circle next to a room.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSites.Approach
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSites.CornerRooms

/-!
# A bigon on a lower circle

A free circle can be made to cross a given lower circle near a given point.  At a crossing that a
room reaches, a small finger across the lower circle makes a bigon in the room, and the rest of the
room still reaches the other lower circles that it reached.

## Main results

* `FurtherProofs.BorderedSlides.IsFull.exists_crossing`: a crossing near a point.
* `FurtherProofs.BorderedSlides.IsFull.exists_bigon`: a bigon at a crossing.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Topology HeegaardFloer Manifold3
open BorderedFloer BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem
open Canon.Floer.Heegaard.Examples (E2)
open FurtherProofs.BorderedNice

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {γ : Fin C.genus → Circle → Capped C H} {n : ℕ}
  {w : Fin n → Capped C H} {b₀ b : Fin H.genus → Circle → Capped C H}

/-- **A free circle can be brought to a lower circle** near a given point. -/
theorem IsFull.exists_crossing (h : IsFull γ w b₀ b) {i : Fin (curveCount C H)} {p : Capped C H}
    (hp : p ∈ (stageSystem γ b w).alpha i) (hpo : p ∈ outer C H) {B : Set (Capped C H)}
    (hB : IsOpen B) (hpB : p ∈ B) :
    ∃ b', IsFull γ w b₀ b' ∧ ∃ x ∈ B, x ∈ outer C H ∧ x ∈ (stageSystem γ b' w).alpha i ∧
      x ∈ (stageSystem γ b' w).crossings := by
  by_cases hpc : p ∈ (stageSystem γ b w).crossings
  · exact ⟨b, h, p, hpB, hpo, hp, hpc⟩
  obtain ⟨G⟩ := h.isFreeSystem.exists_frame w
  have hr : (range fun t => G.band true i (t, 0)) = (stageSystem γ b w).alpha i :=
    G.range_core true i
  obtain ⟨u, rfl⟩ := hr.symm ▸ hp
  obtain ⟨R, hR⟩ := G.exists_sideMem (a := true) (i := i) (u := u) hpc true
  have ht : Tendsto (fun s : ℝ => G.band true i (u, sgn true * s)) (𝓝[>] 0)
      (𝓝 (G.band true i (u, 0))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (((G.continuous_band true i).comp
      (continuous_const.prodMk (continuous_const.mul continuous_id))).tendsto' 0 _ (by simp))
  obtain ⟨s, hsR, hso⟩ := (hR.and (ht.eventually ((isOpen_outer C H).eventually_mem hpo))).exists
  have hRo := regionSet_subset_outer h.isFreeSystem.isCapSystem hsR hso
  obtain ⟨i₁, j₀, u₁, v₁, hi₁, hu₁, hv₁⟩ := h.isFreeSystem.exists_free_side G hRo
  set E : Set (Capped C H) := (outer C H)ᶜ ∪ (stageSystem γ b w).alpha i \ B
  have hE : IsClosed E := (isOpen_outer C H).isClosed_compl.union
    ((G.isCompact_circle true i).isClosed.sdiff hB)
  have hRE : (stageSystem γ b w).regionSet R ⊆
      room (stageSystem γ b w) E (G.band true i (u, sgn true * s)) := by
    have hpre : IsPreconnected ((stageSystem γ b w).regionSet R) := by
      rw [regionSet_eq_connectedComponentIn hsR]
      exact isPreconnected_connectedComponentIn
    refine hpre.subset_connectedComponentIn hsR fun q hq => ⟨regionSet_subset_complement R hq, ?_⟩
    rintro (ho | ha)
    · exact ho (hRo hq)
    · exact ((mem_complement_iff true).1 (regionSet_subset_complement R hq)).1
        (mem_iUnion.2 ⟨i, ha.1⟩)
  have hfoot : G.core false i₁ u₁ ∉ E := by
    rintro (ho | ha)
    · have hmem : G.core false i₁ u₁ ∈ range (upperFamily γ b i₁) := G.core_mem_circle false i₁ u₁
      rw [upperFamily, hi₁] at hmem
      obtain ⟨t, ht⟩ := hmem
      exact ho (ht ▸ h.isFreeSystem.mem_outer j₀ t)
    · exact hu₁ ⟨mem_iUnion.2 ⟨i, ha.1⟩, G.core_mem_circleUnion false i₁ u₁⟩
  obtain ⟨b', c, u₁', u₂, hb', hf, -, -, hcE, -, -, -, -, h1, -⟩ :=
    h.exists_finger G hE (compl_subset_comm.1 subset_union_left) hu₁
      (show u ∉ G.times true i from hpc) hfoot (by rintro (ho | ha); exacts [ho hpo, ha.2 hpB])
      (hv₁.mono fun s hs => hRE hs) (hR.mono fun s hs => hRE hs) one_pos
  obtain ⟨σ, T, hT, -⟩ := G.exists_graphTime (a := true) (i := i) c.target_eq
    (continuous_const (y := (1 : ℝ))) c.alpha_iff (h1 ▸ c.symm_mem_source _)
  have hx := hT.core_eq 1
  have hxE : c.chart.symm !₂[1, 1] ∉ E := Set.disjoint_left.1 hcE (c.symm_mem_source _)
  have hxi : c.chart.symm !₂[1, 1] ∈ (stageSystem γ b w).alpha i :=
    hx ▸ G.core_mem_circle true i (T 1)
  exact ⟨b', hb', _, by_contra fun hn => hxE (.inr ⟨hxi, hn⟩), by_contra fun hn => hxE (.inl hn),
    hxi, hf.crossings_eq ▸ .inr (.inl rfl)⟩

/-- **A bigon at a crossing** in a room that reaches it: the free circle on its boundary borders, on
the other side, on a room that reaches the same other lower circle. -/
theorem IsFull.exists_bigon (h : IsFull γ w b₀ b) {E : Set (Capped C H)} (hE : IsClosed E)
    (hEo : Eᶜ ⊆ outer C H) {i j : Fin (curveCount C H)} (hij : i ≠ j) {x z : Capped C H}
    (hx : x ∈ (stageSystem γ b w).crossings) (hxi : x ∈ (stageSystem γ b w).alpha i) (hxE : x ∉ E)
    (hxz : x ∈ closure (room (stageSystem γ b w) E z))
    (hz : Reaches (stageSystem γ b w) E j 0 z) :
    ∃ b', IsFull γ w b₀ b' ∧
      ∃ (G : (stageSystem γ b' w).CurveFrame (cappedFrame C H).orientation)
        (τ : (stageSystem γ b' w).Dart) (l : Fin (curveCount C H)) (u : ℝ) (v : Bool)
        (y : Capped C H), G.edgeStep true τ = G.edgeStep false τ ∧
        (τ.1 : Capped C H) ∈ (stageSystem γ b' w).alpha i ∧
        (stageSystem γ b' w).regionSet (dartRegion G.isTransverse τ) ⊆
          room (stageSystem γ b w) E z ∧
        G.OnEdge false l u (!v) τ ∧ G.core false l u ∉ E ∧
        (∀ᶠ s in 𝓝[>] 0, G.band false l (u, sgn v * s) ∈ room (stageSystem γ b' w) E y) ∧
        Reaches (stageSystem γ b' w) E j 0 y := by
  obtain ⟨G⟩ := h.isFreeSystem.exists_frame w
  -- a small chart at the crossing
  set V₀ : Set (Capped C H) := Eᶜ ∩ (⋃ l : {l // l ≠ i}, (stageSystem γ b w).alpha l)ᶜ
  have hV₀ : IsOpen V₀ := hE.isOpen_compl.inter (isClosed_iUnion_of_finite fun l : {l // l ≠ i} =>
    (G.isCompact_circle true l).isClosed).isOpen_compl
  have hxV₀ : x ∈ V₀ := ⟨hxE, fun hx' => by
    obtain ⟨⟨l, hl⟩, hxl⟩ := mem_iUnion.1 hx'
    exact Set.disjoint_left.1 (G.disjoint true hl) hxl hxi⟩
  obtain ⟨c₀, hc₀⟩ := exists_crossingChart_subset G.isTransverse hx hV₀ hxV₀
  have hc₀E : Disjoint c₀.chart.source E := Set.disjoint_left.2 fun p hp => (hc₀ hp).1
  have hinj : ∀ v : E2, c₀.chart (c₀.chart.symm v) = v := fun v =>
    c₀.chart.right_inv (c₀.mem_target v)
  obtain ⟨y, hy, hyz⟩ := mem_closure_iff.1 hxz _ c₀.chart.open_source c₀.mem_source
  have hyc := (room_subset hyz).1
  obtain ⟨q, hq⟩ := exists_mem_openQuadrant (v := c₀.chart y)
    (fun h0 => hyc (.inr ((c₀.beta_iff y hy).2 h0)))
    (fun h1 => hyc (.inl ((c₀.alpha_iff y hy).2 h1)))
  have hqz : ∀ v ∈ openQuadrant q, c₀.chart.symm v ∈ room (stageSystem γ b w) E z := by
    refine fun v hv => subset_room ((convex_openQuadrant q).isPreconnected.image _
      c₀.continuous_symm.continuousOn) ?_ ⟨_, hq, c₀.chart.left_inv hy⟩ hyz ⟨v, hv, rfl⟩
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨c₀.symm_mem_complement (fun h => by simp [openQuadrant, h] at hv)
      (fun h => by simp [openQuadrant, h] at hv), Set.disjoint_left.1 hc₀E (c₀.symm_mem_source v)⟩
  set q' := flipSide true q
  have hq0 : quadrant q' 0 = quadrant q 0 := by fin_cases q <;> simp [q', flipSide, quadrant]
  have hq1 : quadrant q' 1 = -quadrant q 1 := by fin_cases q <;> simp [q', flipSide, quadrant]
  have hqq : ∀ (q : Fin 4) (i : Fin 2), quadrant q i * quadrant q i = 1 := fun q i => by
    fin_cases q <;> fin_cases i <;> simp [quadrant]
  have habs : ∀ (q : Fin 4) (i : Fin 2), |quadrant q i / 2| < 1 := fun q i => by
    fin_cases q <;> fin_cases i <;> norm_num [quadrant, abs_lt]
  have hne : ∀ (q : Fin 4) (i : Fin 2), quadrant q i / 2 ≠ 0 := fun q i => by
    fin_cases q <;> fin_cases i <;> simp [quadrant]
  -- the feet of the finger
  set E' : Set (Capped C H) := (cornerBox c₀)ᶜ
  have hE' : IsClosed E' := (isOpen_cornerBox c₀).isClosed_compl
  have hbox : cornerBox c₀ ⊆ c₀.chart.source := by
    rintro _ ⟨v, -, rfl⟩
    exact c₀.symm_mem_source v
  have hEo' : E'ᶜ ⊆ outer C H := fun p hp => hEo (hc₀ (hbox (not_not.1 hp))).1
  set vα : E2 := !₂[quadrant q 0 / 2, 0]
  set vβ : E2 := !₂[0, quadrant q' 1 / 2]
  have hαq : c₀.chart.symm vα ∈ closure (room (stageSystem γ b w) E'
      (c₀.chart.symm ((1 / 2 : ℝ) • quadrant q))) := mem_closure_room_cornerBox c₀
    (Fin.forall_fin_two.2 ⟨by simp [vα, div_mul_eq_mul_div, hqq], by simp [vα]⟩)
    ⟨by simpa [vα] using habs q 0, by simp [vα]⟩
  have hαq' : c₀.chart.symm vα ∈ closure (room (stageSystem γ b w) E'
      (c₀.chart.symm ((1 / 2 : ℝ) • quadrant q'))) := mem_closure_room_cornerBox c₀
    (Fin.forall_fin_two.2 ⟨by simp [vα, div_mul_eq_mul_div, hqq, hq0], by simp [vα]⟩)
    ⟨by simpa [vα] using habs q 0, by simp [vα]⟩
  have hβq' : c₀.chart.symm vβ ∈ closure (room (stageSystem γ b w) E'
      (c₀.chart.symm ((1 / 2 : ℝ) • quadrant q'))) := mem_closure_room_cornerBox c₀
    (Fin.forall_fin_two.2 ⟨by simp [vβ], by simp [vβ, div_mul_eq_mul_div, hqq]⟩)
    ⟨by simp [vβ], by simpa [vβ] using habs q' 1⟩
  have hαE : c₀.chart.symm vα ∉ E' :=
    not_not.2 ⟨vα, ⟨by simpa [vα] using habs q 0, by simp [vα]⟩, rfl⟩
  have hβE : c₀.chart.symm vβ ∉ E' :=
    not_not.2 ⟨vβ, ⟨by simp [vβ], by simpa [vβ] using habs q' 1⟩, rfl⟩
  obtain ⟨i', u', hu'⟩ := G.exists_core_eq (a := true) (x := c₀.chart.symm vα)
    ((c₀.alpha_iff _ (c₀.symm_mem_source _)).2 (by rw [hinj]; simp [vα]))
  obtain rfl : i' = i := by
    by_contra hi
    exact (hc₀ (c₀.symm_mem_source vα)).2
      (mem_iUnion.2 ⟨⟨i', hi⟩, hu' ▸ G.core_mem_circle true i' u'⟩)
  obtain ⟨l, u, hu⟩ := G.exists_core_eq (a := false) (x := c₀.chart.symm vβ)
    ((c₀.beta_iff _ (c₀.symm_mem_source _)).2 (by rw [hinj]; simp [vβ]))
  have hut' : u' ∉ G.times true i' := fun hc => by
    have h0 := (c₀.beta_iff _ (c₀.symm_mem_source vα)).1 (hu' ▸ hc.2)
    rw [hinj] at h0
    exact hne q 0 (by simpa [vα] using h0)
  have hut : u ∉ G.times false l := fun hc => by
    have h0 := (c₀.alpha_iff _ (c₀.symm_mem_source vβ)).1 (hu ▸ hc.1)
    rw [hinj] at h0
    exact hne q' 1 (by simpa [vβ] using h0)
  have hdis : ∀ p, p ∈ room (stageSystem γ b w) E' (c₀.chart.symm ((1 / 2 : ℝ) • quadrant q)) →
      p ∉ room (stageSystem γ b w) E' (c₀.chart.symm ((1 / 2 : ℝ) • quadrant q')) := by
    intro p hp hp'
    obtain ⟨v₁, hv₁, -, rfl⟩ := (mem_room_cornerBox c₀).1 hp
    obtain ⟨v₂, hv₂, -, he⟩ := (mem_room_cornerBox c₀).1 hp'
    obtain rfl : v₂ = v₁ := by rw [← hinj v₂, he, hinj]
    exact flipSide_ne true q (eq_of_mem_openQuadrant hv₂ hv₁)
  rw [← hu'] at hαE hαq hαq'
  rw [← hu] at hβE hβq'
  obtain ⟨v', hv'⟩ := exists_side_room G hE' hut' hαE hαq'
  obtain ⟨v₁, hv₁⟩ := exists_side_room G hE' hut' hαE hαq
  obtain rfl : v₁ = !v' := by
    by_contra hvv
    obtain rfl : v₁ = v' := by cases v' <;> cases v₁ <;> simp_all
    obtain ⟨s, hs, hs'⟩ := (hv₁.and hv').exists
    exact hdis _ hs hs'
  obtain ⟨v, hv⟩ := exists_side_room G hE' hut hβE hβq'
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.eventually_nhds_iff_ball.1 (eventually_side_room G hE' hut' hαE hv₁)
  obtain ⟨b', c, u₁, u₂, hb', hf, -, hu₂, hcE', hstrip, -, -, h0, h1, ⟨FF⟩⟩ :=
    h.exists_finger G hE' hEo' hut hut' hβE hαE hv hv' hδ
  have hcbox : c.chart.source ⊆ cornerBox c₀ := fun p hp =>
    not_not.1 (Set.disjoint_left.1 hcE' hp)
  -- beyond the alpha line there is the room
  have hup' : ∀ x : E2, 1 < x 1 → c.chart.symm x ∈
      room (stageSystem γ b w) E' (c₀.chart.symm ((1 / 2 : ℝ) • quadrant q)) := by
    have ht : Tendsto (fun s : ℝ => G.band true i' (u₂, sgn (!v') * s)) (𝓝[>] 0)
        (𝓝 (c.chart.symm !₂[0, 1])) :=
      h1 ▸ tendsto_nhdsWithin_of_tendsto_nhds (((G.continuous_band true i').comp
        (continuous_const.prodMk (continuous_const.mul continuous_id))).tendsto' 0 _ (by simp))
    have hlt : ∀ᶠ p in 𝓝 (c.chart.symm !₂[0, 1]), p ∈ c.chart.source ∧ 0 < c.chart p 1 := by
      have hc := ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).continuousAt.comp
        (c.chart.continuousAt (c.symm_mem_source !₂[0, 1])))
      refine (c.chart.open_source.eventually_mem (c.symm_mem_source _)).and
        (continuousAt_const.eventually_lt hc ?_)
      simp [c.apply_symm]
    obtain ⟨s, hs, hs', hs1⟩ := ((hball u₂ (by simpa [Real.dist_eq] using hu₂)).and
      (ht.eventually hlt)).exists
    obtain ⟨-, hn1⟩ := (c.mem_complement_iff' hs').1 (room_subset hs).1
    rcases lt_or_gt_of_ne hn1 with hlt | hgt
    · exact absurd (by simpa [c.chart.left_inv hs'] using hstrip (c.chart _) ⟨hs1, hlt⟩) (hdis _ hs)
    · exact fun x hx => symm_mem_room hcE' (convex_Ioi (1 : ℝ)) (by simp) (by simp) hgt hx
        (by rwa [c.chart.left_inv hs'])
  have hup : ∀ x : E2, 1 < x 1 → c.chart.symm x ∈
      room (stageSystem γ b w) E z \ c₀.chart.symm '' cornerSquare q' := by
    intro x hx
    obtain ⟨v₁, hv₁, -, he⟩ := (mem_room_cornerBox c₀).1 (hup' x hx)
    refine ⟨he ▸ hqz v₁ hv₁, fun ⟨v₂, hv₂, he'⟩ => ?_⟩
    obtain rfl : v₂ = v₁ := by rw [← hinj v₂, he', ← he, hinj]
    have h1 := (hv₂ 1).1
    rw [hq1, mul_neg] at h1
    linarith [hv₁.2]
  have hstrip' : ∀ x : E2, x 1 ∈ Ioo 0 1 → c.chart.symm x ∈ room (stageSystem γ b w) E z →
      c.chart.symm x ∈ c₀.chart.symm '' cornerSquare q' := by
    intro x hx _
    obtain ⟨v₁, hv₁, hv₁', he⟩ := (mem_room_cornerBox c₀).1 (hstrip x hx)
    refine ⟨v₁, fun i => ?_, he⟩
    have h2 : |v₁ i| < 1 := by fin_cases i; exacts [hv₁'.1, hv₁'.2]
    have h3 : 0 < v₁ i * quadrant q' i := by fin_cases i; exacts [hv₁.1, hv₁.2]
    refine ⟨h3.le, ?_⟩
    rw [← abs_of_pos h3, abs_mul, show |quadrant q' i| = 1 by
      generalize q' = q; fin_cases q <;> fin_cases i <;> simp [quadrant], mul_one]
    exact h2.le
  have hrest := diff_subset_room_of_fingered hf (isPreconnected_room_diff c₀ hc₀E q') hstrip' hup
  -- the other circle is still reached
  have hreach : Reaches (stageSystem γ b' w) E j 0 (c.chart.symm !₂[0, 3]) := by
    cases hz with
    | @zero x' _ hx' hxb hxZ hcl =>
      have hxc : x' ∉ c₀.chart.source := fun hc => (hc₀ hc).2 (mem_iUnion.2 ⟨⟨j, hij.symm⟩, hx'⟩)
      have hxc' : x' ∉ c.chart.source := fun hc => hxc (hbox (hcbox hc))
      have hD : IsClosed (c₀.chart.symm '' cornerSquare q') :=
        ((isCompact_cornerSquare q').image c₀.continuous_symm).isClosed
      refine .zero hx' (fun hb => hxb ((hf.eventually_betaUnion_iff hxc').self_of_nhds.1 hb)) hxZ
        (closure_mono hrest (closure_sdiff ⟨closure_sdiff ⟨hcl, ?_⟩, ?_⟩))
      · rw [hD.closure_eq]
        rintro ⟨v₁, -, rfl⟩
        exact hxc (c₀.symm_mem_source v₁)
      · rw [(isClosed_closedTip c).closure_eq]
        rintro ⟨v₁, -, rfl⟩
        exact hxc' (c.symm_mem_source v₁)
  -- the bigon
  set τ := FF.new (true, true, true)
  obtain ⟨p, hpt, hp⟩ := FF.exists_mem_tip true
  have hRt := hf.regionSet_subset_tip G.isOpen_complement FF.frame.isOpen_complement hp hpt
  have hd : FF.frame.DartAt false l (FF.timeB true) (!v) (!v) τ := by
    have := FF.dartAt_beta true true true
    cases v <;> exact this
  obtain ⟨s, hs, hpos⟩ := (((CurveFrame.tendsto_sgn_mul (!v)).eventually
    hd.eventually_onEdge).and (CurveFrame.eventually_sgn_mul_pos (!v))).exists
  have hon := hs hpos
  set u₃ := FF.timeB true + sgn (!v) * s
  have htend : ∀ e : Bool, Tendsto (fun r : ℝ => FF.frame.band false l (u₃, sgn e * r)) (𝓝[>] 0)
      (𝓝 (FF.frame.core false l u₃)) := fun e =>
    tendsto_nhdsWithin_of_tendsto_nhds (((FF.frame.continuous_band false l).comp
      (continuous_const.prodMk (continuous_const.mul continuous_id))).tendsto' 0 _ (by simp))
  have htip : c.tip ⊆ closedTip c :=
    image_mono fun x (hx : x ∈ fingerTip) => ⟨hx.1.le, hx.2.le⟩
  obtain ⟨v₀, ⟨hv₀, -⟩, he⟩ : FF.frame.core false l u₃ ∈ closedTip c :=
    closure_minimal (hRt.trans htip) (isClosed_closedTip c)
      (mem_closure_of_tendsto (htend (!v)) hon.dartRegion)
  have hE₃ : FF.frame.core false l u₃ ∉ E :=
    he ▸ (hc₀ (hbox (hcbox (c.symm_mem_source v₀)))).1
  have h1' : 1 < v₀ 1 := by
    refine lt_of_le_of_ne hv₀ fun h1' => hon.1 ⟨?_, FF.frame.core_mem_circleUnion false l u₃⟩
    rw [← he, hf.alphaUnion_eq, c.alpha_iff _ (c.symm_mem_source v₀), c.apply_symm, h1']
  have hprof : v₀ 1 = fingerProfile (v₀ 0) := by
    have := (hf.beta_iff _ (c.symm_mem_source v₀)).1
      (he.symm ▸ FF.frame.core_mem_circleUnion false l u₃)
    rwa [c.apply_symm] at this
  have hcl : FF.frame.core false l u₃ ∈
      closure (room (stageSystem γ b' w) E (c.chart.symm !₂[0, 3])) := by
    have ht : Tendsto (fun r : ℝ => c.chart.symm !₂[v₀ 0, v₀ 1 + r]) (𝓝[>] 0)
        (𝓝 (FF.frame.core false l u₃)) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((c.continuous_symm.comp (by fun_prop)).tendsto' 0 _ (by
        rw [← he]
        exact congrArg c.chart.symm (by ext i; fin_cases i <;> simp)))
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : (0 : ℝ) < r := hr
    refine hrest ⟨hup _ (by simp; linarith), fun ⟨v₁, hv₁, he'⟩ => ?_⟩
    obtain rfl : v₁ = !₂[v₀ 0, v₀ 1 + r] := c.isOpenEmbedding_symm.injective he'
    have := hv₁.2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
    linarith
  obtain ⟨v₂, hv₂⟩ := exists_side_room FF.frame hE hon.1 hE₃ hcl
  obtain rfl : v₂ = v := by
    by_contra hvv
    obtain rfl : v₂ = !v := by cases v <;> cases v₂ <;> simp_all
    obtain ⟨r, hr, hr'⟩ := (hv₂.and hon.dartRegion).exists
    have ha : c.chart.symm !₂[0, 3] ∈
        room (stageSystem γ b' w) E (c.chart.symm !₂[0, 3]) := by
      refine hrest ⟨hup _ (by simp), fun ⟨v₁, hv₁, he'⟩ => ?_⟩
      obtain rfl : v₁ = !₂[0, 3] := c.isOpenEmbedding_symm.injective he'
      have := hv₁.2.trans (fingerProfile_le_two _)
      norm_num at this
    obtain ⟨v₁, hv₁, he'⟩ := hRt (subset_regionSet_of_isPreconnected isPreconnected_room
      (room_subset.trans sdiff_subset) hr hr' ha)
    obtain rfl : v₁ = !₂[0, 3] := c.isOpenEmbedding_symm.injective he'
    have := hv₁.2.trans_le (fingerProfile_le_two _)
    norm_num at this
  exact ⟨b', hb', FF.frame, τ, l, u₃, v₂, _, (FF.edgeStep_true_new true true).trans
    (FF.edgeStep_false_new true true).symm, (FF.dartAt_alpha true true true).1 ▸
      FF.frame.core_mem_circle true i' _, hRt.trans (by
        rintro _ ⟨x, hx, rfl⟩
        exact (hup x hx.1).1), hon, hE₃, hv₂, hreach⟩

end FurtherProofs.BorderedSlides
