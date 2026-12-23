/-
Fingers that lead two free circles to a common room.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.RoomWays
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.CornerWay
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.FullStages

/-!
# Two free circles next to one room

Let two free circles of a full stage border a connected open set off the free circles.  A way
through the rooms of this set leads from the second circle to the first.  A finger of the second
circle across the first wall of the way shortens it.  So fingers of the second circle bring both
circles next to one room.  They avoid any closed set off the free circles and off the open set.

## Main results

* `FurtherProofs.BorderedSlides.IsFull.exists_shorter_way`: a finger shortens a way.
* `FurtherProofs.BorderedSlides.IsFull.exists_common_component`: two circles next to one room.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer Manifold3 BorderedFloer BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem
open Canon.Floer.Heegaard.Examples (E2)
open FurtherProofs.BorderedNice

noncomputable section

namespace FurtherProofs.BorderedSlides

/-- A set that an injective map fixes misses the images of the sets that it misses. -/
theorem disjoint_image_of_fixed {S : Type*} {φ : S → S} (hφ : Injective φ) {R A : Set S}
    (hR : ∀ z ∈ R, φ z = z) (hA : Disjoint R A) : Disjoint R (φ '' A) := by
  rw [Set.disjoint_left]
  rintro _ hx ⟨y, hy, rfl⟩
  exact Set.disjoint_left.1 hA (hφ (hR _ hx) ▸ hx) hy

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H : CurveSystem S m k}
  {o : Canon.ManifoldOrientation (𝓡 2) S} (F : H.CurveFrame o)

/-- Near a time, a curve meets a finite set at most then. -/
theorem eventually_core_notMem {E : Set S} (hE : E.Finite) (a : Bool) (i : Fin m) (t : ℝ) :
    ∀ᶠ u in 𝓝[≠] t, F.core a i u ∉ E := by
  suffices key : ∀ e ∈ E, ∀ᶠ u in 𝓝[≠] t, F.core a i u ≠ e from
    ((Filter.eventually_all_finite hE).2 key).mono fun u h hu => h _ hu rfl
  intro e _
  by_cases he : F.core a i t = e
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (sub_one_lt t) (lt_add_one t))] with u hu hu1 h
    obtain ⟨-, n, rfl⟩ := F.eq_of_core_eq (he.trans h.symm)
    have h1 : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith [hu1.1]
    have h2 : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hu1.2]
    rw [Int.cast_lt] at h1 h2
    obtain rfl : n = 0 := by omega
    exact hu (by simp)
  · exact nhdsWithin_le_nhds (((F.continuous_band a i).comp
      (Continuous.prodMk_left 0)).continuousAt.eventually_ne he)

include F in
/-- One beta curve meets the chart of a finger. -/
theorem eq_of_mem_source (c : H.FingerChart o) {i l : Fin m}
    (h0 : c.chart.symm !₂[0, 0] ∈ H.beta i) {z : S} (hz : z ∈ c.chart.source)
    (hzl : z ∈ H.beta l) : l = i := by
  set V := ⋃ l : {l // l ≠ i}, H.beta l
  have hdj : ∀ y, y ∈ H.beta i → y ∉ V := fun y hy hV => by
    obtain ⟨⟨l, hl⟩, hly⟩ := mem_iUnion.1 hV
    exact Set.disjoint_left.1 (F.disjoint false hl) hly hy
  have hL : IsPreconnected (c.chart.symm '' {v : E2 | v 1 = 0}) :=
    (convex_hyperplane (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).isLinear
      0).isPreconnected.image _ c.continuous_symm.continuousOn
  have hcov : c.chart.symm '' {v : E2 | v 1 = 0} ⊆ H.beta i ∪ V := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 ((c.beta_iff _ (c.symm_mem_source v)).2 (by rwa [c.apply_symm]))
    by_cases e : l = i
    · exact .inl (e ▸ hl)
    · exact .inr (mem_iUnion.2 ⟨⟨l, e⟩, hl⟩)
  have hsub := (isPreconnected_iff_subset_of_disjoint_closed.1 hL _ V
    (F.isCompact_circle false i).isClosed
    (isClosed_iUnion_of_finite fun l : {l // l ≠ i} => (F.isCompact_circle false l).isClosed)
    hcov (eq_empty_iff_forall_notMem.2 fun y hy => hdj y hy.2.1 hy.2.2)).resolve_right
      fun h => hdj _ h0 (h ⟨_, by simp, rfl⟩)
  by_contra hne
  exact Set.disjoint_left.1 (F.disjoint false hne) hzl (hsub
    ⟨_, (c.beta_iff z hz).1 (mem_iUnion.2 ⟨l, hzl⟩), c.chart.left_inv hz⟩)

end General

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {γ : Fin C.genus → Circle → Capped C H} {d : ℕ}
  {w : Fin d → Capped C H} {b₀ b : Fin H.genus → Circle → Capped C H} {R Q : Set (Capped C H)}
  {i j : Fin H.genus}

/-- The points of a circle off the lower circles. -/
def offLower (f : Circle → Capped C H) : Set (Capped C H) :=
  range f \ circleSet (lowerCircle C H)

/-- A room of a stage that reaches a free circle has a side there. -/
theorem exists_free_side_room (G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation)
    (hR : IsClosed R) (hj : Disjoint R (range (b j))) {z : Capped C H}
    (h : (closure (room (stageSystem γ b w) R z) ∩ offLower (b j)).Nonempty) :
    ∃ l u v, upperIndex C H l = .inr j ∧ (stageSystem γ b w).beta l = range (b j) ∧
      u ∉ G.times false l ∧ G.core false l u ∉ R ∧
      ∀ᶠ s in 𝓝[>] 0, G.band false l (u, sgn v * s) ∈ room (stageSystem γ b w) R z := by
  obtain ⟨p, hp, hpj, hpl⟩ := h
  obtain ⟨l, hl, hβ⟩ := exists_beta_eq (γ := γ) (b := b) w j
  have hpβ : p ∈ (stageSystem γ b w).beta l := hβ ▸ hpj
  obtain ⟨u, rfl⟩ : p ∈ range (G.core false l) := (G.range_core false l).symm ▸ hpβ
  have hu : u ∉ G.times false l := fun h => hpl (alphaUnion_stageSystem (γ := γ) (b := b) w ▸ h.1)
  have huR := Set.disjoint_right.1 hj hpj
  obtain ⟨v, hv⟩ := exists_side_room G hR hu huR hp
  exact ⟨l, u, v, hl, hβ, hu, huR, hv⟩

/-- **A finger shortens a way.**  The finger of a free circle next to the first room of a way,
across the first wall, brings it next to the second room. -/
theorem IsFull.exists_shorter_way (h : IsFull γ w b₀ b) (hR : IsClosed R)
    (ho : (outer C H)ᶜ ⊆ R) (hRb : ∀ l, Disjoint R (range (b l))) (hQR : Disjoint Q R)
    (hQb : Disjoint Q (stageSystem γ b w).betaUnion) (hij : i ≠ j) {n : ℕ}
    {z r : ℕ → Capped C H} (hw : IsWay (stageSystem γ b w) R Q (offLower (b i)) (n + 1) z r)
    (h0 : (closure (room (stageSystem γ b w) R (z 0)) ∩ offLower (b j)).Nonempty)
    (h1 : ∀ l ≤ n, ¬ (closure (room (stageSystem γ b w) R (z (l + 1))) ∩ offLower (b j)).Nonempty) :
    ∃ φ : Capped C H → Capped C H, Canon.IsIsotopicToIdIn (𝓡 2) (outer C H) φ ∧
      (∀ z ∈ R, φ z = z) ∧ (∀ l ≠ j, φ ∘ b l = b l) ∧ IsFull γ w b₀ (fun l => φ ∘ b l) ∧
      (stageSystem γ (fun l => φ ∘ b l) w).betaUnion = φ '' (stageSystem γ b w).betaUnion ∧
      IsWay (stageSystem γ (fun l => φ ∘ b l) w) R (φ '' Q) (offLower (b i)) n
        (fun l => φ (z (l + 1))) (fun l => r (l + 1)) ∧
      (closure (room (stageSystem γ (fun l => φ ∘ b l) w) R (φ (z 1))) ∩
        offLower (φ ∘ b j)).Nonempty := by
  obtain ⟨G⟩ := h.isFreeSystem.exists_frame w
  set X := stageSystem γ b w
  obtain ⟨i₀, u, v, hi₀, hβ, hu, huR, hv⟩ := exists_free_side_room G hR (hRb j) h0
  -- the first wall
  have hα : ∀ q ∈ Q, q ∉ X.complement → q ∈ X.alphaUnion := fun q hq hc =>
    (not_not.1 hc).resolve_right (Set.disjoint_left.1 hQb hq)
  have hr0 := hw.wall 0 n.succ_pos
  obtain ⟨l₀, t, ht⟩ := G.exists_core_eq (a := true) (hα _ hr0.1 hr0.2)
  have htt : t ∉ G.times true l₀ := fun h => Set.disjoint_left.1 hQb hr0.1 (ht ▸ h.2)
  have htR : G.core true l₀ t ∉ R := ht ▸ Set.disjoint_left.1 hQR hr0.1
  obtain ⟨v', hv'⟩ := exists_side_room G hR htt htR (ht ▸ hw.mem_closure 0 n.succ.zero_le)
  obtain ⟨v'', hv''⟩ := exists_side_room G hR htt htR (ht ▸ hw.mem_closure_succ 0 n.succ_pos)
  obtain rfl : v'' = !v' := by
    by_contra hne
    obtain rfl : v'' = v' := by revert hne; cases v' <;> cases v'' <;> decide
    obtain ⟨s, hs, hs'⟩ := (hv'.and hv'').exists
    refine h1 0 n.zero_le ?_
    rwa [← room_eq hs', room_eq hs]
  -- the further points of the way
  set E : Set (Capped C H) := (fun l => r (l + 1)) '' Iic n
  have hE : E.Finite := (finite_Iic n).image _
  have hEQ : ∀ l < n, r (l + 1) ∈ Q \ X.complement := fun l hl => hw.wall _ (by omega)
  have hEj : Disjoint E (range (b j)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨l, hl, rfl⟩ hlj
    rcases (mem_Iic.1 hl).lt_or_eq with hl | rfl
    · exact Set.disjoint_left.1 hQb (hEQ l hl).1 (mem_iUnion.2 ⟨i₀, hβ ▸ hlj⟩)
    · exact Set.disjoint_left.1 (h.isFreeSystem.disjoint hij) hw.last.1 hlj
  have hEc : ∀ q ∈ E, q ∉ X.complement := by
    rintro _ ⟨l, hl, rfl⟩
    rcases (mem_Iic.1 hl).lt_or_eq with hl | rfl
    · exact (hEQ l hl).2
    · obtain ⟨l, -, hl⟩ := exists_beta_eq (γ := γ) (b := b) w i
      exact fun hc => hc (.inr (mem_iUnion.2 ⟨l, hl ▸ hw.last.1⟩))
  have hroom : room X (R ∪ E) (z 0) = room X R (z 0) := by
    have : X.complement \ (R ∪ E) = X.complement \ R := by
      rw [← Set.sdiff_sdiff]
      exact (disjoint_left.2 fun q hq hqE => hEc q hqE hq.1).sdiff_eq_left
    rw [room, this, room]
  -- a chart off these points
  have hnear := (((eventually_side_room G hR htt htR hv').and
    (eventually_side_room G hR htt htR hv'').eventually_nhds).and
      ((G.isClosed_times true l₀).isOpen_compl.mem_nhds htt)).and
        (((G.continuous_band true l₀).comp
          (Continuous.prodMk_left 0)).continuousAt.preimage_mem_nhds (hR.isOpen_compl.mem_nhds htR))
  obtain ⟨t', htE, ⟨⟨ht0, ht1⟩, ht'⟩, htR'⟩ :=
    ((eventually_core_notMem G hE true l₀ t).and (hnear.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 ht1
  obtain ⟨c, u₁, u₂, -, hu₂, hcZ, -, hI, -, hc0, hc1, -, -⟩ := exists_fingerChart_avoiding G
    (Z := R ∪ E) (z₀ := z 0) (hR.union hE.isClosed)
    (fun l => .inl (ho fun hl => (h.isCapBase.mem l).1 (.inl hl))) hu ht'
    (fun hc => hc.elim huR fun hc => Set.disjoint_left.1 hEj hc (hβ ▸ G.core_mem_circle false i₀ u))
    (fun hc => hc.elim htR' htE) (hroom.symm ▸ hv) (hroom.symm ▸ ht0) hδ
  have hcR : Disjoint c.chart.source R := hcZ.mono_right subset_union_left
  have hco : c.chart.source ⊆ outer C H := fun q hq => by_contra fun hqo =>
    Set.disjoint_left.1 hcR hq (ho hqo)
  -- the finger
  obtain ⟨Φ, K, hK, hKc, hΦ, hΦ0, hout, hrise⟩ := exists_rise c
  have himg := fun q hq => hrise.mem_image_iff (Φ 1).bijective (z := q) hq
  obtain ⟨hfree, hf⟩ := h.isFreeSystem.of_push Φ G hco hK hKc hΦ hΦ0 hout himg
  obtain ⟨G'⟩ := hfree.exists_frame w
  set φ : Capped C H ≃ₜ Capped C H := (Φ 1).toHomeomorph
  have hfix : ∀ q ∉ c.chart.source, φ q = q := fun q hq => hout 1 q fun h => hq (hKc h)
  set X' := stageSystem γ (fun l => φ ∘ b l) w
  have hβ' : X'.betaUnion = φ '' X.betaUnion := by
    simp only [betaUnion, image_iUnion]
    exact iUnion_congr fun l => hf.beta_eq_image G G' (Φ 1).bijective (Φ 1).continuous hKc
      (hout 1) himg l
  -- the circle that it moves
  have hc0j : c.chart.symm !₂[0, 0] ∈ X.beta i₀ := hc0 ▸ G.core_mem_circle false i₀ u₁
  have hsym := fun v => c.symm_mem_source v
  have hlow : ∀ v : E2, v 1 ≠ 1 → c.chart.symm v ∉ circleSet (lowerCircle C H) := fun v hv hl => by
    have := (c.alpha_iff _ (hsym v)).1 (alphaUnion_stageSystem (γ := γ) (b := b) w ▸ hl)
    rw [c.apply_symm] at this
    exact hv this
  have hothers : ∀ l ≠ j, ⇑φ ∘ b l = b l := fun l hl => funext fun s => hfix _ fun hs => by
    obtain ⟨i₁, hi₁, hβ₁⟩ := exists_beta_eq (γ := γ) (b := b) w l
    obtain rfl := eq_of_mem_source G c hc0j hs (l := i₁) (hβ₁ ▸ mem_range_self s)
    exact hl (Sum.inr_injective (hi₁.symm.trans hi₀))
  -- the rooms of the way
  have hz : ∀ l ≤ n, c.chart.symm !₂[0, 0] ∉ closure (room X R (z (l + 1))) := fun l hl hc =>
    h1 l hl ⟨_, hc, hβ ▸ hc0j, hlow _ (by simp)⟩
  have himage : ∀ l ≤ n, φ '' room X R (z (l + 1)) ⊆ room X' R (φ (z (l + 1))) := fun l hl =>
    image_room_subset hrise hcR hf.alphaUnion_eq hβ' (hz l hl)
  have hrfix : ∀ l ≤ n, φ (r (l + 1)) = r (l + 1) := fun l hl =>
    hfix _ fun hs => Set.disjoint_left.1 hcZ hs (.inr ⟨l, hl, rfl⟩)
  have hcl : ∀ l ≤ n, ∀ l' ≤ n, r (l' + 1) ∈ closure (room X R (z (l + 1))) →
      r (l' + 1) ∈ closure (room X' R (φ (z (l + 1)))) := fun l hl l' hl' hr =>
    hrfix l' hl' ▸ closure_mono (himage l hl) (image_closure_subset_closure_image φ.continuous
      ⟨_, hr, rfl⟩)
  refine ⟨φ, ⟨Φ, hΦ, Canon.contMDiff_symm_family Φ hΦ, hΦ0, rfl, K, hK, hKc.trans hco, hout⟩,
    fun q hq => hfix q (Set.disjoint_right.1 hcR hq), hothers, h.of_fingered G hfree hf hco G', hβ',
    ⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, hw.last⟩, ?_⟩
  · have := hw.mem (l + 1) (by omega)
    exact ⟨mem_image_of_mem _ this.1, (room_subset (himage l hl (mem_image_of_mem _
      (mem_room this.2 (Set.disjoint_left.1 hQR this.1))))).1⟩
  · have := hw.wall (l + 1) (by omega)
    exact ⟨⟨_, this.1, hrfix l hl.le⟩, fun hc => hc (.inl (hf.alphaUnion_eq ▸ hα _ this.1 this.2))⟩
  · exact hcl l hl l hl (hw.mem_closure (l + 1) (by omega))
  · exact hcl (l + 1) hl l hl.le (hw.mem_closure_succ (l + 1) (by omega))
  -- the tip
  obtain ⟨s, hs, hss⟩ : ∃ s, G.band true l₀ (u₂, sgn (!v') * s) ∈ room X R (z 1) ∧
      G.band true l₀ (u₂, sgn (!v') * s) ∈ c.chart.source := by
    refine ((hball (by rwa [Real.dist_eq])).and (tendsto_nhdsWithin_of_tendsto_nhds
      (((G.continuous_band true l₀).comp (continuous_const.prodMk
        (continuous_const.mul continuous_id))).tendsto' 0 (c.chart.symm !₂[0, 1]) ?_)
          |>.eventually_mem (c.chart.open_source.mem_nhds (hsym _)))).exists
    simpa using hc1.symm
  have htip : 1 < fingerProfile 0 := one_lt_fingerProfile_iff.2 (by norm_num)
  refine ⟨_, tip_mem_closure_room hrise hcR hf.alphaUnion_eq hβ' (hz 0 n.zero_le) hs hss, ?_,
    hlow _ (by simpa using htip.ne')⟩
  obtain ⟨y, hy, hye⟩ := (himg _ (hsym !₂[0, fingerProfile 0])).2 (by rw [c.apply_symm]; simp)
  obtain ⟨l, hl⟩ := mem_iUnion.1 hy
  obtain rfl := eq_of_mem_source G c hc0j (hrise.mem_source_iff.1 (hye.symm ▸ hsym _)) hl
  obtain ⟨x, rfl⟩ := hβ.subset hl
  exact ⟨x, hye⟩

/-- **Fingers along a way** bring both circles next to one room. -/
theorem IsFull.exists_common_room (hR : IsClosed R) (ho : (outer C H)ᶜ ⊆ R) (hij : i ≠ j) (n : ℕ)
    (h : IsFull γ w b₀ b) (hRb : ∀ l, Disjoint R (range (b l))) (hQR : Disjoint Q R)
    (hQb : Disjoint Q (stageSystem γ b w).betaUnion) {z r : ℕ → Capped C H}
    (hw : IsWay (stageSystem γ b w) R Q (offLower (b i)) n z r)
    (h0 : (closure (room (stageSystem γ b w) R (z 0)) ∩ offLower (b j)).Nonempty) :
    ∃ φ : Capped C H → Capped C H, Canon.IsIsotopicToIdIn (𝓡 2) (outer C H) φ ∧
      (∀ z ∈ R, φ z = z) ∧ (∀ l ≠ j, φ ∘ b l = b l) ∧ IsFull γ w b₀ (fun l => φ ∘ b l) ∧
      ∃ z₀ ∈ φ '' Q, ∀ l, l = i ∨ l = j → (closure
        (room (stageSystem γ (fun l => φ ∘ b l) w) R z₀) ∩ offLower (φ ∘ b l)).Nonempty := by
  induction n using Nat.strong_induction_on generalizing b Q z r with
  | _ n ih =>
  by_cases hl : ∃ l ≤ n, 0 < l ∧
      (closure (room (stageSystem γ b w) R (z l)) ∩ offLower (b j)).Nonempty
  · obtain ⟨l, hln, hl, hlj⟩ := hl
    exact ih (n - l) (by omega) h hRb hQR hQb (hw.drop hln) (by simpa using hlj)
  push Not at hl
  rcases n with _ | n
  · refine ⟨id, .id, fun _ _ => rfl, fun _ _ => rfl, h, z 0, ⟨_, (hw.mem 0 le_rfl).1, rfl⟩, ?_⟩
    rintro l (rfl | rfl)
    exacts [⟨_, hw.mem_closure 0 le_rfl, hw.last⟩, h0]
  obtain ⟨φ, hφ, hφR, hφj, hfull, hβ, hway, hnext⟩ := h.exists_shorter_way hR ho hRb hQR hQb hij hw
    h0 fun l hln hc => hc.ne_empty (hl _ (by omega) l.succ_pos)
  have himg := fun {A} => disjoint_image_of_fixed (A := A) hφ.bijective.1 hφR
  rw [← hφj i hij] at hway
  obtain ⟨ψ, hψ, hψR, hψj, hfull', z₀, hz₀, hnear⟩ := ih n n.lt_succ_self hfull
    (fun l => range_comp φ (b l) ▸ himg (hRb l)) (himg hQR.symm).symm
    (hβ ▸ (disjoint_image_iff hφ.bijective.1).2 hQb) hway hnext
  refine ⟨ψ ∘ φ, hψ.comp hφ, fun q hq => ?_, fun l hl => ?_, hfull', z₀, ?_, hnear⟩
  · rw [comp_apply, hφR q hq, hψR q hq]
  · rw [comp_assoc, hψj l hl, hφj l hl]
  · rwa [image_comp]

/-- **Two free circles next to one room.**  Let two free circles of a full stage border a connected
open set `Q` off the free circles and off a closed set `R`.  An isotopy that fixes `R` and moves the
second circle alone leads to a full stage where both are next to one component off the curves and
off `R`, with a point in the image of `Q`. -/
theorem IsFull.exists_common_component (h : IsFull γ w b₀ b) (hR : IsClosed R)
    (hRb : ∀ l, Disjoint R (range (b l))) (hQ : IsOpen Q) (hQc : IsPreconnected Q)
    (hQo : Q ⊆ outer C H) (hQR : Disjoint Q R) (hQb : ∀ l, Disjoint Q (range (b l))) (hij : i ≠ j)
    (hi : range (b i) ⊆ closure Q) (hj : range (b j) ⊆ closure Q) :
    ∃ φ : Capped C H → Capped C H, Canon.IsIsotopicToIdIn (𝓡 2) (outer C H) φ ∧
      (∀ z ∈ R, φ z = z) ∧ (∀ l ≠ j, φ ∘ b l = b l) ∧ IsFull γ w b₀ (fun l => φ ∘ b l) ∧
      ∀ G : (stageSystem γ (fun l => φ ∘ b l) w).CurveFrame (cappedFrame C H).orientation,
        ∃ z₀ ∈ φ '' Q, ∀ l, l = i ∨ l = j → ∃ l' u v, upperIndex C H l' = .inr l ∧
          u ∉ G.times false l' ∧ G.core false l' u ∉ R ∧ SideIn G R z₀ false l' u v := by
  have hR' : IsClosed (R ∪ (outer C H)ᶜ) := hR.union (isOpen_outer C H).isClosed_compl
  have hRb' : ∀ l, Disjoint (R ∪ (outer C H)ᶜ) (range (b l)) := fun l =>
    disjoint_union_left.2 ⟨hRb l, disjoint_compl_left_iff_subset.2
      (range_subset_iff.2 (h.isFreeSystem.mem_outer l))⟩
  have hQR' : Disjoint Q (R ∪ (outer C H)ᶜ) :=
    disjoint_union_right.2 ⟨hQR, disjoint_compl_right_iff_subset.2 hQo⟩
  have hQβ : Disjoint Q (stageSystem γ b w).betaUnion := by
    rw [betaUnion_stageSystem]
    exact disjoint_union_right.2 ⟨(h.isFreeSystem.isCapSystem.disjoint_outer.mono_right hQo).symm,
      disjoint_iUnion_right.2 hQb⟩
  obtain ⟨G⟩ := h.isFreeSystem.exists_frame w
  have hstart : ∀ l, range (b l) ⊆ closure Q → ∃ z ∈ Q ∩ (stageSystem γ b w).complement,
      (closure (room (stageSystem γ b w) (R ∪ (outer C H)ᶜ) z) ∩ offLower (b l)).Nonempty := by
    intro l hl
    obtain ⟨l', -, hβ⟩ := exists_beta_eq (γ := γ) (b := b) w l
    obtain ⟨u, hu⟩ := (G.eventually_notMem_times false l' 0).exists
    have hp : G.core false l' (0 + u) ∈ range (b l) := hβ ▸ G.core_mem_circle false l' _
    obtain ⟨z, hz, hpz⟩ := exists_room_of_mem_closure G hR' hQ (hl hp)
      (Set.disjoint_right.1 (hRb' l) hp)
    exact ⟨z, hz, _, hpz, hp, fun hc => hu ⟨(alphaUnion_stageSystem w).symm.subset hc,
      G.core_mem_circleUnion false l' _⟩⟩
  obtain ⟨x, hx, hxj⟩ := hstart j hj
  obtain ⟨y, hy, p, hp, hpi⟩ := hstart i hi
  obtain ⟨n, z, r, rfl, hway⟩ := exists_isWay G hR' hQ hQc hQR' hx hy hpi hp
  obtain ⟨φ, hφ, hφR, hφj, hfull, z₀, hz₀, hboth⟩ :=
    h.exists_common_room hR' subset_union_right hij n hRb' hQR' hQβ hway hxj
  refine ⟨φ, hφ, fun z hz => hφR z (.inl hz), hφj, hfull, fun G => ⟨z₀, hz₀, fun l hl => ?_⟩⟩
  obtain ⟨l', u, v, hl', -, hu, huR, hv⟩ := exists_free_side_room G hR'
    (range_comp φ (b l) ▸ disjoint_image_of_fixed hφ.bijective.1 hφR (hRb' l)) (hboth l hl)
  exact ⟨l', u, v, hl', hu, fun hc => huR (.inl hc), hv.mono fun s hs =>
    connectedComponentIn_mono _ (sdiff_subset_sdiff_right subset_union_left) hs⟩

end FurtherProofs.BorderedSlides

end
