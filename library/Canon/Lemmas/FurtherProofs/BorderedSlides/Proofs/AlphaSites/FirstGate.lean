/-
The first square with a bigon beyond it between two lower circles.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSites.Bigon
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSites.Gate

/-!
# The first gate

Between two lower circles that border on one connected open set of the diagram, fingers make a
square in this set that joins them, with a bigon beyond its edge on the second circle: a free circle
is brought to the first one, the way from there to the second one is opened, and the free edge of a
small bigon at the first one is pushed across the second one.

## Main definitions

* `FurtherProofs.BorderedSlides.Borders`: a lower circle on the boundary of a set.

## Main results

* `FurtherProofs.BorderedSlides.IsFull.exists_gate`: the square and the bigon.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open BorderedFloer BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem
open Canon.Floer.Heegaard.Examples (E2)
open FurtherProofs.BorderedNice

noncomputable section

namespace FurtherProofs.BorderedSlides

/-- A connected set that meets an open set and not its frontier lies in it. -/
theorem subset_of_disjoint_frontier {S : Type*} [TopologicalSpace S] {T Q : Set S}
    (hT : IsPreconnected T) (hQ : IsOpen Q) (hf : ∀ x ∈ T, x ∉ frontier Q)
    (hne : (T ∩ Q).Nonempty) : T ⊆ Q :=
  hT.subset_left_of_subset_union hQ isClosed_closure.isOpen_compl
    (Set.disjoint_left.2 fun _ h h' => h' (subset_closure h))
    (fun x hx => or_iff_not_imp_right.2 fun h => by_contra fun hq =>
      hf x hx ⟨not_not.1 h, hQ.interior_eq.symm ▸ hq⟩) hne

section Curves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {o : Canon.ManifoldOrientation (𝓡 2) S} {m k : ℕ}
  {H H' : CurveSystem S m k} {F : H.CurveFrame o}

/-- An open set off the alpha curves that ends, near a point of an alpha circle, at alpha curves
only reaches all points of the circle near it. -/
theorem eventually_mem_closure_of_frontier (F : H.CurveFrame o) {i : Fin m} {p : S}
    (hp : p ∈ H.alpha i) {Q : Set S} (hQ : IsOpen Q) (hQA : Disjoint Q H.alphaUnion)
    (hpQ : p ∈ closure Q) (hf : ∀ᶠ q in 𝓝 p, q ∈ frontier Q → q ∈ H.alphaUnion) :
    ∀ᶠ q in 𝓝 p, q ∈ H.alpha i → q ∈ closure Q := by
  have hr : (range fun t => F.band true i (t, 0)) = H.alpha i := F.range_core true i
  obtain ⟨u, rfl⟩ := hr.symm ▸ hp
  have hother : ∀ᶠ q in 𝓝 (F.band true i (u, 0)), q ∉ ⋃ l : {l // l ≠ i}, H.alpha l :=
    (isClosed_iUnion_of_finite fun l : {l // l ≠ i} =>
      (F.isCompact_circle true l).isClosed).isOpen_compl.mem_nhds fun h => by
        obtain ⟨⟨l, hl⟩, hul⟩ := mem_iUnion.1 h
        exact Set.disjoint_left.1 (F.disjoint true hl) hul hp
  have hloc := (F.isOrientedBand true i).1.isLocalDiffeomorph.isOpenMap
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1
    ((F.continuous_band true i).continuousAt.eventually (hf.and hother))
  have hball : ∀ {x : ℝ × ℝ}, x ∈ Metric.ball (u, (0 : ℝ)) ε ↔ |x.1 - u| < ε ∧ |x.2| < ε := by
    simp [Prod.dist_eq, Real.dist_eq]
  -- off the core the band meets no alpha curve
  have hoff : ∀ x ∈ Metric.ball (u, (0 : ℝ)) ε, F.band true i x ∈ H.alphaUnion → x.2 = 0 := by
    intro x hx hxa
    obtain ⟨l, t, ht⟩ := F.exists_core_eq (a := true) hxa
    by_cases hl : l = i
    · subst hl
      exact (F.eq_of_band_eq ht).1.symm
    · exact absurd (mem_iUnion.2 ⟨⟨l, hl⟩, ht ▸ F.core_mem_circle true l t⟩) (hb x hx).2
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hq₀⟩ := mem_closure_iff.1 hpQ _
    (hloc _ Metric.isOpen_ball) ⟨_, Metric.mem_ball_self hε, rfl⟩
  have hw₀ : x₀.2 ≠ 0 := fun h => Set.disjoint_left.1 hQA hq₀ (mem_iUnion.2 ⟨i, by
    have := F.core_mem_circle true i x₀.1
    rwa [CurveFrame.core, ← h] at this⟩)
  obtain ⟨v, hv⟩ : ∃ v, 0 < sgn v * x₀.2 := by
    rcases lt_or_gt_of_ne hw₀ with h | h
    exacts [⟨false, by simpa using h⟩, ⟨true, by simpa using h⟩]
  have habs : ∀ w : ℝ, |sgn v * w| = |w| := fun w => by cases v <;> simp
  have hsub : (fun x : ℝ × ℝ => F.band true i (x.1, sgn v * x.2)) ''
      (Ioo (u - ε) (u + ε) ×ˢ Ioo 0 ε) ⊆ Q := by
    refine subset_of_disjoint_frontier ((isPreconnected_Ioo.prod isPreconnected_Ioo).image _
      ((F.continuous_band true i).comp (continuous_fst.prodMk
        (continuous_const.mul continuous_snd))).continuousOn) hQ ?_
      ⟨_, ⟨(x₀.1, sgn v * x₀.2), ?_, ?_⟩, hq₀⟩
    · rintro _ ⟨⟨t, w⟩, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩ hfr
      have hx : (t, sgn v * w) ∈ Metric.ball (u, (0 : ℝ)) ε :=
        hball.2 ⟨abs_lt.2 ⟨by linarith, by linarith⟩, by rwa [habs, abs_of_pos h3]⟩
      exact mul_ne_zero (by cases v <;> simp) h3.ne' (hoff _ hx ((hb _ hx).1 hfr))
    · obtain ⟨h1, h2⟩ := hball.1 hx₀
      refine ⟨⟨by linarith [abs_lt.1 h1], by linarith [abs_lt.1 h1]⟩, hv, ?_⟩
      rwa [← abs_of_pos hv, habs]
    · simp only [← mul_assoc, sgn_mul_self, one_mul]
  refine hloc.nhds_le (u, (0 : ℝ)) (mem_map.2 ?_)
  filter_upwards [Metric.ball_mem_nhds (u, (0 : ℝ)) hε] with ⟨t, w⟩ hx hxi
  obtain rfl : w = 0 := hoff _ hx (mem_iUnion.2 ⟨i, hxi⟩)
  refine closure_mono hsub (mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
    (f := fun s : ℝ => F.band true i (t, sgn v * s)) ?_ ?_)
  · exact tendsto_nhdsWithin_of_tendsto_nhds (((F.continuous_band true i).comp
      (continuous_const.prodMk (continuous_const.mul continuous_id))).tendsto' 0 _ (by simp))
  · have h1 := abs_lt.1 (hball.1 hx).1
    filter_upwards [Ioo_mem_nhdsGT hε] with s hs
    exact ⟨(t, s), ⟨⟨by linarith, by linarith⟩, hs⟩, rfl⟩

/-- **The free edge of a bigon pushed across another lower circle**: the bigon becomes a square that
joins the two circles, and beyond the second one there is a new bigon. -/
theorem hasTip_old {c : H.FingerChart o} {i j : Fin m} {u₁ u₂ : ℝ} {v v' : Bool}
    (FF : c.FingerFrame F H' i j u₁ u₂ v v') {τ : H.Dart}
    (hτ : F.edgeStep true τ = F.edgeStep false τ) (hon : F.OnEdge false i u₁ (!v) τ)
    (hj : (τ.1 : S) ∉ H.alpha j) :
    HasTip FF.frame.toSquareMap (FF.old τ) ∧
      ((FF.frame.edgeStep false (FF.old τ)).1 : S) ∈ H'.alpha j := by
  have he : (true == !v) = !v := by cases v <;> rfl
  obtain ⟨r, hr⟩ : ∃ r, xor true (decide (τ.2.val % 2 = 0)) = r := ⟨_, rfl⟩
  have h1 : FF.frame.edgeStep false (FF.old τ) = FF.new (r, false, true) :=
    hr ▸ FF.edgeStep_false_old (l := true) (he.symm ▸ hon)
  have hr' : xor true (decide ((F.edgeStep false τ).2.val % 2 = 0)) = !r := by
    have := CurveFrame.edgeStep_mod_two (F := F) false τ
    rw [← hr]
    rcases Nat.mod_two_eq_zero_or_one τ.2.val with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one (F.edgeStep false τ).2.val with h' | h' <;> simp_all
  have h2 : FF.frame.edgeStep false (FF.old (F.edgeStep false τ)) = FF.new (!r, false, true) :=
    hr' ▸ FF.edgeStep_false_old (l := true) (he.symm ▸ hon.edgeStep)
  have h3 : FF.frame.edgeStep true (FF.old τ) = FF.old (F.edgeStep true τ) :=
    FF.insertion_alpha.edgeStep_of_not_onEdge fun w ⟨_, t, σ, _, _, hd⟩ =>
      hj (hd.1 ▸ F.core_mem_circle true j t)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · show FF.frame.edgeStep false (FF.frame.edgeStep true (FF.old τ)) =
      FF.frame.edgeStep true (FF.frame.edgeStep false (FF.old τ))
    rw [h1, h3, hτ, h2, FF.edgeStep_true_new]
  · show FF.frame.edgeStep false (H'.flipDart true (FF.frame.edgeStep false (FF.old τ))) =
      FF.frame.edgeStep true (H'.flipDart true (FF.frame.edgeStep false (FF.old τ)))
    rw [h1, FF.flipDart_true_new, Bool.not_false, FF.edgeStep_true_new, FF.edgeStep_false_new]
  · show H'.flipDart false (FF.frame.edgeStep false (FF.old τ)) ≠
      FF.frame.edgeStep true (FF.frame.edgeStep false (FF.old τ))
    rw [h1, FF.flipDart_false_new, FF.edgeStep_true_new]
    intro h
    have := FF.bijective.1 (a₁ := .inr _) (a₂ := .inr _) h
    simp at this
  · rw [h1, (FF.dartAt_alpha r false true).1]
    exact FF.frame.core_mem_circle true j _

end Curves

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {γ : Fin C.genus → Circle → Capped C H} {n : ℕ}
  {w : Fin n → Capped C H} {b₀ b : Fin H.genus → Circle → Capped C H}

/-- A set borders on a lower circle: near a point of the circle in its closure, on the side of the
diagram, it ends only at lower circles. -/
def Borders (Q : Set (Capped C H))
    (x : (Fin C.alphaCount ⊕ Fin H.alphaCount) ⊕ Fin (2 * k)) : Prop :=
  ∃ p ∈ range (lowerCircle C H x), p ∈ outer C H ∧ p ∈ closure Q ∧
    ∀ᶠ q in 𝓝 p, q ∈ frontier Q → q ∈ circleSet (lowerCircle C H)

/-- **The first gate**: in a connected open set that borders on two lower circles, fingers make a
square that joins them, with a bigon beyond its edge on the second one. -/
theorem IsFull.exists_gate (h : IsFull γ w b₀ b) {Q : Set (Capped C H)} (hQ : IsOpen Q)
    (hc : IsPreconnected Q) (ho : Q ⊆ outer C H) (hl : Disjoint Q (circleSet (lowerCircle C H)))
    {x y : (Fin C.alphaCount ⊕ Fin H.alphaCount) ⊕ Fin (2 * k)} (hxy : x ≠ y) (hx : Borders Q x)
    (hy : Borders Q y) :
    ∃ b', IsFull γ w b₀ b' ∧
      ∃ (G : (stageSystem γ b' w).CurveFrame (cappedFrame C H).orientation)
        (t : (stageSystem γ b' w).Dart),
        (stageSystem γ b' w).regionSet (dartRegion G.isTransverse t) ⊆ Q ∧
        (t.1 : Capped C H) ∈ range (lowerCircle C H x) ∧
        ((G.toSquareMap.sB t).1 : Capped C H) ∈ range (lowerCircle C H y) ∧
        HasTip G.toSquareMap t := by
  obtain ⟨p, hpx, hpo, hpQ, hfp⟩ := hx
  obtain ⟨p', hpy, hpo', hpQ', hfp'⟩ := hy
  have halpha : ∀ (b : Fin H.genus → Circle → Capped C H) x,
      (stageSystem γ b w).alpha ((lowerIndex C H).symm x) = range (lowerCircle C H x) := by
    intro b x
    show range (lowerCircle C H (lowerIndex C H _)) = _
    rw [Equiv.apply_symm_apply]
  have hunion : ∀ b : Fin H.genus → Circle → Capped C H,
      (stageSystem γ b w).alphaUnion = circleSet (lowerCircle C H) := fun b =>
    alphaUnion_stageSystem w
  set i := (lowerIndex C H).symm x
  set j := (lowerIndex C H).symm y
  have hij : i ≠ j := (lowerIndex C H).symm.injective.ne hxy
  -- near the two points the set ends at lower circles only
  obtain ⟨V, hV, hVo, hpV⟩ :=
    eventually_nhds_iff.1 (hfp.and ((isOpen_outer C H).eventually_mem hpo))
  obtain ⟨V', hV', hVo', hpV'⟩ :=
    eventually_nhds_iff.1 (hfp'.and ((isOpen_outer C H).eventually_mem hpo'))
  set E : Set (Capped C H) := (Q ∪ (V ∪ V'))ᶜ
  have hE : IsClosed E := (hQ.union (hVo.union hVo')).isClosed_compl
  have hEo : Eᶜ ⊆ outer C H := by
    rw [compl_compl]
    exact union_subset ho (union_subset (fun q hq => (hV q hq).2) fun q hq => (hV' q hq).2)
  have hQE : Disjoint Q E := disjoint_compl_right.mono_left subset_union_left
  have trap : ∀ {T : Set (Capped C H)}, IsPreconnected T →
      (∀ q ∈ T, q ∉ circleSet (lowerCircle C H) ∧ q ∉ E) → (T ∩ Q).Nonempty → T ⊆ Q := by
    intro T hT hTE hne
    refine subset_of_disjoint_frontier hT hQ (fun q hq hfr => ?_) hne
    rcases not_not.1 (hTE q hq).2 with h | h | h
    · exact hfr.2 (hQ.interior_eq.symm ▸ h)
    · exact (hTE q hq).1 ((hV q h).1 hfr)
    · exact (hTE q hq).1 ((hV' q h).1 hfr)
  -- a crossing on the first circle
  obtain ⟨G⟩ := h.isFreeSystem.exists_frame w
  obtain ⟨B, hB, hBo, hpB⟩ := eventually_nhds_iff.1 (eventually_mem_closure_of_frontier G
    (halpha b x ▸ hpx) hQ (hunion b ▸ hl) hpQ (hunion b ▸ hfp))
  obtain ⟨b₁, h₁, x₁, ⟨hxB, hxV⟩, -, hxi, hxc⟩ :=
    h.exists_crossing (i := i) (halpha b x ▸ hpx) hpo (hBo.inter hVo) ⟨hpB, hpV⟩
  have hxE : x₁ ∉ E := not_not.2 (.inr (.inl hxV))
  obtain ⟨G₁⟩ := h₁.isFreeSystem.exists_frame w
  have hnear : ∀ {q}, q ∈ closure Q → q ∉ E → ∃ z ∈ Q, z ∈ (stageSystem γ b₁ w).complement ∧
      q ∈ closure (room (stageSystem γ b₁ w) E z) := by
    intro q hq hqE
    obtain ⟨z, hz, hqz⟩ := ((mem_closure_iff_frequently.1 (closure_minimal
      ((dense_complement G₁).open_subset_closure_inter hQ) isClosed_closure hq)).and_eventually
        (eventually_mem_closure_room G₁ hE hqE)).exists
    exact ⟨z, hz.1, hz.2, hqz hz.2⟩
  obtain ⟨z₁, hz₁Q, hz₁c, hz₁⟩ := hnear (hB x₁ hxB hxi) hxE
  -- the way to the second circle
  have hr : (range fun t => G₁.band true j (t, 0)) = range (lowerCircle C H y) :=
    (G₁.range_core true j).trans (halpha b₁ y)
  obtain ⟨u₀, rfl⟩ := hr.symm ▸ hpy
  have htend : Tendsto (fun s : ℝ => G₁.band true j (u₀ + s, 0)) (𝓝[≠] 0)
      (𝓝 (G₁.band true j (u₀, 0))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (((G₁.continuous_band true j).comp
      ((continuous_const.add continuous_id).prodMk continuous_const)).tendsto' 0 _ (by simp))
  obtain ⟨s, hs, hsQ, hsV⟩ := ((G₁.eventually_notMem_times true j u₀).and (htend.eventually
    ((eventually_mem_closure_of_frontier G₁ (G₁.core_mem_circle true j u₀) hQ (hunion b₁ ▸ hl)
      hpQ' (hunion b₁ ▸ hfp')).and (hVo'.eventually_mem hpV')))).exists
  have hsE : G₁.band true j (u₀ + s, 0) ∉ E := not_not.2 (.inr (.inr hsV))
  obtain ⟨z₂, hz₂Q, hz₂c, hz₂⟩ := hnear (hsQ (G₁.core_mem_circle true j _)) hsE
  have hQE' : ∀ {z}, z ∈ Q → z ∉ E := fun hz => Set.disjoint_left.1 hQE hz
  obtain ⟨m, hm⟩ := Reaches.exists_of_reflTransGen (reflTransGen_room G₁ hE hc hQE (hunion b₁ ▸ hl)
    hz₁Q hz₂Q (subset_closure (mem_room hz₁c (hQE' hz₁Q)))
    (subset_closure (mem_room hz₂c (hQE' hz₂Q))))
    (.zero (G₁.core_mem_circle true j _) (fun hb => hs ⟨G₁.core_mem_circleUnion true j _, hb⟩)
      hsE hz₂)
  obtain ⟨b₂, h₂, hcr, hr₂, hm₂⟩ := h₁.exists_reaches hE hEo hm
  have hz₁' : room (stageSystem γ b₂ w) E z₁ ⊆ Q := by
    refine trap isPreconnected_room (fun q hq => ⟨fun ha => ?_, (room_subset hq).2⟩)
      ⟨z₁, hr₂ (mem_room hz₁c (hQE' hz₁Q)), hz₁Q⟩
    exact ((mem_complement_iff true).1 (room_subset hq).1).1 ((hunion b₂).symm.subset ha)
  -- a bigon at the first circle, and a finger out of it across the second one
  obtain ⟨b₃, h₃, G₃, τ, l, u, v, q, hτ, hτi, hτQ, hon, huE, hv, hq⟩ :=
    h₂.exists_bigon hE hEo hij (hcr hxc) hxi hxE (closure_mono hr₂ hz₁) hm₂
  obtain ⟨x', hx', hxb', hxE', hcl⟩ : ∃ x' ∈ (stageSystem γ b₃ w).alpha j,
      x' ∉ (stageSystem γ b₃ w).betaUnion ∧ x' ∉ E ∧
        x' ∈ closure (room (stageSystem γ b₃ w) E q) := by
    cases hq with
    | zero h1 h2 h3 h4 => exact ⟨_, h1, h2, h3, h4⟩
  have hr₃ : (range fun t => G₃.band true j (t, 0)) = (stageSystem γ b₃ w).alpha j :=
    G₃.range_core true j
  obtain ⟨u', rfl⟩ := hr₃.symm ▸ hx'
  have hu' : u' ∉ G₃.times true j := fun hc => hxb' hc.2
  obtain ⟨v', hv'⟩ := exists_side_room G₃ hE hu' hxE' hcl
  obtain ⟨b₄, c, u₁, u₂, h₄, hf, -, -, hcE, -, hu₁, -, -, -, ⟨FF⟩⟩ :=
    h₃.exists_finger G₃ hE hEo hon.1 hu' huE hxE' hv hv' one_pos
  obtain ⟨htip, hsB⟩ := hasTip_old FF hτ (hon.congr hu₁) fun hj =>
    Set.disjoint_left.1 (G₃.disjoint true hij) hτi hj
  refine ⟨b₄, h₄, FF.frame, FF.old τ, ?_, ?_, halpha b₄ y ▸ hsB, htip⟩
  · obtain ⟨z, hz, hz'⟩ := (FF.frequently_region τ).exists
    refine trap ?_ (fun q hq => ⟨fun ha => ?_, ?_⟩) ⟨z, hz', hz₁' (hτQ hz)⟩
    · rw [regionSet_eq_connectedComponentIn hz']
      exact isPreconnected_connectedComponentIn
    · exact ((mem_complement_iff true).1 (regionSet_subset_complement _ hq)).1
        ((hunion b₄).symm.subset ha)
    · rcases regionSet_old_subset FF hf τ hq with h | h
      exacts [hQE' (hz₁' (hτQ h)), Set.disjoint_left.1 hcE h]
  · rw [FF.coe_old]
    exact halpha b₃ x ▸ hτi

end FurtherProofs.BorderedSlides
