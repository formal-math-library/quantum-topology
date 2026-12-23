/-
Cutting a slab ball along a circle in the disc of a loop.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Cuts.Sides
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Chain
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Cuts.Right

/-!
# Cuts along inner circles

Over a circle of the top section whose disc misses the base of the core the boundary of a slab
ball is a vertical tube. Cutting it at one of the two sides of the slab leaves the core on the
side away from the slab, for the boundary between the two cuts is the tube alone.

## Main results

* `HandleCalculus.Gamma4.SaddlePair.IsSlabBall.exists_cut_inner`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace HandleCalculus.Gamma4

open Canon.Alexander (cylinder)

/-- The same cut from the other side has the same circles. -/
theorem Cut.flip_chart_image_sphere (c : Cut) :
    c.flip.chart '' sphere 0 1 = c.chart '' sphere 0 1 := by
  show (Cut.conjPlane.trans c.chart) '' _ = _
  rw [Diffeomorph.coe_trans, image_comp]
  congr 1
  exact Set.ext fun x => ⟨fun ⟨y, hy, e⟩ => e ▸ mem_sphere_zero_iff_norm.2
    ((Complex.norm_conj y).trans (mem_sphere_zero_iff_norm.1 hy)),
    fun hx => ⟨starRingEnd ℂ x, mem_sphere_zero_iff_norm.2
      ((Complex.norm_conj x).trans (mem_sphere_zero_iff_norm.1 hx)), Complex.conj_conj x⟩⟩

namespace SaddlePair.IsSlabBall

variable {X : SaddlePair} {c : Cut} {a h : ℝ} {B B₁ B₂ P Q : Set (ℂ × ℝ)} {κ : ℝ} {A : Finset ℝ}

/-- Off the boxes a zero of the plane function carries a segment of the boundary, on the side of
the wall of a cut beyond it. -/
theorem point_mem_upper (hB : X.IsSlabBall h (3 / 2) (-(3 / 2)) B) (hc : X.IsCutAt c a)
    (hs : c.Sides B B₁ B₂ κ P Q) {v : ℂ} (hv : v ∈ c.chart '' sphere 0 1)
    (hoff : ∀ i, v ∉ X.chart i '' ball 0 1) (h0 : X.planeFun v = 0) {t : ℝ} (ht : |t| < h)
    (ht0 : |a + c.scale / X.unit * 3| < h) (h3 : 3 ≤ (t - a) / (c.scale / X.unit)) :
    X.point v t ∈ P := by
  set σ := c.scale / X.unit
  have hσ : σ ≠ 0 := div_ne_zero c.scale_ne_zero X.unit_ne_zero
  set I := uIcc (a + σ * 3) t
  refine hs.subset_upper (isPreconnected_point v I isPreconnected_uIcc) ?_ ?_ ?_
    (mem_image_of_mem _ right_mem_uIcc)
  · rintro _ ⟨u, hu, rfl⟩
    refine (hB.mem_frontier_iff ?_).2 (by rw [point, X.slabFun_eq_planeFun hoff, h0, mul_zero])
    rw [relHeight_point]
    rcases mem_uIcc.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [(abs_le_max_abs_abs h1 h2).trans_lt (max_lt ht0 ht),
      (abs_le_max_abs_abs h1 h2).trans_lt (max_lt ht ht0)]
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨w, hw, e⟩
    have he := congrArg X.relHeight e
    rw [relHeight_point, hc.relHeight_map] at he
    have hu3 : 3 ≤ (u - a) / σ := by
      rcases hσ.lt_or_gt with hneg | hpos
      · rw [le_div_iff_of_neg hneg] at h3 ⊢
        rcases mem_uIcc.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      · rw [le_div_iff₀ hpos] at h3 ⊢
        rcases mem_uIcc.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    rw [← he, add_sub_cancel_left, mul_div_cancel_left₀ _ hσ] at hu3
    linarith [hw.2.2]
  · obtain ⟨x, hx, rfl⟩ := hv
    refine ⟨_, mem_image_of_mem _ left_mem_uIcc, (hs.upper_inter_box.symm.subset
      ⟨(x, 3), ⟨mem_sphere_zero_iff_norm.1 hx, by norm_num⟩, ?_⟩).1⟩
    rw [← X.point_relHeight (c.map (x, 3)), hc.relHeight_map]
    rfl

/-- **Cutting along an inner circle.** -/
theorem exists_cut_inner (hB : X.IsSlabBall h (3 / 2) (-(3 / 2)) B) (hh : 7 / 2 < h)
    (hconn : X.chart 1 0 ∈ X.nodeComponent) (hlev : X.bandLevels ⊆ A) (hst : IsStraight A B)
    {γ : ℂ ≃ₘ[ℝ] ℂ} {K' : Set ℂ} (hγ : Disjoint (γ '' closedBall 0 1) X.coreBase)
    (hK' : IsClosed K') (hd : Disjoint K' (γ '' closedBall 0 1))
    (hZ : {v | X.sectionFun (1 / 100) (-(1 / 100)) v = 0} = γ '' sphere 0 1 ∪ K') :
    ∃ (a : ℝ) (c : Cut) (κ : ℝ) (B₁ B₂ P Q : Set (ℂ × ℝ)) (m : ℝ),
      c.IsAt A ∧ X.IsCutAt c a ∧ 29 / 10 ≤ |a| ∧ c.Sides B B₁ B₂ κ P Q ∧ X.core ⊆ P ∧
        c.chart '' sphere 0 1 = γ '' sphere 0 1 ∧ 7 / 2 < m ∧ m < h ∧
        ∀ w : ℂ × ℝ, w.2 ∈ Icc 1 2 → m < |X.relHeight (c.map w)| := by
  set U : Set ℂ := K'ᶜ ∩ X.coreBaseᶜ
  have hU : IsOpen U := hK'.isOpen_compl.inter X.isCompact_coreBase.isClosed.isOpen_compl
  have hdiscU : γ '' closedBall 0 1 ⊆ U := fun v hv =>
    ⟨disjoint_right.1 hd hv, disjoint_left.1 hγ hv⟩
  have hbox : ∀ {v}, v ∈ U → ∀ i, v ∉ X.chart i '' closedBall 0 1 := fun hv i hi => hv.2 (.inr
    (mem_iUnion.2 ⟨i, image_mono (closedBall_subset_closedBall one_le_two) hi⟩))
  have hoff : ∀ {v}, v ∈ U → ∀ i, v ∉ X.chart i '' ball 0 1 := fun hv i hi =>
    hbox hv i (image_mono ball_subset_closedBall hi)
  have hzero : ∀ {v}, v ∈ U → (X.planeFun v = 0 ↔ v ∈ γ '' sphere 0 1) := fun {v} hv => by
    have e := X.sectionFun_of_notMem (hbox hv 0) (hbox hv 1) (1 / 100) (-(1 / 100))
    rw [← e]
    show v ∈ {v | X.sectionFun (1 / 100) (-(1 / 100)) v = 0} ↔ _
    rw [hZ]
    exact ⟨fun h => h.resolve_right hv.1, .inl⟩
  have hsphU : ∀ {v}, v ∈ γ '' sphere 0 1 → v ∈ U := fun hv =>
    hdiscU (image_mono sphere_subset_closedBall hv)
  -- the levels
  have hAp : X.level + 7 / 2 * X.unit ∈ A := hlev (by simp [bandLevels])
  have hAm : X.level + -(7 / 2) * X.unit ∈ A := hlev (by simp [bandLevels, sub_eq_add_neg])
  -- the slices
  have hsl : ∀ b : ℝ, |b| < h → ∃ K'' : Set ℂ, IsClosed K'' ∧
      Disjoint K'' (γ '' closedBall 0 1) ∧
      {x : ℂ | ((x, X.level + b * X.unit) : ℂ × ℝ) ∈ frontier B} = γ '' sphere 0 1 ∪ K'' := by
    intro b hb
    set Z := {x : ℂ | ((x, X.level + b * X.unit) : ℂ × ℝ) ∈ frontier B}
    refine ⟨Z ∩ Uᶜ, (isClosed_frontier.preimage (by fun_prop)).inter hU.isClosed_compl,
      disjoint_left.2 fun v hv hv' => hv.2 (hdiscU hv'), Set.ext fun v => ?_⟩
    have hmem : v ∈ U → (v ∈ Z ↔ v ∈ γ '' sphere 0 1) := fun hv => by
      rw [← hzero hv]
      simp only [Z, mem_ofPred_eq, mul_comm b]
      rw [show ((v, X.level + X.unit * b) : ℂ × ℝ) = X.point v b from rfl,
        hB.mem_frontier_iff (by rwa [relHeight_point]), point, X.slabFun_eq_planeFun (hoff hv),
        mul_eq_zero, or_iff_right X.side_ne_zero]
    by_cases hv : v ∈ U
    · simp [hmem hv, hv]
    · exact ⟨fun hZ => .inr ⟨hZ, hv⟩, fun hv' => hv'.elim (fun h => absurd (hsphU h) hv) (·.1)⟩
  set δ := min (1 / 100) ((h - 7 / 2) / 10)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  set h₁ := (7 / 2 + h) / 2 with hh₁
  obtain ⟨K₁, hK₁, hd₁, hsl₁⟩ := hsl (7 / 2) (by rw [abs_of_pos (by norm_num)]; exact hh)
  obtain ⟨c, κ, B₁, B₂, P, Q, hcA, hc, hσ, hσδ, ⟨-, hcs, -⟩, hs⟩ :=
    X.exists_cutAt hB.1 hst hAp hK₁ hd₁ hsl₁ hδ
  have hσh : c.scale / X.unit < (h - 7 / 2) / 10 := hσδ.trans_le (min_le_right _ _)
  rcases hB.core_subset_or (by linarith) hconn hc (by norm_num) hs with hP | hQ
  · refine ⟨_, c, κ, B₁, B₂, P, Q, 7 / 2 + c.scale / X.unit / 2, hcA, hc, by norm_num, hs, hP,
      hcs, by linarith, by linarith, fun w hw => lt_abs.2 (.inl ?_)⟩
    rw [hc.relHeight_map]
    nlinarith [hw.1]
  obtain ⟨K₂, hK₂, hd₂, hsl₂⟩ := hsl (-(7 / 2)) (by rw [abs_neg, abs_of_pos (by norm_num)]; exact
      hh)
  obtain ⟨c', κ', B₁', B₂', P', Q', hcA', hc', hσ', hσδ', ⟨-, hcs', -⟩, hs'⟩ :=
    X.exists_cutAt hB.1 hst hAm hK₂ hd₂ hsl₂ hδ
  have hσh' : c'.scale / X.unit < (h - 7 / 2) / 10 := hσδ'.trans_le (min_le_right _ _)
  have hflip : c'.flip.scale / X.unit = -(c'.scale / X.unit) := by simp [Cut.flip, neg_div]
  rcases hB.core_subset_or (by linarith) hconn hc' (by norm_num) hs' with hP' | hQ'
  swap
  · refine ⟨_, c'.flip, κ', B₂', B₁', Q', P', 7 / 2 + c'.scale / X.unit / 2, hcA'.flip, hc'.flip,
      by norm_num, hs'.flip, hQ', c'.flip_chart_image_sphere.trans hcs', by linarith, by linarith,
      fun w hw => lt_abs.2 (.inr ?_)⟩
    rw [hc'.flip.relHeight_map, hflip]
    nlinarith [hw.1]
  -- the core between both cuts would be on the tube
  exfalso
  set col : Set (ℂ × ℝ) := (fun q : ℂ × ℝ => X.point q.1 q.2) ''
    ((γ '' sphere 0 1) ×ˢ Icc (-h₁) h₁)
  set N : Set (ℂ × ℝ) := Prod.fst ⁻¹' U ∩ {p | |X.relHeight p| < h₁}
  have hN : IsOpen N := (hU.preimage continuous_fst).inter
    (isOpen_lt X.contDiff_relHeight.continuous.abs continuous_const)
  have hcol : IsCompact col := (((isCompact_sphere (0 : ℂ) 1).image γ.continuous).prod
    isCompact_Icc).image (by unfold point; fun_prop)
  have hmid : ∀ {d : Cut} {b : ℝ}, X.IsCutAt d b → |b| = 7 / 2 →
      |d.scale / X.unit| < (h - 7 / 2) / 10 → d.chart '' sphere 0 1 = γ '' sphere 0 1 →
      d.wall (Icc (-2) 2) ⊆ col := by
    intro d b hd hb hσd hds
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨((d.map w).1, X.relHeight (d.map w)), ⟨?_, abs_le.1 ?_⟩, X.point_relHeight (d.map w)⟩
    · rw [← hds]
      exact ⟨w.1, mem_sphere_zero_iff_norm.2 hw.1, rfl⟩
    · rw [hd.relHeight_map, hh₁]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, hb]
      nlinarith [abs_nonneg (d.scale / X.unit), abs_le.2 hw.2, abs_nonneg w.2]
  have hmidP : c.wall (Icc (-2) 2) ⊆ col :=
    hmid hc (by norm_num) (by rw [abs_of_pos hσ]; exact hσh) hcs
  have hmidQ : c'.wall (Icc (-2) 2) ⊆ col :=
    hmid hc' (by norm_num) (by rw [abs_of_pos hσ']; exact hσh') hcs'
  have hK : IsClosed (P ∪ col ∪ Q') :=
    (hs.isCompact_upper.isClosed.union hcol.isClosed).union hs'.isCompact_lower.isClosed
  have hR : IsClosed ((Q ∩ P') \ N) :=
    (hs.isCompact_lower.isClosed.inter hs'.isCompact_upper.isClosed).sdiff hN
  have hdisj : Disjoint (P ∪ col ∪ Q') ((Q ∩ P') \ N) := by
    rw [disjoint_left]
    rintro p ((hp | hp) | hp) ⟨⟨hpQ, hpP'⟩, hpN⟩
    · exact disjoint_left.1 hs.disjoint hp hpQ
    · obtain ⟨⟨v, t⟩, ⟨hv, ht⟩, rfl⟩ := hp
      have hvU := hsphU hv
      have h0 := (hzero hvU).2 hv
      have ht' : |t| = h₁ := (abs_le.2 ht).antisymm (not_lt.1 fun hlt =>
        hpN ⟨hvU, show |X.relHeight (X.point v t)| < h₁ by rwa [relHeight_point]⟩)
      rcases eq_or_eq_neg_of_abs_eq ht' with rfl | rfl
      · refine disjoint_left.1 hs.disjoint (hB.point_mem_upper hc hs (hcs.symm ▸ hv) (hoff hvU) h0
          ?_ ?_ ?_) hpQ
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [le_div_iff₀ hσ]; linarith
      · refine disjoint_left.1 hs'.disjoint hpP' (hB.point_mem_upper hc'.flip hs'.flip
          ((c'.flip_chart_image_sphere.trans hcs').symm ▸ hv) (hoff hvU) h0 ?_ ?_ ?_)
        · rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
        · rw [hflip, abs_of_nonpos (by linarith)]; linarith
        · rw [hflip, le_div_iff_of_neg (by linarith)]; linarith
    · exact disjoint_left.1 hs'.disjoint hpP' hp
  have hsub : frontier B ⊆ (P ∪ col ∪ Q') ∪ ((Q ∩ P') \ N) := by
    intro p hp
    rcases hs.frontier_eq.subset hp with (h' | h') | hpQ
    · exact .inl (.inl (.inl h'))
    · exact .inl (.inl (.inr (hmidP h')))
    rcases hs'.frontier_eq.subset hp with (hpP' | h') | h'
    · by_cases hpN : p ∈ N
      · refine .inl (.inl (.inr ⟨(p.1, X.relHeight p), ⟨(hzero hpN.1).1 ?_,
          abs_le.1 (le_of_lt hpN.2)⟩, X.point_relHeight p⟩))
        have := (hB.mem_frontier_iff (hpN.2.trans_le (by linarith))).1 hp
        rw [show X.slabFun (3 / 2) (-(3 / 2)) p = X.side * X.planeFun p.1 from
          X.slabFun_eq_planeFun (hoff hpN.1) _ _ p.2] at this
        exact (mul_eq_zero.1 this).resolve_left X.side_ne_zero
      · exact .inr ⟨⟨hpQ, hpP'⟩, hpN⟩
    · exact .inl (.inl (.inr (hmidQ h')))
    · exact .inl (.inr h')
  rcases Cut.subset_or_subset_of_isClosed hB.1.isConnected_frontier.isPreconnected hK hR hdisj
    hsub with hall | hall
  · have hcore : X.point (X.chart 0 0) (3 / 2) ∈ X.core := by
      refine X.mem_core_of_mem_box (i := 0) (by rw [relHeight_point]; norm_num) ?_
        ⟨0, by simp, rfl⟩
      rw [point, X.slabFun_chart _ _ 0 (by simp : ‖(0 : ℂ)‖ ≤ 2)]
      simp [relHeight, X.unit_ne_zero, saddleForm, saddleWeight_zero]
    refine disjoint_left.1 hdisj (hall (hB.core_subset (by linarith) hcore))
      ⟨⟨hQ hcore, hP' hcore⟩, fun hN' => hN'.1.2 hcore.2.2⟩
  · obtain ⟨p, hp⟩ : (c.wall (Icc (-2) 2)).Nonempty := ⟨_, (1, 0), ⟨by simp, by norm_num⟩, rfl⟩
    exact disjoint_left.1 hdisj (.inl (.inr (hmidP hp)))
      (hall (hs.frontier_eq ▸ .inl (.inr hp)))

end SaddlePair.IsSlabBall

end HandleCalculus.Gamma4

end
