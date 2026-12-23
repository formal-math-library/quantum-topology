/-
The children of a sheet and those of its cap in a filling.
-/
import Canon.Surgery.ZeroSurgery.Proofs.GenusBound

/-!
# The children of a cap fill those of the sheet

Let a sheet of a piece with one filled suture be capped straight in a filling.  Below some width
every child of the cap fills a child of the sheet.  Every child of the sheet is filled in this way:
in the handle the cut of the cap consists of discs in levels, bounded by circles in the cut of the
piece, so it does not join two components of that cut.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_isFilling_children`
* `FurtherTheorems.ZeroSurgery.exists_isFilling_children_of_isMovedSheet`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : N → M} {γ : ℝ → M} {P P' P₀ : Piece N} {Q : Piece M} {φ ψ : N → ℂ} {χ : M → ℂ} {δ ε : ℝ}

/-- Two children of one width that meet have the same sets. -/
theorem hasSameSets_of_meet {P'' : Piece N} (h : P.IsChildOfWidth φ δ P')
    (h' : P.IsChildOfWidth φ δ P'') {x : N} (hx : x ∈ P'.side) (hx' : x ∈ P''.side) :
    P'.HasSameSets P'' := by
  have hs : P''.side = P'.side := by
    obtain ⟨a, -, ha⟩ := h.2.1
    obtain ⟨b, -, hb⟩ := h'.2.1
    rw [ha] at hx ⊢
    rw [hb] at hx' ⊢
    rw [connectedComponentIn_eq hx, connectedComponentIn_eq hx']
  have he : P''.edge = P'.edge := by rw [h.edge_eq, h'.edge_eq, hs]
  have hu : P''.sutures = P'.sutures := by rw [h.sutures_eq, h'.sutures_eq, he]
  refine ⟨hs, by rw [h.rPlus_eq, h'.rPlus_eq, he], by rw [h.rMinus_eq, h'.rMinus_eq, he],
    Set.ext fun y => ?_⟩
  by_cases hy : y ∈ P'.sutures
  · rw [h.2.2.2.2 y hy, h'.2.2.2.2 y (hu.ge hy)]
  · exact iff_of_false (fun h => hy (hu.le (P''.filled_subset h))) fun h => hy (P'.filled_subset h)

/-- The gauge of the sheet at a level of a handle. -/
private def angleGauge (θ : ℝ → ℝ) (t : ℝ) : ℝ := Complex.normSq ((Circle.exp (θ t) : ℂ) - 1)

/-- The radius at which the cut of the piece begins at a level. -/
private def cutRadius (δ : ℝ) (θ : ℝ → ℝ) (t : ℝ) : ℝ := √(1 + δ / angleGauge θ t)

private theorem expNegInvGlue_le_one (x : ℝ) : expNegInvGlue x ≤ 1 := by
  rw [expNegInvGlue]
  split_ifs with h
  · exact zero_le_one
  · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 h).le))

/-- Where the cut of the cap is larger than that of the piece, the level is away from the sheet and
between the ends of the profile. -/
private theorem gauge_of_mem {τ θ : ℝ → ℝ} (hθ : IsStraightAngle θ) (hδ : 0 < δ)
    (h₁ : δ ≤ angleGauge θ (-(1 / 2))) (h₂ : δ ≤ angleGauge θ (1 / 2)) {p : ℂ × ℝ}
    (hle : δ ≤ angleGauge θ p.2 * cappedHeight τ p)
    (hlt : angleGauge θ p.2 * (‖p.1‖ ^ 2 - 1) < δ) :
    δ ≤ 15 * angleGauge θ p.2 ∧ ¬ (1 ≤ |p.2| ∧ τ p.2 = 0) := by
  have hG : 0 ≤ angleGauge θ p.2 := Complex.normSq_nonneg _
  have hno : ¬ (2 ≤ ‖p.1‖ ∨ 1 ≤ |p.2| ∧ τ p.2 = 0) := fun h =>
    absurd (cappedHeight_eq_sq_sub_one h ▸ hle) (not_le.2 hlt)
  obtain ⟨h2, h0⟩ := not_or.1 hno
  refine ⟨?_, h0⟩
  rcases le_or_gt p.2 (-(1 / 2)) with h | h
  · rw [angleGauge, ← hθ.eq_of_le _ h] at h₁
    exact h₁.trans (by rw [angleGauge] at hG ⊢; linarith)
  rcases le_or_gt (1 / 2) p.2 with h' | h'
  · rw [angleGauge, ← hθ.eq_of_ge _ h'] at h₂
    exact h₂.trans (by rw [angleGauge] at hG ⊢; linarith)
  have hz : Real.smoothTransition ((p.2 ^ 2 - 9 / 25) * 8) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by nlinarith)
  have hc : cappedHeight τ p ≤ 15 := by
    rw [cappedHeight, hz, capGain]
    have := expNegInvGlue_le_one (4 - ‖p.1‖ ^ 2)
    have := norm_nonneg p.1
    nlinarith [not_le.1 h2]
  exact hle.trans (by nlinarith)

/-- The cut of the cap does not join different parts of the cut of the piece. -/
private theorem exists_separation [T2Space M] (h : IsStraightCap ι γ P φ Q χ)
    (hf : IsConnected P.filled) :
    ∃ η > (0 : ℝ), ∀ δ ∈ Ioc 0 η,
      (∀ y, 0 ≤ P.cutHeight φ δ y → 0 ≤ Q.cutHeight χ δ (ι y)) ∧
      ∀ A B : Set N, IsCompact A → IsCompact B → Disjoint A B →
        {y | 0 ≤ P.cutHeight φ δ y} = A ∪ B → ∃ A' B' : Set M, IsClosed A' ∧ IsClosed B' ∧
          Disjoint A' B' ∧ {y | 0 ≤ Q.cutHeight χ δ y} ⊆ A' ∪ B' ∧ ι '' A ⊆ A' ∧ ι '' B ⊆ B' := by
  obtain ⟨e, τ, θ, C, -, hch, hconst, -, hcover, hout, -⟩ := h.exists_charts
  obtain ⟨U, -, hPU, hιo, hιs, -⟩ := h.isFilling.exists_nhds
  have hinj : InjOn ι P.side := (injOn_iff_injective.2 hιo.injective).mono hPU
  have hcont : ContinuousOn ι P.side := hιs.continuousOn.mono hPU
  obtain ⟨x₀, hx₀⟩ := hf.nonempty
  obtain ⟨hhc, hθ, hes, heo, -, hspec⟩ := hch x₀ hx₀
  have hone : ∀ x ∈ P.filled, e x = e x₀ := fun x hx => (hconst x₀ hx₀ x
    (by rwa [hf.isPreconnected.connectedComponentIn hx₀])).1
  replace hcover : ∀ y ∈ Q.side, y ∉ ι '' P.side → y ∈ e x₀ '' wideBox := fun y hy hyP => by
    obtain ⟨x, hx, hxy⟩ := hcover y ⟨hy, hyP⟩
    rwa [hone x hx] at hxy
  replace hout : ∀ y ∈ P.side, ι y ∉ e x₀ '' wideBox → Q.height (ι y) = P.height y :=
    fun y hy hyW => (hout y hy fun x hx => by rwa [hone x hx]).1
  set E := e x₀
  set T := τ x₀
  set ϑ := θ x₀
  have hEi : InjOn E wideBox := injOn_iff_injective.2 heo.injective
  have hEc : ContinuousOn E wideBox := hes.continuousOn
  have hGc : Continuous (angleGauge ϑ) := Complex.continuous_normSq.comp
    ((continuous_subtype_val.comp (Circle.exp.continuous.comp
      hθ.contDiff.continuous)).sub continuous_const)
  have hG₀ : ∀ t, Circle.exp (ϑ t) ≠ 1 → 0 < angleGauge ϑ t := fun t ht =>
    Complex.normSq_pos.2 fun h0 => ht (Circle.ext (by simpa [sub_eq_zero] using h0))
  obtain ⟨a, ha, b, hb, hab⟩ := hhc.isHandleProfile.exists_ends
  refine ⟨min (angleGauge ϑ (-(1 / 2))) (angleGauge ϑ (1 / 2)),
    lt_min (hG₀ _ hθ.ne_one.1) (hG₀ _ hθ.ne_one.2.2), fun δ hδ => ?_⟩
  have hδ0 : 0 < δ := hδ.1
  have hX : {y | 0 ≤ P.cutHeight φ δ y} ⊆ P.side := fun y hy =>
    le_of_lt (show 0 < P.height y from (P.cutHeight_nonneg_subset hδ0 hy).1)
  have hgauge : ∀ y ∈ P.side, Piece.cutGauge χ (ι y) = Piece.cutGauge φ y := fun y hy => by
    rw [Piece.cutGauge, Piece.cutGauge, h.apply_image y hy]
  -- the cuts on the chart
  have hcutQ : ∀ p ∈ wideBox, Q.cutHeight χ δ (E p) =
      angleGauge ϑ p.2 * cappedHeight T p - δ := fun p hp => by
    obtain ⟨-, h1, -, h2, -⟩ := hspec p hp
    rw [Piece.cutHeight, Piece.cutGauge, h1, h2, angleGauge]
  have hcutP : ∀ p ∈ wideBox, ∀ y ∈ P.side, ι y = E p → 1 ≤ ‖p.1‖ ∧ P.cutHeight φ δ y =
      angleGauge ϑ p.2 * (‖p.1‖ ^ 2 - 1) - δ := fun p hp y hy hyp => by
    obtain ⟨h0, -, -, h2, h3⟩ := hspec p hp
    refine ⟨h0.1 ⟨y, hy, hyp⟩, ?_⟩
    rw [Piece.cutHeight, ← hgauge y hy, Piece.cutGauge, hyp, h2, (h3 y hy hyp).1, angleGauge]
  have hincl : ∀ y, 0 ≤ P.cutHeight φ δ y → 0 ≤ Q.cutHeight χ δ (ι y) := fun y hy => by
    have hys := hX hy
    by_cases hyW : ι y ∈ E '' wideBox
    · obtain ⟨p, hp, hpy⟩ := hyW
      rw [← hpy, hcutQ p hp]
      rw [(hcutP p hp y hys hpy.symm).2] at hy
      have := mul_le_mul_of_nonneg_left (sub_one_le_cappedHeight hhc.isHandleProfile hp.2)
        (show 0 ≤ angleGauge ϑ p.2 from Complex.normSq_nonneg _)
      linarith
    · rwa [Piece.cutHeight, hgauge y hys, hout y hys hyW]
  refine ⟨hincl, fun A B hA hB hAB hAB' => ?_⟩
  have hAX : A ⊆ {y | 0 ≤ P.cutHeight φ δ y} := hAB' ▸ subset_union_left
  have hBX : B ⊆ {y | 0 ≤ P.cutHeight φ δ y} := hAB' ▸ subset_union_right
  have himg : ∀ S ⊆ {y | 0 ≤ P.cutHeight φ δ y}, IsCompact S → IsClosed (ι '' S) :=
    fun S hS hSc => (hSc.image_of_continuousOn (hcont.mono (hS.trans hX))).isClosed
  have hdisj : Disjoint (ι '' A) (ι '' B) := disjoint_left.2 fun _ ⟨y, hy, hyw⟩ ⟨z, hz, hzw⟩ =>
    disjoint_left.1 hAB hy (hinj (hX (hBX hz)) (hX (hAX hy)) (hzw.trans hyw.symm) ▸ hz)
  -- the levels in question and the circles there
  set L : Set ℝ := {t | t ∈ Icc a b ∧ δ ≤ 15 * angleGauge ϑ t}
  have hL2 : ∀ t ∈ L, t ∈ Ioo (-2 : ℝ) 2 := fun t ht =>
    ⟨ha.1.trans_le ht.1.1, ht.1.2.trans_lt hb.2⟩
  have hLG : ∀ t ∈ L, 0 < angleGauge ϑ t := fun t ht => by linarith [ht.2]
  have hR : ∀ t ∈ L, 1 ≤ cutRadius δ ϑ t ∧ cutRadius δ ϑ t ≤ 4 ∧
      angleGauge ϑ t * (cutRadius δ ϑ t ^ 2 - 1) = δ := fun t ht => by
    have hg := hLG t ht
    have h0 : 0 ≤ δ / angleGauge ϑ t := by positivity
    refine ⟨Real.one_le_sqrt.2 (by linarith), (Real.sqrt_le_left (by norm_num)).2 ?_, ?_⟩
    · have := (div_le_iff₀ hg).2 ht.2
      linarith
    · rw [cutRadius, Real.sq_sqrt (by positivity), add_sub_cancel_left, mul_div_cancel₀ _ hg.ne']
  have hcircle : ∀ t ∈ L, ∀ z : ℂ, ‖z‖ = cutRadius δ ϑ t →
      E (z, t) ∈ ι '' {y | 0 ≤ P.cutHeight φ δ y} := fun t ht z hz => by
    have hp : (z, t) ∈ wideBox :=
      ⟨mem_ball_zero_iff.2 (by linarith [(hR t ht).2.1]), hL2 t ht⟩
    obtain ⟨y, hy, hyp⟩ := (hspec _ hp).1.2 (hz.ge.trans' (hR t ht).1)
    refine ⟨y, ?_, hyp⟩
    show 0 ≤ P.cutHeight φ δ y
    rw [(hcutP _ hp y hy hyp).2, show ‖((z, t) : ℂ × ℝ).1‖ = cutRadius δ ϑ t from hz,
      (hR t ht).2.2, sub_self]
  have hside : ∀ S S' : Set N, S = A ∧ S' = B ∨ S = B ∧ S' = A → ∀ t ∈ L, ∀ z w : ℂ,
      ‖z‖ = cutRadius δ ϑ t → ‖w‖ = cutRadius δ ϑ t → E (z, t) ∈ ι '' S → E (w, t) ∈ ι '' S := by
    intro S S' hS t ht z w hz hw hzS
    have hcc : IsPreconnected (E '' (sphere (0 : ℂ) (cutRadius δ ϑ t) ×ˢ {t})) :=
      ((isPreconnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0 _).prod
        isPreconnected_singleton).image _ (hEc.mono fun p hp => ⟨mem_ball_zero_iff.2 (by
          linarith [(hR t ht).2.1, mem_sphere_zero_iff_norm.1 hp.1]),
            (show p.2 = t from hp.2) ▸ hL2 t ht⟩)
    have hsub : E '' (sphere (0 : ℂ) (cutRadius δ ϑ t) ×ˢ {t}) ⊆ ι '' A ∪ ι '' B := by
      rintro _ ⟨⟨u, s⟩, ⟨hu, rfl : s = t⟩, rfl⟩
      rw [← image_union, ← hAB']
      exact hcircle s ht u (mem_sphere_zero_iff_norm.1 hu)
    have hzm : E (z, t) ∈ E '' (sphere (0 : ℂ) (cutRadius δ ϑ t) ×ˢ {t}) :=
      ⟨(z, t), ⟨mem_sphere_zero_iff_norm.2 hz, rfl⟩, rfl⟩
    have hwm : E (w, t) ∈ E '' (sphere (0 : ℂ) (cutRadius δ ϑ t) ×ˢ {t}) :=
      ⟨(w, t), ⟨mem_sphere_zero_iff_norm.2 hw, rfl⟩, rfl⟩
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hcc _ _ (himg A hAX hA) (himg B hBX hB)
      hsub (by rw [hdisj.inter_eq, inter_empty]) with hs | hs <;>
      rcases hS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hs hwm
    · exact (disjoint_left.1 hdisj (hs hzm) hzS).elim
    · exact (disjoint_left.1 hdisj hzS (hs hzm)).elim
    · exact hs hwm
  -- the discs bounded by the circles in a part
  let D : Set N → Set (ℂ × ℝ) := fun S =>
    {p | p.2 ∈ L ∧ ‖p.1‖ ≤ cutRadius δ ϑ p.2 ∧ E ((cutRadius δ ϑ p.2 : ℂ), p.2) ∈ ι '' S}
  have hDbox : ∀ S, D S ⊆ wideBox := fun S p hp =>
    ⟨mem_ball_zero_iff.2 (by linarith [(hR _ hp.1).2.1, hp.2.1]), hL2 _ hp.1⟩
  have hnorm : ∀ t, ‖(cutRadius δ ϑ t : ℂ)‖ = cutRadius δ ϑ t := fun t =>
    (Complex.norm_real _).trans (Real.norm_of_nonneg (Real.sqrt_nonneg _))
  have hLc : IsClosed L := isClosed_Icc.inter
    (isClosed_le continuous_const (continuous_const.mul hGc))
  have hRc : ContinuousOn (cutRadius δ ϑ) L := (continuousOn_const.add
    (continuousOn_const.div hGc.continuousOn fun t ht => (hLG t ht).ne')).sqrt
  have hDc : ∀ S ⊆ {y | 0 ≤ P.cutHeight φ δ y}, IsCompact S → IsClosed (E '' D S) := by
    intro S hS hSc
    refine (IsCompact.image_of_continuousOn ?_ (hEc.mono (hDbox S))).isClosed
    have hK : IsCompact (closedBall (0 : ℂ) 4 ×ˢ L) := (isCompact_closedBall _ _).prod
      (isCompact_Icc.of_isClosed_subset hLc fun t ht => ht.1)
    have hR' : ContinuousOn (fun p : ℂ × ℝ => cutRadius δ ϑ p.2) (closedBall (0 : ℂ) 4 ×ˢ L) :=
      hRc.comp continuousOn_snd fun p hp => hp.2
    have h1 : IsClosed (closedBall (0 : ℂ) 4 ×ˢ L ∩ (fun p : ℂ × ℝ =>
        cutRadius δ ϑ p.2 - ‖p.1‖) ⁻¹' Ici 0) :=
      (hR'.sub continuousOn_fst.norm).preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici
    have h2 : IsClosed (closedBall (0 : ℂ) 4 ×ˢ L ∩ (fun p : ℂ × ℝ =>
        E ((cutRadius δ ϑ p.2 : ℂ), p.2)) ⁻¹' (ι '' S)) := by
      refine (hEc.comp ((Complex.continuous_ofReal.comp_continuousOn hR').prodMk continuousOn_snd)
        fun p hp => ?_).preimage_isClosed_of_isClosed hK.isClosed (himg S hS hSc)
      exact ⟨mem_ball_zero_iff.2 ((hnorm _).trans_lt (by linarith [(hR _ hp.2).2.1])), hL2 _ hp.2⟩
    refine hK.of_isClosed_subset (?_ : IsClosed (D S)) fun p hp =>
      ⟨mem_closedBall_zero_iff.2 (hp.2.1.trans (hR _ hp.1).2.1), hp.1⟩
    convert h1.inter h2 using 1
    ext p
    constructor
    · intro hp
      have hb : p ∈ closedBall (0 : ℂ) 4 ×ˢ L :=
        ⟨mem_closedBall_zero_iff.2 (hp.2.1.trans (hR _ hp.1).2.1), hp.1⟩
      exact ⟨⟨hb, sub_nonneg.2 hp.2.1⟩, hb, hp.2.2⟩
    · exact fun hp => ⟨hp.1.1.2, sub_nonneg.1 hp.1.2, hp.2.2⟩
  have hmeet : ∀ S S' : Set N, S = A ∧ S' = B ∨ S = B ∧ S' = A →
      Disjoint (ι '' S) (E '' D S') := by
    intro S S' hS
    have hSX : S ⊆ {y | 0 ≤ P.cutHeight φ δ y} := by
      rcases hS with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
    have hSS : Disjoint (ι '' S) (ι '' S') := by
      rcases hS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hdisj, hdisj.symm]
    refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨p, hp, hpy⟩
    have hpb := hDbox S' hp
    obtain ⟨-, hc⟩ := hcutP p hpb y (hX (hSX hy)) hpy.symm
    have h0 : 0 ≤ P.cutHeight φ δ y := hSX hy
    rw [hc] at h0
    have hRp := hR _ hp.1
    have hn : ‖p.1‖ = cutRadius δ ϑ p.2 := by
      refine le_antisymm hp.2.1 ?_
      by_contra! hlt
      have := mul_lt_mul_of_pos_left (show ‖p.1‖ ^ 2 - 1 < cutRadius δ ϑ p.2 ^ 2 - 1 by
        nlinarith [norm_nonneg p.1]) (hLG _ hp.1)
      linarith [hRp.2.2]
    exact disjoint_left.1 hSS (mem_image_of_mem ι hy) (hpy ▸ hside S' S (by tauto) p.2 hp.1 _ _
      (hnorm _) hn hp.2.2)
  refine ⟨ι '' A ∪ E '' D A, ι '' B ∪ E '' D B, (himg A hAX hA).union (hDc A hAX hA),
    (himg B hBX hB).union (hDc B hBX hB), ?_, fun w hw => ?_, subset_union_left, subset_union_left⟩
  · refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨hdisj, hmeet A B (.inl ⟨rfl, rfl⟩)⟩,
      disjoint_union_right.2 ⟨(hmeet B A (.inr ⟨rfl, rfl⟩)).symm, disjoint_left.2 ?_⟩⟩
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    obtain rfl := hEi (hDbox B hq) (hDbox A hp) hqp
    exact disjoint_left.1 hdisj hp.2.2 hq.2.2
  · by_cases hwX : w ∈ ι '' {y | 0 ≤ P.cutHeight φ δ y}
    · rw [hAB', image_union] at hwX
      exact hwX.imp .inl .inl
    have hwW : w ∈ E '' wideBox := by
      by_contra hno
      have hwQ : w ∈ Q.side := le_of_lt
        (show 0 < Q.height w from (Q.cutHeight_nonneg_subset hδ0 hw).1)
      obtain ⟨y, hy, rfl⟩ := not_not.1 fun h => hno (hcover w hwQ h)
      refine hwX ⟨y, ?_, rfl⟩
      have hw' : 0 ≤ Q.cutHeight χ δ (ι y) := hw
      rwa [Piece.cutHeight, hgauge y hy, hout y hy hno] at hw'
    obtain ⟨p, hp, rfl⟩ := hwW
    have hw' : 0 ≤ Q.cutHeight χ δ (E p) := hw
    rw [hcutQ p hp] at hw'
    have hlt : angleGauge ϑ p.2 * (‖p.1‖ ^ 2 - 1) < δ := by
      by_contra! hle
      have h1 : 1 ≤ ‖p.1‖ := by
        by_contra! h1
        have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ angleGauge ϑ p.2 from
          Complex.normSq_nonneg _) (show ‖p.1‖ ^ 2 - 1 ≤ 0 by nlinarith [norm_nonneg p.1])
        linarith
      obtain ⟨y, hy, hyp⟩ := (hspec p hp).1.2 h1
      refine hwX ⟨y, ?_, hyp⟩
      show 0 ≤ P.cutHeight φ δ y
      rw [(hcutP p hp y hy hyp).2]
      linarith
    obtain ⟨h15, hend⟩ := gauge_of_mem hθ hδ0 (hδ.2.trans (min_le_left _ _))
      (hδ.2.trans (min_le_right _ _)) (by linarith) hlt
    have hpL : p.2 ∈ L := by
      refine ⟨⟨?_, ?_⟩, h15⟩
      · by_contra! h
        exact hend ⟨le_abs.2 (.inr (by linarith [ha.2])), (hab _ hp.2).2 (.inl h.le)⟩
      · by_contra! h
        exact hend ⟨le_abs.2 (.inl (by linarith [hb.1])), (hab _ hp.2).2 (.inr h.le)⟩
    have hpR : ‖p.1‖ ≤ cutRadius δ ϑ p.2 := by
      by_contra! h
      have := mul_lt_mul_of_pos_left (show cutRadius δ ϑ p.2 ^ 2 - 1 < ‖p.1‖ ^ 2 - 1 by
        nlinarith [(hR _ hpL).1]) (hLG _ hpL)
      linarith [(hR _ hpL).2.2]
    have hc := hcircle _ hpL _ (hnorm _)
    rw [hAB', image_union] at hc
    exact hc.imp (fun h => .inr ⟨p, ⟨hpL, hpR, h⟩, rfl⟩) fun h => .inr ⟨p, ⟨hpL, hpR, h⟩, rfl⟩

variable [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] [T2Space M] [SigmaCompactSpace M]
  [IsManifold (𝓡 3) ∞ M]

/-- **The children of a straight cap** over a piece with one filled suture fill, below some width,
the children of the sheet, by the same map and loop, and each child of the sheet is filled. -/
theorem exists_isFilling_children (hcap : IsStraightCap ι γ P φ Q χ) (hf : IsConnected P.filled) :
    ∃ ε, P.IsAdmissibleWidth φ ε ∧ Q.IsAdmissibleWidth χ ε ∧ ∀ δ ∈ Ioc 0 ε,
      (∀ Q', Q.IsChildOfWidth χ δ Q' → ∃ P' : Piece N,
        P.IsChildOfWidth φ δ P' ∧ IsFilling ι γ P' Q') ∧
      ∀ P', P.IsChildOfWidth φ δ P' → ∃ Q' : Piece M,
        Q.IsChildOfWidth χ δ Q' ∧ IsFilling ι γ P' Q' := by
  obtain ⟨ε₁, hε₁, hch⟩ := hcap.exists_children
  obtain ⟨η, hη, hsep⟩ := exists_separation hcap hf
  obtain ⟨ε, hε, hP⟩ := hcap.isSheet_piece.exists_isAdmissibleWidth (lt_min hη hε₁.1)
  have hε' : ε ≤ ε₁ := hε.trans (min_le_right _ _)
  refine ⟨ε, hP, hε₁.mono ⟨hP.1, hε'⟩, fun δ hδ => ⟨hch δ ⟨hδ.1, hδ.2.trans hε'⟩,
    fun P' hP' => ?_⟩⟩
  have hδP := hP.mono hδ
  obtain ⟨hincl, hsep⟩ := hsep δ ⟨hδ.1, hδ.2.trans (hε.trans (min_le_left _ _))⟩
  set X := {y | 0 ≤ P.cutHeight φ δ y}
  obtain ⟨y₀, hy₀, hside⟩ := hP'.2.1
  have hXc : Chartwise.IsCompactSide (P.cutHeight φ δ) := (hδP.2 δ ⟨hδ.1, le_rfl⟩).1
  -- the component and the rest
  obtain ⟨O, hO, hOA⟩ : ∃ O : Set N, IsOpen O ∧ X ∩ O = P'.side := by
    have := hXc.locallyPathConnectedSpace
    obtain ⟨O, hO, hOc⟩ := isOpen_induced_iff.1
      (isOpen_connectedComponent (x := (⟨y₀, hy₀⟩ : X)))
    refine ⟨O, hO, ?_⟩
    rw [hside, connectedComponentIn_eq_image hy₀, ← hOc, Subtype.image_preimage_coe]
  obtain ⟨A', B', hA', hB', hdisj, hcov, hAA, hBB⟩ := hsep P'.side (X \ O) P'.isCompact_side
    (hXc.isCompact.diff hO) (hOA ▸ disjoint_sdiff_right.mono_left inter_subset_right)
    (by rw [← hOA, inter_union_sdiff])
  have hy₀Q : ι y₀ ∈ {y | 0 ≤ Q.cutHeight χ δ y} := hincl y₀ hy₀
  obtain ⟨Q', hQ', hQs⟩ := hcap.isSheet.exists_isChildOfWidth
    (hε₁.mono ⟨hδ.1, hδ.2.trans hε'⟩) (show 0 ≤ Q.cutHeight χ δ (ι y₀) from hy₀Q)
  obtain ⟨P'', hP'', hfill⟩ := hch δ ⟨hδ.1, hδ.2.trans hε'⟩ Q' hQ'
  have hsub : Q'.side ⊆ A' := by
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 Q'.isConnected.isPreconnected A' B' hA'
      hB' (fun y hy => hcov (hQ'.cutHeight_nonneg hy))
      (by rw [hdisj.inter_eq, inter_empty])).resolve_right fun h => ?_
    exact disjoint_left.1 hdisj (hAA (mem_image_of_mem ι (hside ▸ mem_connectedComponentIn hy₀)))
      (h (hQs.ge (mem_connectedComponentIn hy₀Q)))
  obtain ⟨y, hy⟩ := P''.isConnected.nonempty
  have hyX : y ∈ X := hP''.cutHeight_nonneg hy
  have hyP : y ∈ P'.side := by
    by_contra hno
    exact disjoint_left.1 hdisj (hsub (hfill.subset (mem_image_of_mem ι hy)))
      (hBB (mem_image_of_mem ι ⟨hyX, fun h => hno (hOA.le ⟨hyX, h⟩)⟩))
  exact ⟨Q', hQ', hfill.hasSameSets (hasSameSets_of_meet hP'' hP' hy hyP)⟩

/-- The children of a straight cap of a moved sheet fill the children of the first sheet, whatever
the width there, and each of these is filled. -/
theorem exists_isFilling_children_of_isMovedSheet (hcap : IsStraightCap ι γ P φ Q χ)
    (hf : IsConnected P.filled) (hmv : P₀.IsMovedSheet ψ P φ) (hmv' : P.IsMovedSheet φ P₀ ψ)
    (hε : P₀.IsAdmissibleWidth ψ ε) :
    ∃ ε₁, Q.IsAdmissibleWidth χ ε₁ ∧ ∀ δ ∈ Ioc 0 ε₁,
      (∀ Q', Q.IsChildOfWidth χ δ Q' → ∃ (P' : Piece N) (ι' : N → M),
        P₀.IsChildOfWidth ψ ε P' ∧ IsFilling ι' γ P' Q') ∧
      ∀ P', P₀.IsChildOfWidth ψ ε P' → ∃ (Q' : Piece M) (ι' : N → M),
        Q.IsChildOfWidth χ δ Q' ∧ IsFilling ι' γ P' Q' := by
  obtain ⟨ε₁, hP, hQ, hch⟩ := exists_isFilling_children hcap hf
  refine ⟨ε₁, hQ, fun δ hδ => ⟨fun Q' hQ' => ?_, fun P' hP' => ?_⟩⟩
  · obtain ⟨P'', hP'', hfill⟩ := (hch δ hδ).1 Q' hQ'
    obtain ⟨d, P', hP', hs⟩ := hmv.exists_child P'' ⟨δ, hP''⟩ ε hε
    exact ⟨P', ι ∘ d, hP', (hfill.comap d).hasSameSets hs⟩
  · obtain ⟨d, R, hR, hs⟩ := hmv'.exists_child P' ⟨ε, hP'⟩ δ (hP.mono hδ)
    obtain ⟨Q', hQ', hfill⟩ := (hch δ hδ).2 R hR
    have := (hfill.hasSameSets hs.symm).comap d.symm
    rw [Piece.comap_comap_symm] at this
    exact ⟨Q', ι ∘ d.symm, hQ', this⟩

end FurtherTheorems.ZeroSurgery

end
