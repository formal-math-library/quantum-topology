/-
The lower circle of a pair made round about two marked points.
-/
import Canon.Lemmas.FloerAnalysis.BP.FingerSlide
import Canon.Lemmas.FloerAnalysis.BP.FrameRight
import Canon.Lemmas.FloerAnalysis.BP.RoundFrame
import Canon.Lemmas.FloerAnalysis.BP.SlideClearing
import Canon.Lemmas.FloerAnalysis.BP.SqueezedSegment
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BP.Proofs.LowerExchange

/-!
# The lower circle of the pair

In a split frame a lower circle between two pieces is exchanged for a thin ellipse about the two
left points of the segment.  The lower circles that cross the rest of the segment are slid over
the ellipse, and a thinner ellipse then leaves a disc about the segment free of all other lower
circles.

## Main results

* `FloerAnalysis.BP.exists_adjacent_circle`: a circle between two pieces.
* `FloerAnalysis.BP.IsSplitFrame.exists_squeezed_exchange`: the exchange for an ellipse.
* `FloerAnalysis.BP.IsSplitFrame.exists_halfRoundFrame`: the half round frame.
-/

open Set Filter Topology Relation Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.BP

open _root_.FloerAnalysis _root_.FloerAnalysis.BP
open FurtherProofs.RationalSurgery

variable {D : PointedDiagram} {Z : Set D.Surface} {i : Fin D.d} {u v : D.Surface} {m : Fin D.k}
  {Φ : ℂ → D.Surface} {O : Set ℂ}

/-- With two basepoints some lower circle lies between the piece of a given one and another. -/
theorem exists_adjacent_circle (D : PointedDiagram) (hk : 2 ≤ D.k) (m : Fin D.k) :
    ∃ (l : Fin D.d) (x : D.Surface) (m' : Fin D.k), m ≠ m' ∧ x ∈ range (D.lower l) ∧
      x ∈ closure (connectedComponentIn (⋃ l, range (D.lower l))ᶜ (D.w m)) ∧
      x ∈ closure (connectedComponentIn (⋃ l, range (D.lower l))ᶜ (D.w m')) := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set U : Set D.Surface := (⋃ l, range (D.lower l))ᶜ with hU
  set C : Fin D.k → Set D.Surface := fun l => connectedComponentIn U (D.w l)
  have hUo : IsOpen U := (isClosed_iUnion_of_finite fun l =>
    (isCompact_range (D.lower_isSmoothEmbedding l).isEmbedding.continuous).isClosed).isOpen_compl
  have hdense : closure U = univ :=
    (dense_compl_iUnion_range D.isCurveFamily_lower).closure_eq
  have hwU : ∀ l, D.w l ∈ U := fun l h => D.w_notMem l (Or.inl h)
  have hdisj : ∀ l l', l ≠ l' → ∀ y ∈ C l, y ∉ C l' := fun l l' hll y hy hy' => hll <|
    (D.lower_component y (connectedComponentIn_subset _ _ hy)).unique
      (connectedComponentIn_eq hy ▸ mem_connectedComponentIn (hwU l))
      (connectedComponentIn_eq hy' ▸ mem_connectedComponentIn (hwU l'))
  have hcov : closure (C m) ∪ (⋃ l ∈ ({m}ᶜ : Set (Fin D.k)), closure (C l)) = univ := by
    have hsub : U ⊆ ⋃ l, C l := fun y hy => by
      obtain ⟨l, hl, -⟩ := D.lower_component y hy
      refine mem_iUnion.2 ⟨l, ?_⟩
      show y ∈ connectedComponentIn U (D.w l)
      rw [← connectedComponentIn_eq hl]
      exact mem_connectedComponentIn hy
    have h := closure_mono hsub
    rw [hdense, closure_iUnion_of_finite] at h
    refine eq_univ_of_univ_subset (h.trans fun y hy => ?_)
    obtain ⟨l, hl⟩ := mem_iUnion.1 hy
    rcases eq_or_ne l m with rfl | hlm
    exacts [Or.inl hl, Or.inr (mem_iUnion₂.2 ⟨l, hlm, hl⟩)]
  obtain ⟨x, -, hxm, hx'⟩ : (univ ∩ (closure (C m) ∩
      ⋃ l ∈ ({m}ᶜ : Set (Fin D.k)), closure (C l))).Nonempty := by
    obtain ⟨m', hm'⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) m
    refine (isPreconnected_closed_iff.1 isPreconnected_univ _ _ isClosed_closure
      (Finite.isClosed_biUnion (Set.toFinite _) fun l _ => isClosed_closure) hcov.ge ⟨D.w m,
        mem_univ _, subset_closure (mem_connectedComponentIn (hwU m))⟩ ⟨D.w m', mem_univ _,
        mem_iUnion₂.2 ⟨m', hm', subset_closure (mem_connectedComponentIn (hwU m'))⟩⟩)
  obtain ⟨m', hm', hxm'⟩ := mem_iUnion₂.1 hx'
  -- the point lies in no piece
  have hno : ∀ l, x ∉ C l := fun l hl => by
    have hopen : IsOpen (C l) := hUo.connectedComponentIn
    obtain ⟨y, hy, hym⟩ := mem_closure_iff_nhds.1 hxm _ (hopen.mem_nhds hl)
    obtain ⟨y', hy', hym'⟩ := mem_closure_iff_nhds.1 hxm' _ (hopen.mem_nhds hl)
    rcases eq_or_ne l m with rfl | hlm
    · exact hdisj l m' (Ne.symm hm') y' hy' hym'
    · exact hdisj l m hlm y hy hym
  have hxU : x ∉ U := fun hxU => by
    obtain ⟨l, hl, -⟩ := D.lower_component x hxU
    refine hno l ?_
    show x ∈ connectedComponentIn U (D.w l)
    rw [← connectedComponentIn_eq hl]
    exact mem_connectedComponentIn hxU
  obtain ⟨l, hl⟩ := mem_iUnion.1 (not_not.1 hxU)
  exact ⟨l, x, m', Ne.symm hm', hl, hxm, hxm'⟩

/-- The segment of a split frame has a thin rectangle which meets the upper circles only in the
vertical line at `-1 / 2`, on the circle `i`, and shows no marked point but the three. -/
theorem IsSplitFrame.exists_rect (h : IsSplitFrame D Z i u (D.w m) v Φ O)
    (hZ : IsFurtherPoints D Z) :
    ∃ δ > 0, ∀ z : ℂ, |z.re| ≤ 1 + δ → |z.im| ≤ δ → z ∈ O ∧
      (Φ z ∈ ⋃ l, range (D.upper l) → z.re = -(1 / 2) ∧ Φ z ∈ range (D.upper i)) ∧
      (Φ z ∈ range D.w ∪ Z → z = -1 ∨ z = 0 ∨ z = 1) := by
  obtain ⟨δ₁, hδ₁, ht₁⟩ := h.isDisc.exists_vertical_tube (by norm_num) h.mem
    (fun l => (isCompact_range (D.upper_isSmoothEmbedding l).isEmbedding.continuous).isClosed)
    D.upper_disjoint h.upper_eq (i := i) (by simpa using h.cross)
  obtain ⟨δ₂, hδ₂, ht₂⟩ := h.isDisc.exists_tube (a := -1) (b := 1) (by norm_num) h.mem
    (C := range D.w ∪ Z) (p := fun z => z = -1 ∨ z = 0 ∨ z = 1) fun x hx => by
      have hc :=
        h.isDisc.contMDiffOn.continuousOn.continuousAt (h.isDisc.isOpen.mem_nhds (h.mem x hx))
      filter_upwards [h.isDisc.isOpen.mem_nhds (h.mem x hx), hc.eventually
        ((((finite_range D.w).union hZ.finite).sdiff (t := {Φ x})).isClosed.isOpen_compl.mem_nhds
          fun hm => hm.2 rfl)] with z hzO hz hm
      have hzx : Φ z = Φ x := by_contra fun hne => hz ⟨hm, hne⟩
      obtain rfl := h.isDisc.injOn hzO (h.mem x hx) hzx
      rcases h.marked x hx (hzx ▸ hm) with rfl | rfl | rfl <;> norm_num
  refine ⟨min δ₁ δ₂, by positivity, fun z hre him => ?_⟩
  have h1 : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
  have h2 : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
  obtain ⟨hl, hr⟩ := abs_le.1 hre
  obtain ⟨hO, hup⟩ := ht₁ z ⟨by linarith, by linarith⟩ (him.trans h1)
  exact ⟨hO, hup, (ht₂ z ⟨by linarith, by linarith⟩ (him.trans h2)).2⟩

/-- **The exchange for an ellipse.**  A lower circle between the piece of the basepoint and
another one is exchanged for the left circle of a squeezed disc, if the left part of the
rectangle misses the lower circles. -/
theorem IsSplitFrame.exists_squeezed_exchange (h : IsSplitFrame D Z i u (D.w m) v Φ O)
    (hZ : IsFurtherPoints D Z) (hu : u ∈ Z) (hlower : HasPointEach D.lower Z) {l : Fin D.d}
    {m' : Fin D.k} (hmm : m ≠ m') {x : D.Surface} (hx : x ∈ range (D.lower l))
    (hxm : x ∈ closure (connectedComponentIn (⋃ l, range (D.lower l))ᶜ (D.w m)))
    (hxm' : x ∈ closure (connectedComponentIn (⋃ l, range (D.lower l))ᶜ (D.w m')))
    {δ η ε : ℝ} (hη : 0 < η) (hηδ : η ≤ δ) (hε : 0 < ε) (hεδ : 2 * ε ≤ δ)
    (hrect : ∀ z : ℂ, |z.re| ≤ 1 + δ → |z.im| ≤ δ → z ∈ O ∧
      (Φ z ∈ ⋃ l, range (D.upper l) → z.re = -(1 / 2) ∧ Φ z ∈ range (D.upper i)))
    (hfree : ∀ z : ℂ, z.re ∈ Icc (-1 - δ) δ → |z.im| ≤ δ → Φ z ∉ ⋃ l, range (D.lower l)) :
    ∃ hc : IsLowerFamily D (update D.lower l (discCircle (Φ ∘ squeeze η ε) (-(1 / 2)))),
      IsFurtherPoints (withLower D _ hc) Z ∧
      HasPointEach (update D.lower l (discCircle (Φ ∘ squeeze η ε) (-(1 / 2)))) Z ∧
      ReflTransGen PlainStep ⟨D, Z⟩ ⟨withLower D _ hc, Z⟩ := by
  have hψ := h.isDisc.comp_squeeze hη hε
  set Θ : ℂ → D.Surface := fun z => Φ (squeeze η ε (-(1 / 2) + z))
  have hΘ : IsDisc Θ ((fun z => -(1 / 2) + z) ⁻¹' (squeeze η ε ⁻¹' O)) := hψ.comp_add _
  have hcirc : discCircle Θ 0 = discCircle (Φ ∘ squeeze η ε) (-(1 / 2)) := funext fun s => by
    simp [discCircle, Θ]
  have hball : ∀ z ∈ closedBall (0 : ℂ) 1, |(squeeze η ε (-(1 / 2) + z)).re| ≤ 1 + δ ∧
      |(squeeze η ε (-(1 / 2) + z)).im| ≤ δ ∧ (squeeze η ε (-(1 / 2) + z)).re ≤ δ := fun z hz => by
    have hz' : -(1 / 2) + z ∈ closedBall (-(1 / 2) : ℂ) 1 := by
      simpa [mem_closedBall_iff_norm] using hz
    have h2 : -(1 / 2) + z ∈ closedBall (0 : ℂ) 2 :=
      closedBall_subset_closedBall' (by simp; norm_num) hz'
    exact ⟨(squeeze_mem_rect hη hηδ hε hεδ h2).1, (squeeze_mem_rect hη hηδ hε hεδ h2).2,
      squeeze_re_le hη hηδ hz'⟩
  have hO : closedBall (0 : ℂ) 1 ⊆ (fun z => -(1 / 2) + z) ⁻¹' (squeeze η ε ⁻¹' O) := fun z hz =>
    (hrect _ (hball z hz).1 (hball z hz).2.1).1
  have hhalf : ∀ x : ℝ, x = -1 ∨ x = 0 → ((x : ℂ) + 1 / 2) ∈ ball (0 : ℂ) 1 ∧
      Θ ((x : ℂ) + 1 / 2) = Φ x := by
    intro x hx
    have h1 : squeeze η ε (-(1 / 2) + ((x : ℂ) + 1 / 2)) = (x : ℂ) := by
      rw [show (-(1 / 2) + ((x : ℂ) + 1 / 2)) = (x : ℂ) by ring, squeeze_ofReal]
      rcases hx with rfl | rfl
      · rw [segmentMap_neg_one hη]
      · rw [segmentMap_zero]
    refine ⟨?_, congrArg Φ h1⟩
    rw [mem_ball_zero_iff, show (x : ℂ) + 1 / 2 = ((x + 1 / 2 : ℝ) : ℂ) by simp,
      Complex.norm_real, Real.norm_eq_abs]
    rcases hx with rfl | rfl <;> norm_num
  have hwmem : D.w m ∈ Θ '' ball 0 1 :=
    ⟨_, (hhalf 0 (Or.inr rfl)).1, by rw [(hhalf 0 (Or.inr rfl)).2]; simpa using h.centre⟩
  have humem : u ∈ Θ '' ball 0 1 :=
    ⟨_, (hhalf (-1) (Or.inl rfl)).1, by rw [(hhalf (-1) (Or.inl rfl)).2]; simpa using h.left⟩
  have hoff : Θ '' closedBall 0 1 ⊆ (⋃ l, range (D.lower l))ᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hball z hz
    exact hfree _ ⟨by linarith [(abs_le.1 h1).1], h3⟩ h2
  have hsub : Θ '' closedBall 0 1 ⊆ connectedComponentIn (⋃ l, range (D.lower l))ᶜ (D.w m) :=
    ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _ (hΘ.contMDiffOn.continuousOn.mono
      hO)).subset_connectedComponentIn (image_mono ball_subset_closedBall hwmem) hoff
  have hcross : ∀ j (s t : Circle), discCircle Θ 0 s = D.upper j t →
      signedArea (HeegaardFloer.velocity (discCircle Θ 0) s)
        (HeegaardFloer.velocity (D.upper j) t) ≠ 0 := by
    intro j s t hst
    rw [hcirc] at hst ⊢
    obtain ⟨h1, h2, -⟩ := hball s (by simp [Circle.norm_coe])
    obtain ⟨hO', hup⟩ := hrect _ h1 h2
    obtain ⟨hre, hi⟩ := hup (mem_iUnion.2 ⟨j, t, hst.symm⟩)
    obtain rfl : j = i := by_contra fun e =>
      disjoint_left.1 (D.upper_disjoint e) ⟨t, hst.symm⟩ hi
    refine signedArea_squeezed_ne_zero h.isDisc hη hε (D.upper_isSmoothEmbedding j)
      ⟨by norm_num, by norm_num⟩ hO' hre ?_ hst
    have hlt : |(squeeze η ε (-(1 / 2) + (s : ℂ))).im| < δ := by
      show |ε * (-(1 / 2) + (s : ℂ)).im| < δ
      rw [abs_mul, abs_of_pos hε]
      have : |(-(1 / 2) + (s : ℂ)).im| ≤ 1 := by
        simpa using (Complex.abs_im_le_norm (s : ℂ)).trans_eq (Circle.norm_coe s)
      nlinarith
    filter_upwards [(Complex.continuous_re.abs.continuousAt).eventually_lt_const
      (show |(squeeze η ε (-(1 / 2) + (s : ℂ))).re| < 1 + δ by rw [hre]; norm_num; linarith),
      (Complex.continuous_im.abs.continuousAt).eventually_lt_const hlt] with y h3 h4 hy
    exact ((hrect y h3.le h4.le).2 (mem_iUnion.2 ⟨j, hy⟩)).1
  have hex := exists_plainSteps_exchange hZ hmm hx hxm hxm' hΘ hO hsub hwmem
    (fun y hy => by
      have hum : u ∈ connectedComponentIn (⋃ l, range (D.lower l))ᶜ (D.w m) :=
        hsub (image_mono ball_subset_closedBall humem)
      obtain rfl := hlower.eq_of_mem hy.1 hu hy.2 hum
      exact humem) hcross
  rw [hcirc] at hex
  obtain ⟨hc, hZc, hpe, hsteps⟩ := hex
  refine ⟨hc, ⟨hZ.finite, ?_⟩, hpe hlower, hsteps⟩
  refine disjoint_left.2 fun y hy hy' => ?_
  rcases hy' with (h1 | h1) | h1
  · exact disjoint_left.1 hZc hy h1
  · exact disjoint_left.1 hZ.disjoint hy (Or.inl (Or.inr h1))
  · exact disjoint_left.1 hZ.disjoint hy (Or.inr h1)

/-- **Clearing the right half.**  The lower circles crossing the segment are slid over the one
circle that meets it at `x₀`. -/
theorem IsSplitFrame.exists_cleared (h : IsSplitFrame D Z i u (D.w m) v Φ O)
    (hZ : IsFurtherPoints D Z) (hv : v ∈ Z) (hlower : HasPointEach D.lower Z) {l : Fin D.d}
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hl : Φ x₀ ∈ range (D.lower l))
    (honly : ∀ x ∈ Icc (-1 : ℝ) 1, Φ x ∈ range (D.lower l) → x = x₀)
    (hleft : ∀ x ∈ Ico (-1 : ℝ) x₀, Φ x ∉ ⋃ l, range (D.lower l)) :
    ∃ (γ : Fin D.d → Circle → D.Surface) (hγ : IsLowerFamily D γ), γ l = D.lower l ∧
      IsFurtherPoints (withLower D γ hγ) Z ∧ HasPointEach γ Z ∧
      IsSplitFrame (withLower D γ hγ) Z i u (D.w m) v Φ O ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, Φ x ∈ ⋃ l, range (γ l) → x = x₀) ∧
      ReflTransGen PlainStep ⟨D, Z⟩ ⟨withLower D γ hγ, Z⟩ := by
  obtain ⟨σ, hσ, hσi, hσv, hσΦ⟩ := h.isDisc.exists_segmentCurve one_pos h.mem
  set c : ℝ := 1 - x₀ with hc
  have hc0 : 0 < c := by linarith [hx₀.2]
  set η : ℝ → D.Surface := fun t => σ (x₀ + c * t) with hη
  set a : ℝ := -(1 + x₀) / c
  have ha : a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hx₀.1]) hc0.le
  have hpar : ∀ t ∈ Icc a 1, x₀ + c * t ∈ Icc (-1 : ℝ) 1 := fun t ht => by
    have h1 : c * a ≤ c * t := mul_le_mul_of_nonneg_left ht.1 hc0.le
    have h2 : c * a = -(1 + x₀) := mul_div_cancel₀ _ hc0.ne'
    exact ⟨by linarith, by linarith [mul_le_mul_of_nonneg_left ht.2 hc0.le]⟩
  have hval : ∀ t ∈ Icc a 1, η t = Φ ((x₀ + c * t : ℝ) : ℂ) := fun t ht => (hσΦ _ (hpar t ht)).1
  have hvel : ∀ t ∈ Icc a 1, curveVelocity η t =
      c • curveVelocity (fun x : ℝ => Φ x) (x₀ + c * t) := fun t ht => by
    rw [hη, curveVelocity_affine (hσ.mdifferentiableAt (by simp)), (hσΦ _ (hpar t ht)).2,
      h.isDisc.curveVelocity_axis (h.mem _ (hpar t ht))]
  have hinj : InjOn η (Icc a 1) := fun s _ t _ e => mul_left_cancel₀ hc0.ne' (by
    linarith [hσi e])
  have h01 : Icc (0 : ℝ) 1 ⊆ Icc a 1 := Icc_subset_Icc_left ha
  have harc : IsClearingArc D Z l η := by
    refine ⟨hσ.comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff,
      hinj.mono h01, fun t ht => ?_, ?_, fun t ht hm => ?_, ?_, fun t ht hm => ?_,
      fun t ht hm => ?_, fun l' s t ht e => ?_⟩
    · rw [hη, curveVelocity_affine (hσ.mdifferentiableAt (by simp))]
      exact smul_ne_zero hc0.ne' (hσv _)
    · rw [hval 0 (h01 ⟨le_rfl, zero_le_one⟩)]
      simpa using hl
    · rw [hval t (h01 (Ioc_subset_Icc_self ht))] at hm
      nlinarith [honly _ (hpar t (h01 (Ioc_subset_Icc_self ht))) hm, ht.1]
    · rw [hval 1 (h01 ⟨zero_le_one, le_rfl⟩), show x₀ + c * 1 = 1 by rw [hc]; ring,
        Complex.ofReal_one, h.right]
      exact fun hm => disjoint_left.1 hZ.disjoint hv (Or.inl (Or.inl hm))
    · rw [hval t (h01 ht)] at hm
      nlinarith [h.upper_eq _ (hpar t (h01 ht)) hm, hx₀.1, ht.1]
    · rw [hval t (h01 (Ico_subset_Icc_self ht))] at hm
      rcases h.marked _ (hpar t (h01 (Ico_subset_Icc_self ht))) hm with e | e | e <;>
        nlinarith [hx₀.1, ht.1, ht.2]
    · rw [hvel t (h01 ht), signedArea_smul_snd]
      exact mul_ne_zero hc0.ne'
        (h.transverse l' s _ (hpar t (h01 ht)) (by rw [← hval t (h01 ht)]; exact e))
  have hback : ∀ t ∈ Ico a 0, η t ∉ ⋃ l, range (D.lower l) := fun t ht => by
    have ht' : t ∈ Icc a 1 := ⟨ht.1, by linarith [ht.2]⟩
    rw [hval t ht']
    exact hleft _ ⟨(hpar t ht').1, by nlinarith [ht.2]⟩
  have hZl : Disjoint Z (⋃ l, range (D.lower l)) :=
    hZ.disjoint.mono_right fun x hx => Or.inl (Or.inl hx)
  obtain ⟨γ, hγ, hγl, hZγ, harc', hb', hclear, hpc, -, hsteps⟩ :=
    exists_slides_clearing hZ.finite.isClosed hZl harc ha hinj hback
  have honly' : ∀ x ∈ Icc (-1 : ℝ) 1, Φ x ∈ ⋃ l, range (γ l) → x = x₀ := fun x hx hm => by
    set t : ℝ := (x - x₀) / c with htdef
    have htx : x₀ + c * t = x := by rw [htdef, mul_div_cancel₀ _ hc0.ne']; ring
    have ht : t ∈ Icc a 1 := by
      constructor
      · exact div_le_div_of_nonneg_right (by linarith [hx.1]) hc0.le
      · rw [htdef, div_le_one hc0]; linarith [hx.2]
    have e : η t = Φ x := by rw [hval t ht, htx]
    rcases lt_trichotomy t 0 with h0 | h0 | h0
    · exact absurd (e ▸ hm) (hb' _ ⟨ht.1, h0⟩)
    · rw [h0, mul_zero, add_zero] at htx; exact htx.symm
    · exact absurd (e ▸ hm) (hclear _ ⟨h0, ht.2⟩)
  refine ⟨γ, hγ, hγl, ⟨hZ.finite, disjoint_left.2 fun y hy hy' => ?_⟩,
    hlower.of_pieces hZ.finite (fun x hx => Or.inr hx) hpc,
    ⟨h.isDisc, h.mem, h.left, h.centre, h.right, fun x hx hm => ?_, h.upper_eq, h.marked, h.cross,
      fun l' s x hx e => ?_⟩, honly', plainSteps_of_slideSteps hsteps⟩
  · rcases hy' with (h1 | h1) | h1
    · exact disjoint_left.1 hZγ hy h1
    · exact disjoint_left.1 hZ.disjoint hy (Or.inl (Or.inr h1))
    · exact disjoint_left.1 hZ.disjoint hy (Or.inr h1)
  · linarith [honly' x ⟨hx.1, hx.2.trans zero_le_one⟩ hm, hx.2, hx₀.1]
  · obtain rfl := honly' x hx (mem_iUnion.2 ⟨l', s, e⟩)
    have h0 := h01 (left_mem_Icc.2 zero_le_one)
    have h' := harc'.transverse l' s 0 ⟨le_rfl, zero_le_one⟩ (by
      rw [hval 0 h0, mul_zero, add_zero]; exact e)
    rw [hvel 0 h0, mul_zero, add_zero, signedArea_smul_snd] at h'
    exact right_ne_zero_of_mul h'

/-- Where the left circle of a squeezed disc meets the segment, and how it crosses it. -/
theorem IsSplitFrame.squeezed_inter (h : IsSplitFrame D Z i u (D.w m) v Φ O) {η ε : ℝ}
    (hη : 0 < η) (hε : 0 < ε) (hO : ∀ z ∈ sphere (-(1 / 2) : ℂ) 1, squeeze η ε z ∈ O) :
    Φ (segmentMap η (1 / 2)) ∈ range (discCircle (Φ ∘ squeeze η ε) (-(1 / 2))) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, ∀ s, discCircle (Φ ∘ squeeze η ε) (-(1 / 2)) s = Φ x →
        x = segmentMap η (1 / 2) ∧
          signedArea (HeegaardFloer.velocity (discCircle (Φ ∘ squeeze η ε) (-(1 / 2))) s)
            (curveVelocity (fun t : ℝ => Φ t) x) ≠ 0 := by
  refine ⟨⟨1, ?_⟩, fun x hx s hs => ?_⟩
  · show Φ (squeeze η ε (-(1 / 2) + ((1 : Circle) : ℂ))) = _
    rw [show (-(1 / 2) + ((1 : Circle) : ℂ)) = ((1 / 2 : ℝ) : ℂ) by norm_num, squeeze_ofReal]
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  have hO' : squeeze η ε (-(1 / 2) + (Circle.exp θ : ℂ)) ∈ O :=
    hO _ (by simp)
  have hsq := h.isDisc.injOn hO' (h.mem x hx) hs
  have hre : segmentMap η (-(1 / 2) + Real.cos θ) = x := by
    simpa [squeeze, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using congrArg Complex.re hsq
  have hsin : Real.sin θ = 0 := by
    simpa [squeeze, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, hε.ne', -Complex.ofReal_sin]
      using congrArg Complex.im hsq
  have hcos : Real.cos θ = 1 := (Real.sin_eq_zero_iff_cos_eq.1 hsin).resolve_right fun hcos => by
    rw [hcos] at hre
    have := strictMono_segmentMap hη (show (-(1 / 2) + -1 : ℝ) < -1 by norm_num)
    rw [segmentMap_neg_one hη, hre] at this
    linarith [hx.1]
  refine ⟨by rw [← hre, hcos]; norm_num, ?_⟩
  have hd := hasDerivAt_squeeze_circle η ε θ
  rw [h.isDisc.velocity_squeezed hη hε hO', h.isDisc.curveVelocity_axis (h.mem x hx),
    curveVelocity_comp (g := fun φ : ℝ => squeeze η ε (-(1 / 2) + (Circle.exp φ : ℂ)))
      (h.isDisc.mdifferentiableAt hO') hd, hsq, hsin, hcos]
  refine (signedArea_map_eq _ _ _).trans_ne (mul_ne_zero (h.isDisc.det_pos _ (h.mem x hx)).ne' ?_)
  simp [signedArea, hε.ne']

/-- **The half round frame.**  Moves lead from a split frame to a half round frame. -/
theorem IsSplitFrame.exists_halfRoundFrame (h : IsSplitFrame D Z i u (D.w m) v Φ O)
    (hZ : IsFurtherPoints D Z) (hu : u ∈ Z) (hv : v ∈ Z) (huv : u ≠ v)
    (hlower : HasPointEach D.lower Z) (hk : 2 ≤ D.k) :
    ∃ (γ : Fin D.d → Circle → D.Surface) (hγ : IsLowerFamily D γ) (l : Fin D.d)
      (ψ : ℂ → D.Surface) (O' : Set ℂ) (x₀ : ℝ), IsFurtherPoints (withLower D γ hγ) Z ∧
      IsHalfRoundFrame (withLower D γ hγ) Z i l u (D.w m) v ψ O' x₀ ∧
      ReflTransGen PlainStep ⟨D, Z⟩ ⟨withLower D γ hγ, Z⟩ := by
  have hcont : ∀ {a b : ℝ}, Icc a b ⊆ Icc (-1) 1 → ContinuousOn (fun x : ℝ => Φ x) (Icc a b) :=
    fun hab => h.isDisc.contMDiffOn.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun x hx => h.mem x (hab hx)
  have htube : ∀ {C : Set D.Surface}, IsClosed C → ∀ {a b : ℝ}, a ≤ b →
      Icc a b ⊆ Icc (-1) 1 → (∀ x ∈ Icc a b, Φ x ∉ C) →
      ∃ δ > 0, ∀ z : ℂ, z.re ∈ Icc (a - δ) (b + δ) → |z.im| ≤ δ → Φ z ∉ C := by
    intro C hC a b hab hsub hC'
    obtain ⟨δ, hδ, ht⟩ := h.isDisc.exists_tube hab (fun x hx => h.mem x (hsub hx)) (C := C)
      (p := fun _ => False) fun x hx =>
        ((h.isDisc.contMDiffOn.continuousOn.continuousAt (h.isDisc.isOpen.mem_nhds
          (h.mem x (hsub hx)))).eventually (hC.isOpen_compl.mem_nhds (hC' x hx))).mono
            fun z hz hm => hz hm
    exact ⟨δ, hδ, fun z h1 h2 hm => (ht z h1 h2).2 hm⟩
  have hclosed : ∀ {γ : Fin D.d → Circle → D.Surface}, IsLowerFamily D γ →
      ∀ l, IsClosed (range (γ l)) := fun hγ l =>
    (isCompact_range (hγ.isSmoothEmbedding l).isEmbedding.continuous).isClosed
  have hL : Icc (-1 : ℝ) 0 ⊆ Icc (-1) 1 := Icc_subset_Icc_right zero_le_one
  -- the first ellipse
  obtain ⟨δ, hδ, hrect⟩ := h.exists_rect hZ
  obtain ⟨δL, hδL, htL⟩ := htube (isClosed_iUnion_of_finite (hclosed (isLowerFamily_lower D)))
    (by norm_num) hL h.lower_notMem
  set δ₁ := min δ δL
  have hδ₁ : 0 < δ₁ := lt_min hδ hδL
  have hrect₁ : ∀ z : ℂ, |z.re| ≤ 1 + δ₁ → |z.im| ≤ δ₁ → z ∈ O ∧
      (Φ z ∈ ⋃ l, range (D.upper l) → z.re = -(1 / 2) ∧ Φ z ∈ range (D.upper i)) :=
    fun z h1 h2 =>
      let ⟨h3, h4, _⟩ := hrect z (h1.trans (by linarith [min_le_left δ δL]))
        (h2.trans (min_le_left _ _))
      ⟨h3, h4⟩
  obtain ⟨l, x, m', hmm, hx, hxm, hxm'⟩ := exists_adjacent_circle D hk m
  obtain ⟨hc₁, hZ₁, hl₁, hs₁⟩ := h.exists_squeezed_exchange hZ hu hlower hmm hx hxm hxm'
    (η := δ₁) (ε := δ₁ / 2) hδ₁ le_rfl (by positivity) (by linarith) hrect₁
    (fun z h1 h2 => htL z ⟨by linarith [h1.1, min_le_right δ δL],
      by linarith [h1.2, min_le_right δ δL]⟩ (h2.trans (min_le_right _ _)))
  set γ₁ := update D.lower l (discCircle (Φ ∘ squeeze δ₁ (δ₁ / 2)) (-(1 / 2))) with hγ₁
  obtain ⟨hxa, hxu⟩ := h.squeezed_inter hδ₁ (by positivity : 0 < δ₁ / 2) fun z hz => by
    have h2 : z ∈ closedBall (0 : ℂ) 2 :=
      closedBall_subset_closedBall' (by simp; norm_num) (sphere_subset_closedBall hz)
    obtain ⟨h3, h4⟩ := squeeze_mem_rect (ε := δ₁ / 2) hδ₁ le_rfl (by positivity) (by linarith) h2
    exact (hrect₁ _ h3 h4).1
  set xa : ℝ := segmentMap δ₁ (1 / 2)
  have hxaI : xa ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨?_, (strictMono_segmentMap hδ₁ (by norm_num)).trans_eq (segmentMap_one hδ₁)⟩
    exact (segmentMap_zero δ₁).symm.trans_lt (strictMono_segmentMap hδ₁ (by norm_num))
  have hxaδ : xa ≤ δ₁ := by
    simp only [xa, segmentMap_of_abs_le (show |(1 / 2 : ℝ)| ≤ 1 / 2 by norm_num)]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hmem₁ : ∀ l' y, y ∈ range (γ₁ l') → (l' = l ∧
      y ∈ range (discCircle (Φ ∘ squeeze δ₁ (δ₁ / 2)) (-(1 / 2)))) ∨
      y ∈ range (D.lower l') := fun l' y hy => by
    rcases eq_or_ne l' l with rfl | hl'
    · exact Or.inl ⟨rfl, by simpa [hγ₁] using hy⟩
    · exact Or.inr (by simpa [hγ₁, hl'] using hy)
  have hleft₁ : ∀ x ∈ Icc (-1 : ℝ) xa, Φ x ∈ ⋃ l', range (γ₁ l') → x = xa := fun x hx hm => by
    obtain ⟨l', hl'⟩ := mem_iUnion.1 hm
    rcases hmem₁ l' _ hl' with ⟨-, s, hs⟩ | hold
    · exact (hxu x ⟨hx.1, hx.2.trans hxaI.2.le⟩ s hs).1
    · exact absurd (mem_iUnion.2 ⟨l', hold⟩) (htL x
        ⟨by simp; linarith [hx.1], by simp; linarith [hx.2, hxaδ, min_le_right δ δL]⟩
        (by simp [hδL.le]))
  have hsplit : IsSplitFrame (withLower D γ₁ hc₁) Z i u (D.w m) v Φ O := by
    refine ⟨h.isDisc, h.mem, h.left, h.centre, h.right, fun x hx hm => ?_, h.upper_eq, h.marked,
      h.cross, fun l' s x hx e => ?_⟩
    · linarith [hleft₁ x ⟨hx.1, hx.2.trans hxaI.1.le⟩ hm, hx.2, hxaI.1]
    · show signedArea (HeegaardFloer.velocity (γ₁ l') s) _ ≠ 0
      change γ₁ l' s = Φ x at e
      rcases eq_or_ne l' l with hl' | hl'
      · simp only [hγ₁, hl', update_self] at e ⊢
        exact (hxu x hx s e).2
      · simp only [hγ₁, update_of_ne hl'] at e ⊢
        exact h.transverse l' s x hx e
  -- clearing the right half
  obtain ⟨γ₂, hγ₂, hγ₂l, hZ₂, hl₂, hsplit₂, honly₂, hs₂⟩ :=
    hsplit.exists_cleared hZ₁ hv hl₁ hxaI (l := l) (by simpa [hγ₁] using hxa)
      (fun x hx hm => by
        obtain ⟨s, hs⟩ : Φ x ∈ range (discCircle (Φ ∘ squeeze δ₁ (δ₁ / 2)) (-(1 / 2))) := by
          simpa [hγ₁] using hm
        exact (hxu x hx s hs).1)
      fun x hx hm => hx.2.ne (hleft₁ x (Ico_subset_Icc_self hx) hm)
  have hγ₂' : IsLowerFamily D γ₂ :=
    ⟨hγ₂.isSmoothEmbedding, hγ₂.disjoint, hγ₂.transverse, hγ₂.w_notMem, hγ₂.component⟩
  set D₂ := withLower D γ₂ hγ₂'
  have hs₁₂ : ReflTransGen PlainStep ⟨D, Z⟩ ⟨D₂, Z⟩ := hs₁.trans hs₂
  -- the circle now separates `u` from `v`
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set P := connectedComponentIn (⋃ l, range (γ₂ l))ᶜ (D.w m) with hP
  have hpath : ∀ {I : Set ℝ}, IsPreconnected I → I ⊆ Icc (-1) 1 → xa ∉ I → ∀ {x y : ℝ}, x ∈ I →
      y ∈ I → Φ x ∈ connectedComponentIn (⋃ l, range (γ₂ l))ᶜ (Φ y) := by
    intro I hI hI1 hxaI' x y hxI hyI
    refine IsPreconnected.subset_connectedComponentIn (hI.image (fun t : ℝ => Φ t)
      ((hcont subset_rfl).mono hI1)) ⟨y, hyI, rfl⟩ ?_ ⟨x, hxI, rfl⟩
    rintro _ ⟨t, ht, rfl⟩ hm
    exact hxaI' (honly₂ t (hI1 ht) hm ▸ ht)
  have hI₁ : Ico (-1 : ℝ) xa ⊆ Icc (-1) 1 := fun x hx => ⟨hx.1, hx.2.le.trans hxaI.2.le⟩
  have hI₂ : Ioc xa 1 ⊆ Icc (-1 : ℝ) 1 := fun x hx => ⟨by linarith [hx.1, hxaI.1], hx.2⟩
  have hPu : ∀ x ∈ Ico (-1 : ℝ) xa, Φ x ∈ P := fun x hx => by
    have := hpath isPreconnected_Ico hI₁ (fun h => lt_irrefl _ h.2) hx
      (show (0 : ℝ) ∈ Ico (-1) xa from ⟨by norm_num, hxaI.1⟩)
    rwa [Complex.ofReal_zero, h.centre] at this
  have hvnot : v ∉ ⋃ l, range (γ₂ l) := fun hm =>
    disjoint_left.1 hZ₂.disjoint hv (Or.inl (Or.inl hm))
  obtain ⟨m'', hm'', -⟩ := hγ₂.component v hvnot
  have hPv : ∀ x ∈ Ioc xa 1, Φ x ∈ connectedComponentIn (⋃ l, range (γ₂ l))ᶜ (D.w m'') :=
    fun x hx => by
      rw [← connectedComponentIn_eq hm'']
      have := hpath isPreconnected_Ioc hI₂ (fun h => lt_irrefl _ h.1) hx
        (show (1 : ℝ) ∈ Ioc xa 1 from ⟨hxaI.2, le_rfl⟩)
      rwa [Complex.ofReal_one, h.right] at this
  have hmm'' : m ≠ m'' := by
    rintro rfl
    refine huv (hl₂.eq_of_mem hu hv (p := D.w m) ?_ ?_)
    · have := hPu (-1) ⟨le_rfl, by linarith [hxaI.1]⟩
      rwa [Complex.ofReal_neg, Complex.ofReal_one, h.left] at this
    · have := hPv 1 ⟨hxaI.2, le_rfl⟩
      rwa [Complex.ofReal_one, h.right] at this
  have hclo : ∀ {I : Set ℝ} {A : Set D.Surface}, xa ∈ closure I → I ⊆ Icc (-1) 1 →
      (∀ x ∈ I, Φ x ∈ A) → Φ xa ∈ closure A := fun hxc hI hA =>
    closure_mono (image_subset_iff.2 hA) (((hcont subset_rfl).continuousWithinAt
      (Ioo_subset_Icc_self ⟨by linarith [hxaI.1], hxaI.2⟩)).mono hI |>.mem_closure_image hxc)
  -- the second ellipse
  obtain ⟨δ₅, hδ₅, ht₅⟩ := htube (isClosed_iUnion_of_finite (hclosed hγ₂')) (by norm_num) hL
    fun x hx hm => by linarith [honly₂ x (hL hx) hm, hx.2, hxaI.1]
  obtain ⟨δ₆, hδ₆, ht₆⟩ := htube (C := ⋃ l' ∈ ({l}ᶜ : Set (Fin D.d)), range (γ₂ l'))
    ((Set.toFinite _).isClosed_biUnion fun l' _ => hclosed hγ₂' l') (a := -1) (b := 1)
    (by norm_num) subset_rfl fun x hx hm => by
      obtain ⟨l', hl', hxl'⟩ := mem_iUnion₂.1 hm
      obtain rfl := honly₂ x hx (mem_iUnion.2 ⟨l', hxl'⟩)
      exact disjoint_left.1 (hγ₂.disjoint hl') hxl' (by rw [hγ₂l]; simpa [hγ₁] using hxa)
  set δ₂ := min δ₁ (min δ₅ δ₆)
  have hδ₂ : 0 < δ₂ := lt_min hδ₁ (lt_min hδ₅ hδ₆)
  have h15 : δ₂ ≤ δ₁ ∧ δ₂ ≤ δ₅ ∧ δ₂ ≤ δ₆ := ⟨min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have h₂ : IsSplitFrame D₂ Z i u (D₂.w m) v Φ O := ⟨h.isDisc, h.mem, h.left, h.centre, h.right,
    hsplit₂.lower_notMem, h.upper_eq, h.marked, h.cross, hsplit₂.transverse⟩
  obtain ⟨hc₃, hZ₃, -, hs₃⟩ := h₂.exists_squeezed_exchange ⟨hZ₂.finite, hZ₂.disjoint⟩ hu hl₂
    (l := l) hmm'' (show Φ xa ∈ range (γ₂ l) by rw [hγ₂l]; simpa [hγ₁] using hxa)
    (hclo (by rw [closure_Ico (by linarith [hxaI.1])]; exact ⟨by linarith [hxaI.1], le_rfl⟩)
      hI₁ hPu)
    (hclo (by rw [closure_Ioc hxaI.2.ne]; exact ⟨le_rfl, hxaI.2.le⟩) hI₂ hPv)
    (δ := δ₂) (η := δ₂) (ε := δ₂ / 2) hδ₂ le_rfl (by positivity) (by linarith)
    (fun z h1 h2 => hrect₁ z (h1.trans (by linarith [h15.1])) (h2.trans h15.1))
    (fun z h1 h2 => ht₅ z ⟨by linarith [h1.1, h15.2.1], by linarith [h1.2, h15.2.1]⟩
      (h2.trans h15.2.1))
  set ψ : ℂ → D.Surface := Φ ∘ squeeze δ₂ (δ₂ / 2) with hψdef
  set γ₃ := update γ₂ l (discCircle ψ (-(1 / 2))) with hγ₃
  have hγ₃' : IsLowerFamily D γ₃ :=
    ⟨hc₃.isSmoothEmbedding, hc₃.disjoint, hc₃.transverse, hc₃.w_notMem, hc₃.component⟩
  have hin : ∀ z ∈ closedBall (0 : ℂ) 2, |(squeeze δ₂ (δ₂ / 2) z).re| ≤ 1 + δ₂ ∧
      |(squeeze δ₂ (δ₂ / 2) z).im| ≤ δ₂ := fun z hz =>
    squeeze_mem_rect hδ₂ le_rfl (by positivity) (by linarith) hz
  have hin' : ∀ z ∈ closedBall (0 : ℂ) 2, squeeze δ₂ (δ₂ / 2) z ∈ O ∧
      (ψ z ∈ ⋃ l, range (D.upper l) →
        (squeeze δ₂ (δ₂ / 2) z).re = -(1 / 2) ∧ ψ z ∈ range (D.upper i)) ∧
      (ψ z ∈ range D.w ∪ Z → squeeze δ₂ (δ₂ / 2) z = -1 ∨ squeeze δ₂ (δ₂ / 2) z = 0 ∨
        squeeze δ₂ (δ₂ / 2) z = 1) := fun z hz =>
    hrect _ ((hin z hz).1.trans (by linarith [h15.1, min_le_left δ δL]))
      ((hin z hz).2.trans (h15.1.trans (min_le_left _ _)))
  have hsm := strictMono_segmentMap hδ₂
  have hsq : ∀ x : ℝ, x = -1 ∨ x = 0 ∨ x = 1 →
      squeeze δ₂ (δ₂ / 2) (x : ℂ) = (x : ℂ) := by
    rintro x (rfl | rfl | rfl) <;> rw [squeeze_ofReal]
    exacts [by rw [segmentMap_neg_one hδ₂], by rw [segmentMap_zero], by rw [segmentMap_one hδ₂]]
  obtain ⟨x₀, hx₀, hx₀v⟩ := intermediate_value_Ioo (f := segmentMap δ₂)
    (show (-1 : ℝ) ≤ -(1 / 2) by norm_num) (contDiff_segmentMap δ₂).continuous.continuousOn
    (show -(1 / 2 : ℝ) ∈ Ioo (segmentMap δ₂ (-1)) (segmentMap δ₂ (-(1 / 2))) by
      rw [segmentMap_neg_one hδ₂, segmentMap_of_abs_le (by norm_num)]
      refine ⟨by norm_num, ?_⟩
      rw [lt_div_iff₀ (by positivity)]
      linarith)
  refine ⟨γ₃, hγ₃', l, ψ, _, x₀, ⟨hZ₃.finite, hZ₃.disjoint⟩, ⟨h.isDisc.comp_squeeze hδ₂
    (by positivity), fun z hz => (hin' z hz).1, ?_, ?_, ?_, ?_, fun z hz l' hl' hm => ?_, hx₀,
    ?_, fun z hz hm => ?_, fun z hz hm => ?_⟩, hs₁₂.trans hs₃⟩
  · show Φ (squeeze δ₂ (δ₂ / 2) (-1)) = u
    have := hsq (-1) (Or.inl rfl)
    rw [Complex.ofReal_neg, Complex.ofReal_one] at this
    rw [this, h.left]
  · show Φ (squeeze δ₂ (δ₂ / 2) 0) = D.w m
    have := hsq 0 (Or.inr (Or.inl rfl))
    rw [Complex.ofReal_zero] at this
    rw [this, h.centre]
  · show Φ (squeeze δ₂ (δ₂ / 2) 1) = v
    have := hsq 1 (Or.inr (Or.inr rfl))
    rw [Complex.ofReal_one] at this
    rw [this, h.right]
  · show update γ₂ l (discCircle ψ (-(1 / 2))) l = _
    rw [update_self]
  · change ψ z ∈ range (γ₃ l') at hm
    rw [hγ₃, update_of_ne hl'] at hm
    obtain ⟨h1, h2⟩ := hin z hz
    obtain ⟨h3, h4⟩ := abs_le.1 h1
    exact ht₆ _ ⟨by linarith [h15.2.2], by linarith [h15.2.2]⟩ (h2.trans h15.2.2)
      (mem_iUnion₂.2 ⟨l', hl', hm⟩)
  · show Φ (squeeze δ₂ (δ₂ / 2) x₀) ∈ range (D.upper i)
    rw [squeeze_ofReal, hx₀v]
    simpa using h.cross.self_of_nhds.2 (by norm_num)
  · obtain ⟨h1, h2⟩ := (hin' z hz).2.1 hm
    exact ⟨hsm.injective (h1.trans hx₀v.symm), h2⟩
  · have hinj : ∀ x : ℝ, x = -1 ∨ x = 0 ∨ x = 1 →
        squeeze δ₂ (δ₂ / 2) z = (x : ℂ) → z = (x : ℂ) := fun x hx e => by
      have e' : squeeze δ₂ (δ₂ / 2) z = squeeze δ₂ (δ₂ / 2) x := e.trans (hsq x hx).symm
      exact Complex.ext (hsm.injective (congrArg Complex.re e'))
        (mul_left_cancel₀ (by positivity : δ₂ / 2 ≠ 0) (congrArg Complex.im e'))
    rcases (hin' z hz).2.2 hm with e | e | e
    · exact Or.inl (by simpa using hinj (-1) (Or.inl rfl) (by simpa using e))
    · exact Or.inr (Or.inl (by simpa using hinj 0 (Or.inr (Or.inl rfl)) (by simpa using e)))
    · exact Or.inr (Or.inr (by simpa using hinj 1 (Or.inr (Or.inr rfl)) (by simpa using e)))

end FurtherProofs.RationalSurgery.FloerAnalysis.BP

end
