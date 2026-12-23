/-
The germ of the rounded cuts reaches away from the sutures and from the rim of the sheet.
-/
import Canon.KnotFloer.Proofs.Fibred.CutLevelFlows
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.GroupoidMeet
import Canon.Sutured.Floer.Proofs.Product.GermParts

/-!
# Far points of the germ of the rounded cuts

A thin cut is a graph over the edge near it.  Along the lines of the window about the rim and of the
band about the sutures the negative part of the cut goes on until it is high above the sheet, or
next to `R₋` away from the sutures and from the rim.  So each point of the germ of the rounded cuts
is joined in it to such far points, on cuts as thin as wished.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_im_mem_of_le_height`
* `FurtherTheorems.ZeroSurgery.exists_joinedIn_cutGerm_far`
-/

noncomputable section

open Set Filter Topology Function Canon Canon.Sutured Canon.Sutured.Piece
open Canon.Sutured.CutCollar.Bounds FarFloer.FibredDetection
open scoped Manifold ContDiff unitInterval

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ}

/-- The germ of the rounded cuts lies in the piece less the sheet. -/
theorem cutGerm_subset_cutInterior (δ : ℝ) : cutGerm P φ δ ⊆ cutInterior P φ := fun x hx => by
  rw [cutInterior_eq]
  exact hx.1.1

/-- The high points of the negative part of a thin cut lie just above the sheet. -/
theorem exists_im_mem_of_le_height (hφ : P.IsSheet φ) {m s : ℝ} (hm : 0 < m) (hs : 0 < s) :
    ∃ b > (0 : ℝ), ∀ z, cutGauge φ z * P.height z ∈ Ioo 0 b → P.cutSign φ z ≤ 0 →
      m ≤ P.height z → 0 < (φ z).re ∧ (φ z).im ∈ Ioo 0 s := by
  obtain ⟨K, hK⟩ := P.isCompact_side.exists_bound_of_continuousOn P.continuous_sign.continuousOn
  set r := min 1 (min s (m / (2 * max K 1)))
  have hr : 0 < r := by positivity
  refine ⟨m * r ^ 2, by positivity, fun z hz hS hzm => ?_⟩
  have hz0 := hm.trans_le hzm
  have hg : 0 < cutGauge φ z := pos_of_mul_pos_left hz.1 hz0.le
  have hgr : cutGauge φ z < r ^ 2 := by
    by_contra! hle
    nlinarith [hz.2, mul_le_mul hle hzm hm.le hg.le]
  obtain ⟨-, h1, -, h2, -⟩ := cutGauge_bounds hφ hz0.le
  have hre : 0 < (φ z).re := by nlinarith [min_le_left 1 (min s (m / (2 * max K 1)))]
  have him : |(φ z).im| < r := abs_lt_of_sq_lt_sq (h1.trans_lt hgr) hr.le
  refine ⟨hre, ?_, (le_abs_self _).trans_lt (him.trans_le ((min_le_right _ _).trans
    (min_le_left _ _)))⟩
  by_contra! hle
  have h3 := cutGauge_le_two_mul_sq hφ hz0.le hre.le
  have h4 : -P.sign z ≤ max K 1 := (neg_le_abs _).trans ((hK z hz0.le).trans (le_max_left _ _))
  have h5 : 0 < -(φ z).im := neg_pos.2 (lt_of_le_of_ne hle fun h => by
    rw [h] at h3
    linarith)
  have h6 : -(φ z).im * (2 * max K 1) < m := by
    rw [abs_of_nonpos hle] at him
    exact (lt_div_iff₀ (by positivity)).1
      (him.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  unfold cutSign at hS
  have h7 : P.height z * -(φ z).im ≤ 2 * (φ z).im ^ 2 * max K 1 :=
    calc P.height z * -(φ z).im ≤ cutGauge φ z * -P.sign z := by linarith
      _ ≤ cutGauge φ z * max K 1 := mul_le_mul_of_nonneg_left h4 hg.le
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
  nlinarith

/-- A path of the edge over which a thin cut is negative joins points of the germ of the rounded
cuts. -/
theorem joinedIn_cutGerm_of_isOnCut [T2Space N] (hφ : P.IsSheet φ) {C : CutCollar P φ}
    {B : C.Bounds} {c ε δ : ℝ} (hB : B.IsThin c ε) (hδ : ε < δ) {y y' : P.edge}
    {t t' : Ioo (-1 : ℝ) 1}
    (h : IsOnCut C c ε y t) (h' : IsOnCut C c ε y' t') (γ : Path y y')
    (hγ : ∀ u, ε / c ≤ cutGauge φ (γ u))
    (hs : ∀ u t, IsOnCut C c ε (γ u) t → P.cutSign φ (C.collar (γ u, t)) < 0) :
    JoinedIn (cutGerm P φ δ) (C.collar (y, t)) (C.collar (y', t')) := by
  obtain ⟨e, he⟩ := hB.exists_project hφ
  have key : ∀ u, ∃ t, IsOnCut C c ε (γ u) t ∧
      C.collar (γ u, t) = (e.symm ⟨γ u, hγ u⟩ : N) := fun u => by
    simpa using he (e.symm ⟨γ u, hγ u⟩)
  refine ⟨{ toFun := fun u => e.symm ⟨γ u, hγ u⟩
            continuous_toFun := continuous_subtype_val.comp (e.symm.continuous.comp
              (γ.continuous.subtype_mk _))
            source' := ?_
            target' := ?_ }, fun u => ?_⟩
  · obtain ⟨τ, hτ, hτ'⟩ := key 0
    rw [← hτ']
    rw [γ.source] at hτ ⊢
    rw [hB.isOnCut_unique hτ h]
  · obtain ⟨τ, hτ, hτ'⟩ := key 1
    rw [← hτ']
    rw [γ.target] at hτ ⊢
    rw [hB.isOnCut_unique hτ h']
  · obtain ⟨τ, hτ, hτ'⟩ := key u
    show (e.symm ⟨γ u, hγ u⟩ : N) ∈ cutGerm P φ δ
    rw [← hτ']
    refine ⟨?_, hs u τ hτ⟩
    rw [C.height_collar, hτ.eq]
    exact ⟨hB.width_pos, hδ⟩

/-- Two numbers of the interval of a collar are joined between them. -/
private theorem exists_path_uIcc (s s' : Ioo (-1 : ℝ) 1) :
    ∃ γ : Path s s', ∀ u, (γ u : ℝ) ∈ uIcc (s : ℝ) s' := by
  have h : ∀ u, Path.segment (s : ℝ) s' u ∈ uIcc (s : ℝ) s' := fun u => by
    rw [← segment_eq_uIcc, ← Path.range_segment]
    exact mem_range_self u
  exact ⟨(Path.segment (s : ℝ) s').subtypeMk fun u =>
    ordConnected_Ioo.uIcc_subset s.2 s'.2 (h u), h⟩

/-- The gauge grows along the window away from the rim. -/
private theorem cutGauge_window_mono (hφ : P.IsSheet φ) (C : CutCollar P φ) {l : P.rim φ}
    {s s' : Ioo (-1 : ℝ) 1} (h : |s.1| ≤ |s'.1|) :
    cutGauge φ (C.window (l, s)) ≤ cutGauge φ (C.window (l, s')) := by
  have h1 : |(φ (C.window (l, s))).im| ≤ |(φ (C.window (l, s'))).im| := by
    rw [C.im_window, C.im_window, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have h2 := sq_im_sub_le_normSq_sub (CutCollar.norm_eq_one hφ _) (CutCollar.norm_eq_one hφ _)
    (C.re_window_pos l s) (C.re_window_pos l s') h1
  simp only [cutGauge]
  linarith [sq_le_sq.2 h1]

variable [T2Space N] {C : CutCollar P φ} {B : C.Bounds} {c ε δ : ℝ}

/-- Above the sheet the negative part of a thin cut goes on to the top of the collar. -/
private theorem exists_joinedIn_top (hφ : P.IsSheet φ) (hB : B.IsThin c ε) (hδ : ε < δ)
    {l : P.rim φ} {s t : Ioo (-1 : ℝ) 1} (h : IsOnCut C c ε (C.window (l, s)) t) (hs : 0 < s.1)
    (hS : P.cutSign φ (C.collar (C.window (l, s), t)) < 0) :
    ∃ y t', IsOnCut C c ε y t' ∧ C.depth * t' = c ∧
      JoinedIn (cutGerm P φ δ) (C.collar (C.window (l, s), t)) (C.collar (y, t')) := by
  have hεc : 0 < ε / c := div_pos hB.width_pos hB.height_pos
  -- the point of the line over which the cut is at the top
  obtain ⟨r, hr, hrs, hrc⟩ : ∃ r : Ioo (-1 : ℝ) 1, 0 < r.1 ∧ r.1 ≤ s.1 ∧
      cutGauge φ (C.window (l, r)) = ε / c := by
    have hc : Continuous fun r : Ioo (-1 : ℝ) 1 => cutGauge φ (C.window (l, r)) :=
      (Complex.continuous_normSq.comp (hφ.contMDiff.continuous.sub continuous_const)).comp
        (continuous_subtype_val.comp (C.isOpenEmbedding_window.continuous.comp
          (continuous_const.prodMk continuous_id)))
    have h0 : cutGauge φ (C.window (l, ⟨0, by norm_num⟩)) = 0 := by
      rw [C.window_zero, cutGauge, l.2.2]
      simp
    obtain ⟨γ, hγ⟩ := exists_path_uIcc ⟨0, by norm_num⟩ s
    obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge (c := ε / c) (hc.comp γ.continuous)
      ⟨0, by simpa [h0] using hεc.le⟩ ⟨1, by simpa using (hB.gauge_of_isOnCut h).1⟩
    have hγu := hγ u
    rw [uIcc_of_le hs.le] at hγu
    refine ⟨γ u, lt_of_le_of_ne hγu.1 fun h => ?_, hγu.2, hu⟩
    rw [comp_apply, show γ u = ⟨0, by norm_num⟩ from Subtype.ext h.symm] at hu
    exact hεc.ne (h0.symm.trans hu)
  obtain ⟨t', ht'⟩ := hB.exists_isOnCut hφ (x := C.window (l, r)) hrc.ge
  obtain ⟨γ, hγ⟩ := exists_path_uIcc s r
  have hγ' : ∀ u, r.1 ≤ γ u ∧ (γ u : ℝ) ≤ s := fun u => by
    have := hγ u
    rwa [uIcc_of_ge hrs] at this
  refine ⟨_, t', ht', le_antisymm ht'.le (not_lt.1 fun hlt => ?_), joinedIn_cutGerm_of_isOnCut hφ hB
    hδ h ht' (γ.map (f := fun r => C.window (l, r)) (C.isOpenEmbedding_window.continuous.comp
      (continuous_const.prodMk continuous_id))) (fun u => ?_) fun u τ hτ => ?_⟩
  · exact ((hB.gauge_of_isOnCut ht').2.1 hlt).ne' hrc
  · rw [← hrc]
    exact cutGauge_window_mono hφ C (by
      rw [abs_of_pos hr, abs_of_pos (hr.trans_le (hγ' u).1)]
      exact (hγ' u).1)
  · by_contra! hle
    exact hS.not_ge (hB.cutSign_nonneg_right hφ hτ h (hγ' u).2 (hr.trans_le (hγ' u).1) hle)

/-- Below the sheet the negative part of a thin cut goes on away from the rim. -/
private theorem exists_joinedIn_outer (hφ : P.IsSheet φ) (hB : B.IsThin c ε) (hδ : ε < δ)
    {l : P.rim φ} {s t : Ioo (-1 : ℝ) 1} (h : IsOnCut C c ε (C.window (l, s)) t) (hs : s.1 < 0)
    (hS : P.cutSign φ (C.collar (C.window (l, s), t)) < 0) :
    ∃ y t', IsOnCut C c ε y t' ∧ C.width / 4 ≤ |(φ y).im| ∧
      JoinedIn (cutGerm P φ δ) (C.collar (C.window (l, s), t)) (C.collar (y, t')) := by
  let r : Ioo (-1 : ℝ) 1 := min s ⟨-(1 / 2), by norm_num⟩
  have hrs : r.1 ≤ s.1 := min_le_left s _
  have hr : r.1 ≤ -(1 / 2) := min_le_right s _
  have hmono : ∀ {q : Ioo (-1 : ℝ) 1}, q.1 ≤ s.1 → ε / c ≤ cutGauge φ (C.window (l, q)) :=
    fun {q} hq => (hB.gauge_of_isOnCut h).1.trans (cutGauge_window_mono hφ C (by
      rw [abs_of_neg hs, abs_of_neg (hq.trans_lt hs)]
      linarith))
  obtain ⟨t', ht'⟩ := hB.exists_isOnCut hφ (hmono hrs)
  obtain ⟨γ, hγ⟩ := exists_path_uIcc s r
  have hγ' : ∀ u, (γ u : ℝ) ≤ s := fun u => by
    have := hγ u
    rw [uIcc_of_ge hrs] at this
    exact this.2
  refine ⟨_, t', ht', ?_, joinedIn_cutGerm_of_isOnCut hφ hB hδ h ht'
    (γ.map (f := fun r => C.window (l, r)) (C.isOpenEmbedding_window.continuous.comp
      (continuous_const.prodMk continuous_id))) (fun u => hmono (hγ' u)) fun u τ hτ => ?_⟩
  · rw [C.im_window, abs_mul, abs_of_pos C.width_pos, abs_of_neg (by linarith)]
    nlinarith [C.width_pos]
  · by_contra! hle
    exact hS.not_ge (hB.cutSign_nonneg_left hφ h hτ (hγ' u) hs hle)

/-- Away from the rim the negative part of a thin cut goes on away from the sutures. -/
private theorem exists_joinedIn_low (hφ : P.IsSheet φ) (hB : B.IsThin c ε) (hδ : ε < δ)
    {y : P.edge} {t : Ioo (-1 : ℝ) 1} (h : IsOnCut C c ε y t)
    (hy : y ∈ range C.window → C.width / 4 ≤ |(φ y).im|)
    (hS : P.cutSign φ (C.collar (y, t)) < 0) :
    ∃ y' t', IsOnCut C c ε y' t' ∧ (y' ∈ range C.window → C.width / 4 ≤ |(φ y').im|) ∧
      P.sign y' ≤ -(C.margin / 2) ∧
      JoinedIn (cutGerm P φ δ) (C.collar (y, t)) (C.collar (y', t')) := by
  have hM := C.margin_pos
  rcases le_or_gt (P.sign y) (-(C.margin / 2)) with hys | hys
  · refine ⟨y, t, h, hy, hys, JoinedIn.refl ⟨?_, hS⟩⟩
    rw [C.height_collar, h.eq]
    exact ⟨hB.width_pos, hδ⟩
  have hcross := abs_le.1 (hB.abs_crossLevel_le hφ h hy)
  have hyc := mt (hB.cutSign_nonneg_iff_outer hφ h hy).2 hS.not_ge
  obtain ⟨⟨a, r⟩, rfl⟩ := C.mem_range_band y (abs_lt.2 ⟨by linarith, by linarith⟩)
  rw [C.sign_band] at hys hyc
  have hr : -(1 / 2) ≤ r.1 := by nlinarith
  -- the sheet map is constant on the lines of the band that meet the window
  have hband : ∀ {q q' : Ioo (-1 : ℝ) 1}, C.band (a, q) ∈ range C.window →
      φ (C.band (a, q')) = φ (C.band (a, q)) := fun {q q'} hq => by
    have e := C.apply_band a q (Or.inr hq)
    rw [C.apply_band a q' (Or.inl (by rw [← e]; exact (C.mem_range_window_iff _).1 hq)), e]
  have hrange : ∀ {q q' : Ioo (-1 : ℝ) 1}, C.band (a, q) ∈ range C.window →
      C.band (a, q') ∈ range C.window := fun {q q'} hq =>
    (C.mem_range_window_iff _).2 (by rw [hband hq]; exact (C.mem_range_window_iff _).1 hq)
  have hout : ∀ q : Ioo (-1 : ℝ) 1, (C.band (a, q) ∈ range C.window →
      C.width / 4 ≤ |(φ (C.band (a, q))).im|) ∧ ε / c ≤ cutGauge φ (C.band (a, q)) := fun q => by
    by_cases hq : C.band (a, q) ∈ range C.window
    · have e := hband (q' := q) (hrange (q' := r) hq)
      simp only [cutGauge, e]
      exact ⟨fun _ => hy (hrange hq), (hB.gauge_of_isOnCut h).1⟩
    · exact ⟨fun h => absurd h hq, (hB.div_lt_cutGauge hq).le⟩
  obtain ⟨t', ht'⟩ := hB.exists_isOnCut hφ (hout ⟨-(1 / 2), by norm_num⟩).2
  obtain ⟨γ, hγ⟩ := exists_path_uIcc r ⟨-(1 / 2), by norm_num⟩
  have hγ' : ∀ u, (γ u : ℝ) ≤ r := fun u => by
    have := hγ u
    rw [uIcc_of_ge hr] at this
    exact this.2
  refine ⟨_, t', ht', (hout _).1, by rw [C.sign_band]; linarith, joinedIn_cutGerm_of_isOnCut hφ hB
    hδ h ht' (γ.map (f := fun r => C.band (a, r)) (C.isOpenEmbedding_band.continuous.comp
      (continuous_const.prodMk continuous_id))) (fun u => (hout _).2) fun u τ hτ => ?_⟩
  by_contra! hle
  by_cases hq : C.band (a, r) ∈ range C.window
  · have h1 : crossLevel φ ε (C.collar (C.band (a, γ u), τ)) ≤ P.sign (C.band (a, γ u)) :=
      (hB.cutSign_nonneg_iff_outer hφ hτ (hout _).1).1 hle
    rw [crossLevel_eq_of_mem hq h.pos.le] at hyc
    rw [crossLevel_eq_of_mem (hrange hq) hτ.pos.le, C.sign_band, cutGauge, hband hq] at h1
    exact hyc (h1.trans (mul_le_mul_of_nonneg_left (hγ' u) hM.le))
  · exact hS.not_ge (hB.cutSign_nonneg_band hφ hτ h (fun h => hq (hrange h)) hq (hγ' u) hle)

/-- **Far points.**  Each point of a small germ of the rounded cuts is joined in it to points of
cuts as thin as wished that are high above the sheet, or at which the suture function and the gauge
are bounded away from zero. -/
theorem exists_joinedIn_cutGerm_far [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N]
    (hφ : P.IsSheet φ) :
    ∃ m > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∀ ν > (0 : ℝ), ∀ x ∈ cutGerm P φ δ,
      ∃ z, JoinedIn (cutGerm P φ δ) x z ∧ cutGauge φ z * P.height z < ν ∧
        (m ≤ P.height z ∨ P.sign z ≤ -m ∧ m ≤ cutGauge φ z) := by
  obtain ⟨C⟩ := hφ.nonempty_cutCollar
  obtain ⟨B⟩ := C.nonempty_bounds hφ
  obtain ⟨c, hc, hthin⟩ := B.exists_isThin
  obtain ⟨ε₀, hε₀, hthin⟩ := hthin c ⟨hc, le_rfl⟩
  obtain ⟨ε₁, -, hε₁⟩ := hφ.exists_isAdmissibleWidth one_pos
  have hW := C.width_pos
  have hM := C.margin_pos
  obtain ⟨m, hm, hmc, hmM, hmW⟩ : ∃ m > (0 : ℝ), m ≤ c ∧ m ≤ C.margin / 2 ∧ m ≤ C.width ^ 2 / 16 :=
    ⟨min c (min (C.margin / 2) (C.width ^ 2 / 16)), by positivity, by simp⟩
  refine ⟨m, hm, ε₁, hε₁.1, fun δ hδ ν hν x hx => ?_⟩
  -- down to a thin cut
  obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min hx.1.1 (lt_min hε₀ hν))
  obtain ⟨hεx, hε''⟩ := lt_min_iff.1 hε'
  obtain ⟨hεε₀, hεν⟩ := lt_min_iff.1 hε''
  have hB := hthin ε ⟨hε, hεε₀.le⟩
  have hεδ := hεx.trans hx.1.2
  obtain ⟨η, hη, Φ, hΦ, hΦ0, hflow⟩ := exists_levelFlow hφ hε₁ hε
  have key : ∀ r ∈ Icc 0 (cutGauge φ x * P.height x - ε),
      cutGauge φ (Φ (-r) x) * P.height (Φ (-r) x) = cutGauge φ x * P.height x - r ∧
        P.cutSign φ (Φ (-r) x) < 0 := fun r hr => by
    obtain ⟨e1, e2⟩ := hflow x (-r) ⟨hεx.le, by linarith [hx.1.2, hδ.2]⟩
      ⟨by linarith [hr.2], by linarith [hx.1.2, hδ.2, hr.1]⟩
    exact ⟨e1, e2.2 hx.2⟩
  have hr : 0 ≤ cutGauge φ x * P.height x - ε := sub_nonneg.2 hεx.le
  obtain ⟨z, hxz, hzε⟩ : ∃ z, JoinedIn (cutGerm P φ δ) x z ∧ cutGauge φ z * P.height z = ε :=
    ⟨_, joinedIn_flow (Φ := fun r => Φ (-r)) (by fun_prop) (by simpa using hΦ0) hr fun r hr => by
      obtain ⟨e1, e2⟩ := key r hr
      exact ⟨e1.symm ▸ ⟨by linarith [hr.2], by linarith [hr.1, hx.1.2]⟩, e2⟩, by
        linarith [(key _ ⟨hr, le_rfl⟩).1]⟩
  have hz0 : 0 < P.height z := height_pos_of_cutGauge_mul (hε.trans_eq hzε.symm)
  rcases le_or_gt c (P.height z) with hzc | hzc
  · exact ⟨z, hxz, hzε.trans_lt hεν, .inl (hmc.trans hzc)⟩
  obtain ⟨⟨y, t⟩, rfl⟩ := C.mem_range_collar z hz0.le
    (hzc.trans (by linarith [hB.height_lt_depth]))
  rw [C.height_collar] at hz0 hzc hzε
  have hyt : IsOnCut C c ε y t := ⟨pos_of_mul_pos_right hz0 C.depth_pos.le, hzc.le, hzε⟩
  -- away from the rim
  have hlow : ∀ {y t}, IsOnCut C c ε y t → (y ∈ range C.window → C.width / 4 ≤ |(φ y).im|) →
      JoinedIn (cutGerm P φ δ) x (C.collar (y, t)) → ∃ z, JoinedIn (cutGerm P φ δ) x z ∧
        cutGauge φ z * P.height z < ν ∧
          (m ≤ P.height z ∨ P.sign z ≤ -m ∧ m ≤ cutGauge φ z) := by
    intro y t h hy hxy
    obtain ⟨y', t', h', hy', hys, hyy⟩ := exists_joinedIn_low hφ hB hεδ h hy hxy.target_mem.2
    refine ⟨_, hxy.trans hyy, ?_, .inr ⟨?_, ?_⟩⟩
    · rw [C.height_collar, h'.eq]
      exact hεν
    · have h1 : P.sign (C.collar (y', t')) ≤ -(C.margin / 2) := by
        rcases lt_or_ge (-C.margin) (P.sign y') with h1 | h1
        · rwa [C.sign_collar_eq _ _ (abs_lt.2 ⟨h1, by linarith⟩)]
        · exact C.sign_collar_le _ _ h1
      linarith
    · refine hmW.trans ?_
      by_cases hw : y' ∈ range C.window
      · rw [h'.gauge_eq hw]
        refine le_trans ?_ (sq_im_le_normSq_sub_one _)
        rw [← sq_abs (φ y').im]
        nlinarith [hy' hw]
      · linarith [h'.le_gauge hw, pow_pos hW 2]
  by_cases hw : y ∈ range C.window
  swap
  · exact hlow hyt (fun h => absurd h hw) hxz
  obtain ⟨⟨l, s⟩, rfl⟩ := hw
  rcases lt_trichotomy s.1 0 with hs | hs | hs
  · obtain ⟨y', t', h', hy', hyy⟩ := exists_joinedIn_outer hφ hB hεδ hyt hs hxz.target_mem.2
    exact hlow h' (fun _ => hy') (hxz.trans hyy)
  · have h1 := (hyt.depth_mul_eq hε ⟨_, rfl⟩).1
    rw [show s = ⟨0, by norm_num⟩ from Subtype.ext hs, C.window_zero, cutGauge, l.2.2] at h1
    simp at h1
  · obtain ⟨y', t', h', hy', hyy⟩ := exists_joinedIn_top hφ hB hεδ hyt hs hxz.target_mem.2
    refine ⟨_, hxz.trans hyy, ?_, .inl ?_⟩
    · rw [C.height_collar, h'.eq]
      exact hεν
    · rw [C.height_collar, hy']
      exact hmc

end FurtherTheorems.ZeroSurgery
