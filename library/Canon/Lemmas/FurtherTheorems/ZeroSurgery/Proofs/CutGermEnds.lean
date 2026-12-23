/-
Every point of a part of the edge of a thin cut is joined in it to one far from the rim.
-/
import Canon.KnotFloer.Proofs.Fibred.ProductStep

/-!
# The ends of the parts of a thin cut

The part `R₋` of the edge of a thin cut runs along the sheet and along `R₋` of the piece.  In
coordinates next to the edge it is a graph on which one can move away from the corners: towards
the sheet on its upper side, away from it on its lower side, and down the band of the sutures.  So
each of its points is joined in it to one high above the edge or to one over the inner part of
`R₋`, far from the rim.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_joinedIn_far`
-/

noncomputable section

open Set Function Topology Canon Canon.Sutured Canon.Sutured.Piece Canon.Sutured.CutCollar
open Canon.Sutured.CutCollar.Bounds
open scoped Manifold ContDiff unitInterval

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {P : Piece N} {φ : N → ℂ}

/-- Two points of a line are joined in the part of it between them. -/
private theorem joinedIn_line {X : Type*} [TopologicalSpace X] {f : Ioo (-1 : ℝ) 1 → X}
    (hf : Continuous f) {S : Set X} {s s' : Ioo (-1 : ℝ) 1} (hss : s ≤ s')
    (h : ∀ r, s ≤ r → r ≤ s' → f r ∈ S) : JoinedIn S (f s) (f s') := by
  have hmem : ∀ u : I, (1 - u) * s.1 + u * s'.1 ∈ Icc s.1 s'.1 := fun u => by
    have h1 : s.1 ≤ s'.1 := hss
    constructor <;> nlinarith [u.2.1, u.2.2]
  let g : I → Ioo (-1 : ℝ) 1 := fun u => ⟨(1 - u) * s.1 + u * s'.1,
    s.2.1.trans_le (hmem u).1, (hmem u).2.trans_lt s'.2.2⟩
  have hg : Continuous g := by fun_prop
  exact ⟨{ toFun := fun u => f (g u)
           continuous_toFun := hf.comp hg
           source' := by simp [g]
           target' := by simp [g] }, fun u => h _ (hmem u).1 (hmem u).2⟩

variable {C : CutCollar P φ} {B : C.Bounds} {c ε : ℝ}

/-- A path of feet lifts to the cut. -/
private theorem joinedIn_of_feet (hB : B.IsThin c ε) (hφ : P.IsSheet φ) {x x' : P.edge}
    (h : JoinedIn {y : P.edge | ε / c ≤ cutGauge φ y.1 ∧
      ∀ t, IsOnCut C c ε y t → 0 ≤ P.cutSign φ (C.collar (y, t))} x x')
    {t t' : Ioo (-1 : ℝ) 1} (ht : IsOnCut C c ε x t) (ht' : IsOnCut C c ε x' t') :
    JoinedIn {z | P.cutHeight φ ε z = 0 ∧ 0 ≤ P.cutSign φ z} (C.collar (x, t))
      (C.collar (x', t')) := by
  obtain ⟨e, he⟩ := hB.exists_project hφ
  obtain ⟨p, hp⟩ := h
  have key : ∀ (y : {y : P.edge // ε / c ≤ cutGauge φ y.1}) (r : Ioo (-1 : ℝ) 1),
      IsOnCut C c ε y.1 r → (e.symm y).1 = C.collar (y.1, r) := fun y r hr => by
    obtain ⟨r', hr', hz⟩ := he (e.symm y)
    rw [e.apply_symm_apply] at hr' hz
    rw [← hz, hB.isOnCut_unique hr' hr]
  refine ⟨{ toFun := fun u => (e.symm ⟨p u, (hp u).1⟩).1
            continuous_toFun := continuous_subtype_val.comp
              (e.symm.continuous.comp (p.continuous.subtype_mk _))
            source' := ?_
            target' := ?_ }, fun u => ?_⟩
  · rw [key _ t (by simpa using ht)]
    simp
  · rw [key _ t' (by simpa using ht')]
    simp
  · obtain ⟨r, hr⟩ := hB.exists_isOnCut hφ (hp u).1
    refine ⟨(e.symm ⟨p u, (hp u).1⟩).2.2.2, ?_⟩
    show 0 ≤ P.cutSign φ (e.symm ⟨p u, (hp u).1⟩).1
    rw [key _ r hr]
    exact (hp u).2 r hr

/-- The plus part over a foot far from the rim is joined to one where the suture function is at
least a quarter of the margin. -/
private theorem exists_joinedIn_band (hB : B.IsThin c ε) (hφ : P.IsSheet φ) {x : P.edge}
    {t : Ioo (-1 : ℝ) 1} (ht : IsOnCut C c ε x t)
    (hx : x ∈ range C.window → C.width / 4 ≤ |(φ x.1).im|)
    (hs : 0 ≤ P.cutSign φ (C.collar (x, t))) :
    ∃ x' t', IsOnCut C c ε x' t' ∧ (x' ∈ range C.window → C.width / 4 ≤ |(φ x'.1).im|) ∧
      C.margin / 4 ≤ P.sign x'.1 ∧
      JoinedIn {z | P.cutHeight φ ε z = 0 ∧ 0 ≤ P.cutSign φ z} (C.collar (x, t))
        (C.collar (x', t')) := by
  have hm := C.margin_pos
  have hz : P.cutHeight φ ε (C.collar (x, t)) = 0 := by
    rw [cutHeight, C.height_collar, ht.eq, sub_self]
  rcases le_or_gt (C.margin / 4) (P.sign x.1) with h | h
  · exact ⟨x, t, ht, hx, h, JoinedIn.refl ⟨hz, hs⟩⟩
  have hlow : -(C.margin / 4) ≤ P.sign x.1 := by
    linarith [(hB.cutSign_nonneg_iff_outer hφ ht hx).1 hs,
      (abs_le.1 (hB.abs_crossLevel_le hφ ht hx)).1]
  obtain ⟨⟨a, s⟩, rfl⟩ := C.mem_range_band x (abs_lt.2 ⟨by linarith, by linarith⟩)
  have hsb := C.sign_band a s
  let s' : Ioo (-1 : ℝ) 1 := ⟨1 / 4, by norm_num, by norm_num⟩
  have hss : s ≤ s' := by
    show s.1 ≤ 1 / 4
    by_contra! hlt
    nlinarith
  -- the feet along the line of the band
  have hline : ∀ r : Ioo (-1 : ℝ) 1, s ≤ r →
      (C.band (a, r) ∈ range C.window → C.width / 4 ≤ |(φ (C.band (a, r)).1).im|) ∧
        ε / c ≤ cutGauge φ (C.band (a, r)).1 ∧
          ∀ t', IsOnCut C c ε (C.band (a, r)) t' →
            0 ≤ P.cutSign φ (C.collar (C.band (a, r), t')) := by
    intro r hr
    have hr' : s.1 ≤ r.1 := hr
    by_cases hw : C.band (a, s) ∈ range C.window
    · have he := C.apply_band_eq (s' := r) hw
      have hw' : C.band (a, r) ∈ range C.window := by
        rw [C.mem_range_window_iff] at hw ⊢
        rwa [he]
      have hfar : C.band (a, r) ∈ range C.window → C.width / 4 ≤ |(φ (C.band (a, r)).1).im| :=
        fun _ => by rw [he]; exact hx hw
      have hg : cutGauge φ (C.band (a, r)).1 = cutGauge φ (C.band (a, s)).1 := by
        simp only [cutGauge, he]
      refine ⟨hfar, hg ▸ (hB.gauge_of_isOnCut ht).1, fun t' ht' => ?_⟩
      refine (hB.cutSign_nonneg_iff_outer hφ ht' hfar).2 ?_
      have h1 := (hB.cutSign_nonneg_iff_outer hφ ht hx).1 hs
      rw [crossLevel_eq_of_mem hw ht.pos.le] at h1
      rw [crossLevel_eq_of_mem hw' ht'.pos.le, hg, he]
      refine h1.trans ?_
      rw [C.sign_band, C.sign_band]
      exact mul_le_mul_of_nonneg_left hr' hm.le
    · have hw' : C.band (a, r) ∉ range C.window := fun hw' => hw <| by
        have he := C.apply_band_eq (s' := s) hw'
        rw [C.mem_range_window_iff] at hw' ⊢
        rwa [he]
      exact ⟨fun h => absurd h hw', (hB.div_lt_cutGauge hw').le, fun t' ht' =>
        hB.cutSign_nonneg_band hφ ht ht' hw hw' hr' hs⟩
  obtain ⟨hfar, hg, hc⟩ := hline s' hss
  obtain ⟨t', ht'⟩ := hB.exists_isOnCut hφ hg
  refine ⟨_, t', ht', hfar, by rw [C.sign_band]; exact le_of_eq (by ring), ?_⟩
  exact joinedIn_of_feet hB hφ (joinedIn_line (f := fun r => C.band (a, r))
    (C.isOpenEmbedding_band.continuous.comp (by fun_prop)) hss fun r h1 _ => (hline r h1).2) ht ht'

/-- Every point of the plus part of a thin cut is joined in it to one above a quarter of the small
height or over a foot far from the rim where the suture function is at least a quarter of the
margin. -/
private theorem exists_joinedIn_plus (hB : B.IsThin c ε) (hφ : P.IsSheet φ) {z : N}
    (hz : P.cutHeight φ ε z = 0) (hs : 0 ≤ P.cutSign φ z) :
    ∃ z', JoinedIn {w | P.cutHeight φ ε w = 0 ∧ 0 ≤ P.cutSign φ w} z z' ∧
      (c / 4 ≤ P.height z' ∨ ∃ x t, IsOnCut C c ε x t ∧ C.collar (x, t) = z' ∧
        (x ∈ range C.window → C.width / 4 ≤ |(φ x.1).im|) ∧ C.margin / 4 ≤ P.sign x.1) := by
  have hε := hB.width_pos
  have hc := hB.height_pos
  have hw := C.width_pos
  rcases le_or_gt (c / 4) (P.height z) with hh | hh
  · exact ⟨z, JoinedIn.refl ⟨hz, hs⟩, .inl hh⟩
  -- the foot
  obtain ⟨x, t, ht, rfl⟩ : ∃ x t, IsOnCut C c ε x t ∧ C.collar (x, t) = z := by
    have h0 : 0 < P.height z :=
      (P.cutHeight_nonneg_subset hε (show 0 ≤ P.cutHeight φ ε z by rw [hz])).1
    obtain ⟨⟨x, t⟩, rfl⟩ := C.mem_range_collar z h0.le (by linarith [hB.height_lt_depth])
    rw [C.height_collar] at h0 hh
    refine ⟨x, t, ⟨pos_of_mul_pos_right h0 C.depth_pos.le, by linarith, ?_⟩, rfl⟩
    rw [cutHeight, C.height_collar] at hz
    linarith
  have hend : ∀ {x' : P.edge} {t' : Ioo (-1 : ℝ) 1}, IsOnCut C c ε x' t' →
      (x' ∈ range C.window → C.width / 4 ≤ |(φ x'.1).im|) →
      0 ≤ P.cutSign φ (C.collar (x', t')) →
      JoinedIn {w | P.cutHeight φ ε w = 0 ∧ 0 ≤ P.cutSign φ w} (C.collar (x, t))
        (C.collar (x', t')) →
      ∃ z', JoinedIn {w | P.cutHeight φ ε w = 0 ∧ 0 ≤ P.cutSign φ w} (C.collar (x, t)) z' ∧
        (c / 4 ≤ P.height z' ∨ ∃ x t, IsOnCut C c ε x t ∧ C.collar (x, t) = z' ∧
          (x ∈ range C.window → C.width / 4 ≤ |(φ x.1).im|) ∧ C.margin / 4 ≤ P.sign x.1) :=
    fun ht' hx' hs' hj => by
      obtain ⟨x₁, t₁, h1, h2, h3, h4⟩ := exists_joinedIn_band hB hφ ht' hx' hs'
      exact ⟨_, hj.trans h4, .inr ⟨x₁, t₁, h1, rfl, h2, h3⟩⟩
  by_cases hx : x ∈ range C.window
  swap
  · exact hend ht (fun h => absurd h hx) hs (JoinedIn.refl ⟨hz, hs⟩)
  obtain ⟨⟨l, s⟩, rfl⟩ := hx
  have hcont : Continuous fun r => C.window (l, r) :=
    C.isOpenEmbedding_window.continuous.comp (by fun_prop)
  have hgt := (ht.depth_mul_eq hε ⟨_, rfl⟩)
  have hgz : 4 * ε / c < cutGauge φ (C.window (l, s)).1 := by
    rw [C.height_collar, hgt.2, div_lt_iff₀ hgt.1] at hh
    rw [div_lt_iff₀ hc]
    linarith
  have hs0 : s.1 ≠ 0 := fun h0 => by
    have h1 := normSq_sub_one_le_two_mul (CutCollar.norm_eq_one hφ _) (C.re_window_pos l s).le
    rw [C.im_window, h0, mul_zero] at h1
    have h2 : 0 < 4 * ε / c := by positivity
    have h3 : cutGauge φ (C.window (l, s)).1 ≤ 2 * 0 ^ 2 := h1
    linarith
  have hle : ∀ {r r' : Ioo (-1 : ℝ) 1}, |r.1| ≤ |r'.1| →
      cutGauge φ (C.window (l, r)).1 ≤ cutGauge φ (C.window (l, r')).1 := fun h =>
    cutGauge_window_le hφ h
  rcases lt_or_gt_of_ne hs0 with hneg | hpos
  · -- on the lower side up to the sheet
    set r := Real.sqrt (2 * ε / c) / C.width with hr
    have hr0 : 0 < r := by positivity
    have hrs : r ≤ -s.1 := by
      rw [hr, div_le_iff₀ hw]
      refine Real.sqrt_le_iff.2 ⟨by nlinarith, ?_⟩
      have h1 := normSq_sub_one_le_two_mul (CutCollar.norm_eq_one hφ _) (C.re_window_pos l s).le
      rw [C.im_window] at h1
      have h2 : cutGauge φ (C.window (l, s)).1 ≤ 2 * (C.width * s.1) ^ 2 := h1
      have h3 : 4 * ε / c = 2 * (2 * ε / c) := by ring
      nlinarith
    let a : Ioo (-1 : ℝ) 1 := ⟨-r, by linarith [s.2.1], by linarith⟩
    have hsa : s ≤ a := show s.1 ≤ -r by linarith
    have hga : 2 * ε / c ≤ cutGauge φ (C.window (l, a)).1 ∧
        cutGauge φ (C.window (l, a)).1 ≤ 4 * ε / c := by
      have him : (φ (C.window (l, a)).1).im ^ 2 = 2 * ε / c := by
        rw [C.im_window]
        show (C.width * -r) ^ 2 = _
        rw [hr, mul_neg, mul_div_cancel₀ _ hw.ne', neg_sq, Real.sq_sqrt (by positivity)]
      refine ⟨him ▸ sq_im_le_normSq_sub_one _, ?_⟩
      refine (normSq_sub_one_le_two_mul (CutCollar.norm_eq_one hφ _)
        (C.re_window_pos l a).le).trans_eq ?_
      rw [him]
      ring
    have hbig : ∀ q : Ioo (-1 : ℝ) 1, q ≤ a → ε / c ≤ cutGauge φ (C.window (l, q)).1 :=
      fun q hq => by
        have hq' : q.1 ≤ -r := hq
        refine le_trans ?_ (hga.1.trans (hle ?_))
        · rw [div_le_div_iff_of_pos_right hc]
          linarith
        · rw [show a.1 = -r from rfl, abs_neg, abs_of_pos hr0, abs_of_neg (by linarith)]
          linarith
    obtain ⟨t', ht'⟩ := hB.exists_isOnCut hφ (hbig a le_rfl)
    refine ⟨C.collar (C.window (l, a), t'), joinedIn_of_feet hB hφ
      (joinedIn_line hcont hsa fun q h1 h2 => ⟨hbig q h2, fun t₁ ht₁ => ?_⟩) ht ht', .inl ?_⟩
    · exact hB.cutSign_nonneg_left hφ ht₁ ht h1 (lt_of_le_of_lt (show q.1 ≤ -r from h2)
        (by linarith)) hs
    · have h1 := ht'.depth_mul_eq hε ⟨_, rfl⟩
      rw [C.height_collar, h1.2, le_div_iff₀ h1.1]
      have h2 := (le_div_iff₀ hc).1 hga.2
      linarith
  · -- on the upper side away from it
    let a : Ioo (-1 : ℝ) 1 := ⟨max s.1 (1 / 2), lt_max_of_lt_left s.2.1,
      max_lt s.2.2 (by norm_num)⟩
    have hsa : s ≤ a := le_max_left s.1 (1 / 2)
    have hbig : ∀ q : Ioo (-1 : ℝ) 1, s ≤ q → ε / c ≤ cutGauge φ (C.window (l, q)).1 :=
      fun q hq => (hB.gauge_of_isOnCut ht).1.trans (hle (by
        have hq' : s.1 ≤ q.1 := hq
        rwa [abs_of_pos hpos, abs_of_pos (by linarith)]))
    obtain ⟨t', ht'⟩ := hB.exists_isOnCut hφ (hbig a hsa)
    have ha : 1 / 2 ≤ a.1 := le_max_right _ _
    refine hend ht' (fun _ => ?_) (hB.cutSign_nonneg_right hφ ht ht' hsa hpos hs)
      (joinedIn_of_feet hB hφ (joinedIn_line hcont hsa fun q h1 _ => ⟨hbig q h1, fun t₁ ht₁ =>
        hB.cutSign_nonneg_right hφ ht ht₁ h1 hpos hs⟩) ht ht')
    rw [C.im_window, abs_of_pos (by positivity)]
    nlinarith

/-- **Away from the corners.**  Every point of the part `R₋` of the edge of a thin cut is joined in
it to one high above the edge of the piece or to one next to the inner part of `R₋` and far from
the sheet. -/
theorem exists_joinedIn_far [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] (hφ : P.IsSheet φ) :
    ∃ m > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ z, P.cutHeight φ ε z = 0 →
      P.cutSign φ z ≤ 0 → ∃ z', JoinedIn {w | P.cutHeight φ ε w = 0 ∧ P.cutSign φ w ≤ 0} z z' ∧
        (m ≤ P.height z' ∨ P.sign z' ≤ -m ∧ m ≤ cutGauge φ z') := by
  have hφ' := hφ.neg
  obtain ⟨C⟩ := hφ'.nonempty_cutCollar
  obtain ⟨B⟩ := C.nonempty_bounds hφ'
  obtain ⟨c, hc, hsmall⟩ := B.exists_isThin
  obtain ⟨ε₀, hε₀, hthin⟩ := hsmall c ⟨hc, le_rfl⟩
  have hw := C.width_pos
  have hm := C.margin_pos
  refine ⟨min (c / 4) (min (C.margin / 4) (C.width ^ 2 / 16)), by positivity, ε₀, hε₀,
    fun ε hε z hz hs => ?_⟩
  obtain ⟨z', hj, h⟩ := exists_joinedIn_plus (hthin ε hε) hφ' (z := z)
    (by rw [cutHeight_neg]; exact hz) (by rw [cutSign_neg]; linarith)
  simp only [cutHeight_neg, cutSign_neg, neg_nonneg] at hj
  refine ⟨z', hj, h.imp (fun h => (min_le_left _ _).trans h) ?_⟩
  rintro ⟨x, t, ht, rfl, hx, hxs⟩
  constructor
  · have h1 : C.margin / 4 ≤ P.neg.sign (C.collar (x, t)) :=
      (C.le_sign_collar_iff (by rw [abs_of_pos (by positivity)]; linarith) x t).2 hxs
    have h2 : P.neg.sign (C.collar (x, t)) = -P.sign (C.collar (x, t)) := rfl
    linarith [(min_le_right (c / 4) (min (C.margin / 4) (C.width ^ 2 / 16))).trans
      (min_le_left _ _)]
  · refine ((min_le_right _ _).trans (min_le_right _ _)).trans ?_
    rw [← cutGauge_conj]
    by_cases hxw : x ∈ range C.window
    · rw [ht.gauge_eq hxw]
      have h1 := pow_le_pow_left₀ (by positivity) (hx hxw) 2
      rw [sq_abs] at h1
      refine le_trans ?_ (h1.trans (sq_im_le_normSq_sub_one _))
      exact le_of_eq (by ring)
    · linarith [ht.le_gauge hxw, pow_pos hw 2]

end FurtherTheorems.ZeroSurgery
