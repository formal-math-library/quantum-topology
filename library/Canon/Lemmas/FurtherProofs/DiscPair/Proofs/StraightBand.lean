/-
A band across a square of the plane is straightened by an isotopy.
-/
import Canon.Knot.Movie
import Canon.Lemmas.Jordan.ArcFamilyTransport
import Canon.Lemmas.Jordan.ConvexCrosscut
import Canon.Lemmas.Jordan.LineGerm
import Canon.Lemmas.Topology.ChordRescaling

/-!
# Straightening a band across a square

A band in the square `[-1, 1]²` of the plane runs from one upright side to the other one.  It is
straightened by an isotopy of the plane that is the identity at the points of a given set off the
open square, except that it slides the points of this set on the two upright sides along them.
First the ends of the band are slid to the middle halves of the sides.  Then each long edge of the
band is moved to a level segment by the theorem on crosscuts of a convex cell, and the
homeomorphism so found is shrunk to the centre of the square.

## Main results

* `FurtherProofs.DiscPair.exists_isotopy_straight_band`: the isotopy.
-/

open Set Metric Topology Complex Jordan Filter

namespace FurtherProofs.DiscPair

/-- Two points of `(-1, 1)` are moved to `-1 / 2` and `1 / 2` by an increasing map of the line
that moves no point near the ends and beyond them. -/
private theorem exists_slide {a b : ℝ} (ha : -1 < a) (hab : a < b) (hb : b < 1) :
    ∃ (r : ℝ) (g : ℝ → ℝ), r < 1 ∧ Continuous g ∧ StrictMono g ∧ (∀ y, r ≤ |y| → g y = y) ∧
      g a = -(1 / 2) ∧ g b = 1 / 2 := by
  obtain ⟨r, hr, hr1⟩ := exists_between (show max (max |a| |b|) (1 / 2) < 1 from
    max_lt (max_lt (abs_lt.2 ⟨ha, hab.trans hb⟩) (abs_lt.2 ⟨ha.trans hab, hb⟩)) (by norm_num))
  rw [max_lt_iff, max_lt_iff, abs_lt, abs_lt] at hr
  obtain ⟨⟨⟨ha1, -⟩, -, hb1⟩, hr2⟩ := hr
  have hP : StrictMono ![-r, a, b, r] := Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i <;> simp [*]
  have hQ : StrictMono ![-r, -(1 / 2), 1 / 2, r] := Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i <;> simp <;> linarith
  set f := Knots.interpolate ![-r, a, b, r] ![-r, -(1 / 2), 1 / 2, r]
  have hf := fun j => Knots.interpolate_apply (Q := ![-r, -(1 / 2), 1 / 2, r]) hP j
  have h0 : f (-r) = -r := hf 0
  have h3 : f r = r := hf 3
  have hmono : StrictMonoOn f (Icc (-r) r) := Knots.strictMonoOn_interpolate hP hQ
  have hr0 : 0 < r := by linarith
  set g : ℝ → ℝ := fun y => if |y| ≤ r then f y else y
  have hfix : ∀ y, r ≤ |y| → g y = y := fun y hy => by
    simp only [g]
    split_ifs with h
    · rcases (abs_eq hr0.le).1 (le_antisymm h hy) with rfl | rfl
      exacts [h3, h0]
    · rfl
  have hin : EqOn f g (Icc (-r) r) := fun y hy => (if_pos (abs_le.2 hy)).symm
  refine ⟨r, g, hr1, ?_, ?_, hfix, ?_, ?_⟩
  · refine Continuous.if_le (Knots.continuous_interpolate _ _) continuous_id continuous_abs
      continuous_const fun y hy => ?_
    rcases (abs_eq hr0.le).1 hy with rfl | rfl
    exacts [h3, h0]
  · have h1 : StrictMonoOn g (Iic (-r)) := strictMonoOn_id.congr fun y hy =>
      (hfix y (le_abs.2 (Or.inr (le_neg_of_le_neg hy)))).symm
    have h2 : StrictMonoOn g (Ici r) := strictMonoOn_id.congr fun y hy =>
      (hfix y (le_abs.2 (Or.inl hy))).symm
    have := h1.union (hmono.congr hin) isGreatest_Iic (isLeast_Icc (by linarith))
    rw [Iic_union_Icc_eq_Iic (by linarith)] at this
    exact this.Iic_union_Ici h2
  · exact (hin ⟨ha1.le, by linarith⟩).symm.trans (hf 1)
  · exact (hin ⟨by linarith, hb1.le⟩).symm.trans (hf 2)

/-- A rectangle between the lines `re = -1` and `re = 1`. -/
private abbrev box (a b : ℝ) : Set ℂ := Icc (-1) 1 ×ℂ Icc a b

/-- The interior of a box. -/
private theorem interior_box (a b : ℝ) : interior (box a b) = Ioo (-1) 1 ×ℂ Ioo a b := by
  rw [interior_reProdIm, interior_Icc, interior_Icc]

/-- A box is compact. -/
private theorem isCompact_box (a b : ℝ) : IsCompact (box a b) :=
  isCompact_Icc.reProdIm isCompact_Icc

/-- A box is convex. -/
private theorem convex_box (a b : ℝ) : Convex ℝ (box a b) :=
  ((convex_Icc (-1 : ℝ) 1).linear_preimage reLm).inter ((convex_Icc a b).linear_preimage imLm)

/-- An arc that crosses a box from one upright side to the other is straightened in the box. -/
private theorem exists_homeomorph_segment {a b y y' : ℝ} (hy : y ∈ Ioo a b) (hy' : y' ∈ Ioo a b)
    {L : Set ℂ} (hL : IsArc L ⟨-1, y⟩ ⟨1, y'⟩)
    (hLb : L ⊆ interior (box a b) ∪ {⟨-1, y⟩, ⟨1, y'⟩}) :
    ∃ Φ : ℂ ≃ₜ ℂ, (∀ z, z ∉ interior (box a b) → Φ z = z) ∧
      Φ '' L = segment ℝ ⟨-1, y⟩ ⟨1, y'⟩ := by
  have hfr : ∀ {s t : ℝ}, |s| = 1 → t ∈ Ioo a b → (⟨s, t⟩ : ℂ) ∈ frontier (box a b) := by
    intro s t hs ht
    rw [(isCompact_box a b).isClosed.frontier_eq, interior_box]
    refine ⟨⟨abs_le.1 hs.le, ht.1.le, ht.2.le⟩, fun h => ?_⟩
    exact absurd hs (abs_lt.2 h.1).ne
  refine exists_homeomorph_crosscut_of_convex (convex_box a b) (isCompact_box a b) hL
    (isArc_segment fun h => ?_) (hfr (by simp) hy) (hfr (by simp) hy') hLb ?_
  · have := congrArg re h
    norm_num at this
  · rintro z ⟨s, t, hs, ht, hst, rfl⟩
    rcases hs.eq_or_lt with rfl | hs
    · right; right
      simp [show t = 1 by linarith]
    rcases ht.eq_or_lt with rfl | ht
    · right; left
      simp [show s = 1 by linarith]
    left
    rw [interior_box]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp; linarith
    · simp; linarith
    · simpa using convex_Ioo a b hy hy' hs.le ht.le hst

/-- The points of a segment from the line `re = -1` to the line `re = 1`. -/
private theorem mem_segment_iff {y y' : ℝ} {w : ℂ} : w ∈ segment ℝ (⟨-1, y⟩ : ℂ) ⟨1, y'⟩ ↔
    w.re ∈ Icc (-1) 1 ∧ 2 * w.im = y + y' + w.re * (y' - y) := by
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    obtain rfl : s = 1 - t := by linarith
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp <;> nlinarith
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨(1 - w.re) / 2, (1 + w.re) / 2, by linarith, by linarith, by ring, ?_⟩
    refine Complex.ext ?_ ?_ <;> simp <;> linarith

/-- The boundary of a box. -/
private theorem mem_frontier_box {a b : ℝ} {z : ℂ} : z ∈ frontier (box a b) ↔
    z ∈ box a b ∧ (|z.re| = 1 ∨ z.im = a ∨ z.im = b) := by
  rw [(isCompact_box a b).isClosed.frontier_eq, interior_box, Set.mem_sdiff]
  refine and_congr_right fun ⟨h1, h2⟩ => ?_
  rw [← not_iff_not, not_not, not_or, not_or]
  refine ⟨fun h => ⟨(abs_lt.2 h.1).ne, h.2.1.ne', h.2.2.ne⟩, fun h => ⟨?_, ?_⟩⟩
  · exact abs_lt.1 ((abs_le.2 h1).lt_of_ne h.1)
  · exact ⟨h2.1.lt_of_ne (Ne.symm h.2.1), h2.2.lt_of_ne h.2.2⟩

/-- A homeomorphism that moves no point off a set maps the set to itself. -/
private theorem apply_mem_of_forall {Φ : ℂ ≃ₜ ℂ} {U : Set ℂ} (hΦ : ∀ z, z ∉ U → Φ z = z) {z : ℂ}
    (hz : z ∈ U) : Φ z ∈ U := by
  by_contra h
  exact h ((Φ.injective (hΦ _ h)).symm ▸ hz)

/-- **A band across the square is straightened.**  The band meets the boundary of the square just
in two intervals of its upright sides. -/
private theorem exists_homeomorph_band {ρ : ℂ → ℂ} (hρ : ContinuousOn ρ (box (-1) 1))
    (hinj : InjOn ρ (box (-1) 1))
    (hin : ∀ z ∈ box (-1) 1, |z.re| < 1 → ρ z ∈ interior (box (-1) 1))
    (hend : ∀ z ∈ box (-1) 1, |z.re| = 1 → (ρ z).re = z.re ∧ |(ρ z).im| ≤ 1 / 2)
    (hr : ∀ y, |y| = 1 → ρ ⟨1, y⟩ = ⟨1, y / 2⟩) {ε : ℝ} (hε : |ε| = 1)
    (hl : ∀ y, |y| = 1 → ρ ⟨-1, y⟩ = ⟨-1, ε * y / 2⟩) :
    ∃ Φ : ℂ ≃ₜ ℂ, (∀ z, z ∉ interior (box (-1) 1) → Φ z = z) ∧
      Φ '' (ρ '' box (-1) 1) = box (-(1 / 2)) (1 / 2) := by
  -- the long edges of the band
  set L : ℝ → Set ℂ := fun y => (fun x : ℝ => ρ ⟨x, y⟩) '' Icc (-1) 1
  have hmem : ∀ {x y : ℝ}, x ∈ Icc (-1) 1 → |y| = 1 → (⟨x, y⟩ : ℂ) ∈ box (-1) 1 :=
    fun hx hy => ⟨hx, abs_le.1 hy.le⟩
  have hL : ∀ y, |y| = 1 → IsArc (L y) ⟨-1, ε * y / 2⟩ ⟨1, y / 2⟩ := fun y hy => by
    have h := IsArc.of_Icc (γ := fun x : ℝ => ρ ⟨x, y⟩) (show (-1 : ℝ) < 1 by norm_num)
      (hρ.comp (by
        refine Continuous.continuousOn ?_
        exact equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const))
        fun x hx => hmem hx hy)
      fun x hx x' hx' h => congrArg re (hinj (hmem hx hy) (hmem hx' hy) h)
    simpa only [hr y hy, hl y hy] using h
  have hLin : ∀ y, |y| = 1 →
      L y ⊆ interior (box (-1) 1) ∪ {⟨-1, ε * y / 2⟩, ⟨1, y / 2⟩} := by
    rintro y hy _ ⟨x, hx, rfl⟩
    rcases hx.1.eq_or_lt with rfl | h1
    · exact Or.inr (Or.inl (hl y hy))
    rcases hx.2.eq_or_lt with rfl | h2
    · exact Or.inr (Or.inr (hr y hy))
    exact Or.inl (hin _ (hmem hx hy) (abs_lt.2 ⟨h1, h2⟩))
  have hdisj : Disjoint (L 1) (L (-1)) := disjoint_left.2 <| by
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', h⟩
    have := congrArg im (hinj (hmem hx' (by simp)) (hmem hx (by simp)) h)
    norm_num at this
  have hε' : -ε / 2 ∈ Ioo (-1 : ℝ) 1 ∧ ε / 2 ∈ Ioo (-1 : ℝ) 1 := by
    have := abs_le.1 hε.le
    constructor <;> constructor <;> linarith
  -- the upper edge is straightened, and the lower one stays on one side of it
  obtain ⟨Φ, hΦ, hΦL⟩ := exists_homeomorph_segment (a := -1) (b := 1) (L := L 1)
    (by simpa using hε'.2) (y' := 1 / 2) (by norm_num) (hL 1 (by simp)) (hLin 1 (by simp))
  have hbox : ∀ z ∈ L (-1), Φ z ∈ box (-1) 1 := fun z hz => by
    rcases hLin (-1) (by simp) hz with h | h
    · exact interior_subset (apply_mem_of_forall hΦ h)
    · have hz1 : z ∈ frontier (box (-1) 1) := mem_frontier_box.2 <| by
        rcases h with rfl | rfl
        · exact ⟨⟨by simp, by constructor <;> linarith [hε'.2.1, hε'.2.2]⟩, by simp⟩
        · exact ⟨⟨by simp, by norm_num⟩, by simp⟩
      have := hΦ z (disjoint_right.1 disjoint_interior_frontier hz1)
      rw [this]
      exact (mem_frontier_box.1 hz1).1
  have hneg : ∀ w ∈ Φ '' L (-1), 2 * w.im < ε / 2 + 1 / 2 + w.re * (1 / 2 - ε / 2) := by
    by_contra! h
    obtain ⟨w, hw, hwp⟩ := h
    have hend1 : Φ ⟨1, -1 / 2⟩ = ⟨1, -1 / 2⟩ := hΦ _ fun h => by
      rw [interior_box] at h
      exact lt_irrefl _ h.1.2
    obtain ⟨_, ⟨z, hz, rfl⟩, h0⟩ :=
      ((hL (-1) (by simp)).isPreconnected.image Φ Φ.continuous.continuousOn).intermediate_value
        ⟨_, (hL (-1) (by simp)).right_mem, hend1⟩ hw
        (f := fun z => 2 * z.im - (ε / 2 + 1 / 2 + z.re * (1 / 2 - ε / 2)))
        (by fun_prop) (show (0 : ℝ) ∈ Icc _ _ from ⟨by norm_num; linarith, by linarith⟩)
    have : Φ z ∈ Φ '' L 1 := by
      rw [hΦL, mem_segment_iff]
      exact ⟨(hbox z hz).1, by linarith⟩
    exact disjoint_left.1 hdisj ((Φ.injective.mem_set_image).1 this) hz
  obtain rfl : ε = 1 := by
    rcases (abs_eq zero_le_one).1 hε with h | rfl
    · exact h
    have := hneg _ ⟨_, (hL (-1) (by simp)).left_mem, hΦ _ fun h => by
      rw [interior_box] at h
      exact lt_irrefl _ h.1.1⟩
    norm_num at this
  -- the lower edge is straightened below the upper one
  have hfixl : ∀ {t : ℝ}, Φ ⟨-1, t⟩ = ⟨-1, t⟩ := hΦ _ fun h => by
    rw [interior_box] at h
    exact lt_irrefl _ h.1.1
  have hfixr : ∀ {t : ℝ}, Φ ⟨1, t⟩ = ⟨1, t⟩ := hΦ _ fun h => by
    rw [interior_box] at h
    exact lt_irrefl _ h.1.2
  have hlow := (hL (-1) (by simp)).image Φ.continuous.continuousOn Φ.injective.injOn
  rw [hfixl, hfixr] at hlow
  obtain ⟨Φ', hΦ', hΦL'⟩ := exists_homeomorph_segment (a := -1) (b := 1 / 2) (by norm_num)
    (by norm_num) hlow (by
      rintro _ ⟨z, hz, rfl⟩
      rcases hLin (-1) (by simp) hz with h | rfl | rfl
      · left
        have h1 := apply_mem_of_forall hΦ h
        have h2 := hneg _ (mem_image_of_mem Φ hz)
        rw [interior_box] at h1 ⊢
        exact ⟨h1.1, h1.2.1, by linarith⟩
      · exact Or.inr (Or.inl hfixl)
      · exact Or.inr (Or.inr hfixr))
  have hsub : ∀ z, z ∉ interior (box (-1) 1) → z ∉ interior (box (-1) (1 / 2)) := fun z hz h => by
    rw [interior_box] at hz h
    exact hz ⟨h.1, h.2.1, h.2.2.trans (by norm_num)⟩
  refine ⟨Φ.trans Φ', fun z hz => ?_, ?_⟩
  · rw [Homeomorph.trans_apply, hΦ z hz, hΦ' z (hsub z hz)]
  -- the boundary of the square goes to that of the rectangle
  have hi : ∀ {a b : ℝ}, a < b → (interior (box a b)).Nonempty := fun hab => by
    obtain ⟨t, ht⟩ := exists_between hab
    rw [interior_box]
    exact ⟨⟨0, t⟩, by simp, ht⟩
  have hc : ∀ {a b : ℝ}, a < b → cell (frontier (box a b)) = box a b := fun hab =>
    cell_frontier_of_convex (convex_box _ _) (isCompact_box _ _) (hi hab)
  have h1 : (-1 : ℝ) < 1 := by norm_num
  set f : ℂ → ℂ := fun z => Φ' (Φ (ρ z))
  have key := image_cell_eq (isJordanCurve_frontier_of_convex (convex_box (-1) 1)
    (isCompact_box _ _) (hi h1)) (f := f)
    (by rw [hc h1]; exact Φ'.continuous.comp_continuousOn (Φ.continuous.comp_continuousOn hρ))
    (by rw [hc h1]; exact fun z hz w hw h => hinj hz hw (Φ.injective (Φ'.injective h)))
  have hfe : ∀ z ∈ box (-1) 1, |z.re| = 1 → f z = ρ z := fun z hz hz1 => by
    have h : ρ z ∉ interior (box (-1) 1) := fun h => by
      rw [interior_box] at h
      exact ((abs_lt.2 h.1).trans_eq hz1.symm).ne (by rw [(hend z hz hz1).1])
    simp only [f, hΦ _ h, hΦ' _ (hsub _ h)]
  have hup : ∀ w ∈ segment ℝ (⟨-1, 1 * 1 / 2⟩ : ℂ) ⟨1, 1 / 2⟩, Φ' w = w := fun w hw => by
    refine hΦ' _ fun h => ?_
    rw [interior_box] at h
    have := (mem_segment_iff.1 hw).2
    linarith [h.2.2]
  have hJ : f '' frontier (box (-1) 1) = frontier (box (-(1 / 2)) (1 / 2)) := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hz, h | h | h⟩ := mem_frontier_box.1 hz
      · have h2 := hend z hz h
        rw [hfe z hz h]
        refine mem_frontier_box.2 ⟨⟨?_, abs_le.1 h2.2⟩, Or.inl (by rw [h2.1, h])⟩
        rw [mem_preimage, h2.1]
        exact hz.1
      · have h2 : f z ∈ Φ' '' (Φ '' L (-1)) :=
          ⟨_, ⟨ρ z, ⟨z.re, hz.1, congrArg ρ (Complex.ext (w := z) rfl h.symm)⟩, rfl⟩, rfl⟩
        rw [hΦL', mem_segment_iff] at h2
        exact mem_frontier_box.2
          ⟨⟨h2.1, by constructor <;> linarith⟩, Or.inr (Or.inl (by linarith))⟩
      · have h2 : Φ (ρ z) ∈ Φ '' L 1 :=
          ⟨ρ z, ⟨z.re, hz.1, congrArg ρ (Complex.ext (w := z) rfl h.symm)⟩, rfl⟩
        rw [hΦL] at h2
        rw [show f z = Φ (ρ z) from hup _ h2]
        rw [mem_segment_iff] at h2
        exact mem_frontier_box.2
          ⟨⟨h2.1, by constructor <;> linarith⟩, Or.inr (Or.inr (by linarith))⟩
    · intro hw
      obtain ⟨hw, h | h | h⟩ := mem_frontier_box.1 hw
      · have hcont : ContinuousOn (fun y : ℝ => (ρ ⟨w.re, y⟩).im) (Icc (-1) 1) :=
          continuous_im.comp_continuousOn (hρ.comp
            (equivRealProdCLM.symm.continuous.comp
              (continuous_const.prodMk continuous_id)).continuousOn fun y hy => ⟨hw.1, hy⟩)
        obtain ⟨y, hy, h2⟩ := intermediate_value_Icc h1.le hcont (show w.im ∈ Icc _ _ by
          rcases (abs_eq zero_le_one).1 h with h | h <;> rw [h]
          · simpa [hr, neg_div] using hw.2
          · simpa [hl, neg_div] using hw.2)
        refine ⟨⟨w.re, y⟩, mem_frontier_box.2 ⟨⟨hw.1, hy⟩, Or.inl h⟩, ?_⟩
        rw [hfe ⟨w.re, y⟩ ⟨hw.1, hy⟩ h]
        exact Complex.ext (hend ⟨w.re, y⟩ ⟨hw.1, hy⟩ h).1 h2
      · have h2 : w ∈ Φ' '' (Φ '' L (-1)) := by
          rw [hΦL', mem_segment_iff]
          exact ⟨hw.1, by rw [h]; norm_num⟩
        obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩ := h2
        exact ⟨⟨x, -1⟩, mem_frontier_box.2 ⟨hmem hx (by simp), by simp⟩, rfl⟩
      · have h2 : w ∈ segment ℝ (⟨-1, 1 * 1 / 2⟩ : ℂ) ⟨1, 1 / 2⟩ :=
          mem_segment_iff.2 ⟨hw.1, by rw [h]; norm_num⟩
        have h3 := hup w h2
        rw [← hΦL] at h2
        obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := h2
        exact ⟨⟨x, 1⟩, mem_frontier_box.2 ⟨hmem hx (by simp), by simp⟩, h3⟩
  have := key.2
  rw [hc h1, hJ, hc (by norm_num)] at this
  rw [← this, image_image]
  rfl

/-- Where a set lies near the points of an open side on the line of the side only, it does so in a
strip about each smaller part of the side. -/
private theorem exists_width {D : Set ℂ} {s r : ℝ}
    (h : ∀ y, |y| ≤ r → ∀ᶠ w in 𝓝 (⟨s, y⟩ : ℂ), w ∈ D → w.re = s) :
    ∃ η > 0, ∀ w ∈ D, |w.re - s| < η → |w.im| ≤ r → w.re = s := by
  have hK : IsCompact ((fun y : ℝ => (⟨s, y⟩ : ℂ)) '' Icc (-r) r) :=
    isCompact_Icc.image (equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk continuous_id))
  have hn : {w : ℂ | w ∈ D → w.re = s} ∈ 𝓝ˢ ((fun y : ℝ => (⟨s, y⟩ : ℂ)) '' Icc (-r) r) :=
    mem_nhdsSet_iff_forall.2 <| by
      rintro _ ⟨y, hy, rfl⟩
      exact h y (abs_le.2 hy)
  obtain ⟨η, hη, hsub⟩ := (hasBasis_nhdsSet_thickening hK).mem_iff.1 hn
  refine ⟨η, hη, fun w hw hws hwr =>
    hsub (mem_thickening_iff.2 ⟨_, ⟨w.im, abs_le.1 hwr, rfl⟩, ?_⟩) hw⟩
  rwa [dist_of_im_eq (z := w) (w := ⟨s, w.im⟩) rfl, Real.dist_eq]

/-- **Sliding the ends.**  Two intervals on the upright sides of the square are moved along the
sides to their middle halves. -/
private theorem exists_slide_isotopy {D : Set ℂ}
    (hD : ∀ z : ℂ, |z.re| = 1 → |z.im| < 1 → ∀ᶠ w in 𝓝 z, w ∈ D → w.re = z.re)
    {a b a' b' : ℝ} (ha : -1 < a) (hab : a < b) (hb : b < 1) (ha' : -1 < a') (hab' : a' < b')
    (hb' : b' < 1) :
    ∃ F : ℝ → ℂ → ℂ, Continuous (fun p : ℝ × ℂ => F p.1 p.2) ∧ (∀ z, F 0 z = z) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Function.Bijective (F t)) ∧ (∀ t z, (F t z).re = z.re) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z, |z.im| < 1 → |(F t z).im| < 1) ∧
      (∀ t z, 1 ≤ |z.im| → F t z = z) ∧
      (∀ t, ∀ z ∈ D, F t z = z ∨ (|z.re| = 1 ∧ |z.im| < 1)) ∧
      (∀ x, StrictMono fun y => (F 1 ⟨x, y⟩).im) ∧
      F 1 ⟨1, a⟩ = ⟨1, -(1 / 2)⟩ ∧ F 1 ⟨1, b⟩ = ⟨1, 1 / 2⟩ ∧
      F 1 ⟨-1, a'⟩ = ⟨-1, -(1 / 2)⟩ ∧ F 1 ⟨-1, b'⟩ = ⟨-1, 1 / 2⟩ := by
  obtain ⟨r, g, hr, hg, hgm, hgr, hga, hgb⟩ := exists_slide ha hab hb
  obtain ⟨r', g', hr', hg', hgm', hgr', hga', hgb'⟩ := exists_slide ha' hab' hb'
  obtain ⟨η₁, h1, hη₁⟩ := exists_width (D := D) (s := 1) (r := r) fun y hy =>
    hD ⟨1, y⟩ (by simp) (hy.trans_lt hr)
  obtain ⟨η₂, h2, hη₂⟩ := exists_width (D := D) (s := -1) (r := r') fun y hy =>
    hD ⟨-1, y⟩ (by simp) (hy.trans_lt hr')
  set η := min 1 (min η₁ η₂)
  have hη : 0 < η := lt_min one_pos (lt_min h1 h2)
  set u : ℝ → ℝ := fun x => max 0 (1 - |x - 1| / η)
  set v : ℝ → ℝ := fun x => max 0 (1 - |x + 1| / η)
  have hu0 : ∀ x, 0 ≤ u x := fun x => le_max_left _ _
  have hv0 : ∀ x, 0 ≤ v x := fun x => le_max_left _ _
  have hu : ∀ x, u x ≠ 0 → |x - 1| < η := fun x hx => by
    by_contra! h
    exact hx (max_eq_left (sub_nonpos.2 ((one_le_div hη).2 h)))
  have hv : ∀ x, v x ≠ 0 → |x + 1| < η := fun x hx => by
    by_contra! h
    exact hx (max_eq_left (sub_nonpos.2 ((one_le_div hη).2 h)))
  have huv : ∀ x, u x + v x ≤ 1 := fun x => by
    have hu1 : u x ≤ 1 := max_le zero_le_one (sub_le_self _ (by positivity))
    have hv1 : v x ≤ 1 := max_le zero_le_one (sub_le_self _ (by positivity))
    by_cases h : u x = 0
    · rwa [h, zero_add]
    by_cases h' : v x = 0
    · rwa [h', add_zero]
    have h3 := abs_lt.1 (hu x h)
    have h4 := abs_lt.1 (hv x h')
    have : η ≤ 1 := min_le_left _ _
    linarith [h3.1, h4.2]
  set K : ℝ → ℝ → ℝ → ℝ := fun t y x => y + t * (u x * (g y - y) + v x * (g' y - y))
  have hKc : Continuous fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2 := by
    simp only [K, u, v]
    fun_prop
  have hKm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, StrictMono fun y => K t y x := fun t ht x y y' hy => by
    have h3 := hgm hy
    have h4 := hgm' hy
    have h5 : 0 ≤ t * u x := mul_nonneg ht.1 (hu0 x)
    have h6 : 0 ≤ t * v x := mul_nonneg ht.1 (hv0 x)
    have h7 : t * u x + t * v x ≤ 1 := by nlinarith [huv x, ht.1, ht.2, hu0 x, hv0 x]
    simp only [K]
    rcases h7.lt_or_eq with h7 | h7
    · nlinarith [mul_nonneg h5 (sub_nonneg.2 h3.le), mul_nonneg h6 (sub_nonneg.2 h4.le),
        mul_pos (sub_pos.2 h7) (sub_pos.2 hy)]
    · rcases h5.eq_or_lt with h5 | h5
      · nlinarith
      · nlinarith [mul_pos h5 (sub_pos.2 h3), mul_nonneg h6 (sub_nonneg.2 h4.le)]
  have hKf : ∀ t x y, 1 ≤ |y| → K t y x = y := fun t x y hy => by
    simp [K, hgr y (hr.le.trans hy), hgr' y (hr'.le.trans hy)]
  have hun : u 1 = 1 ∧ v 1 = 0 ∧ u (-1) = 0 ∧ v (-1) = 1 := by
    have h3 : u 1 = 1 := by simp [u]
    have h4 : v (-1) = 1 := by simp [v]
    exact ⟨h3, le_antisymm (by linarith [huv 1]) (hv0 1),
      le_antisymm (by linarith [huv (-1)]) (hu0 (-1)), h4⟩
  refine ⟨fun t z => ⟨z.re, K t z.im z.re⟩, ?_, fun z => by simp [K], fun t ht => ?_,
    fun t z => rfl, fun t ht z hz => ?_, fun t z hz => Complex.ext rfl (hKf t _ _ hz),
    fun t z hz => ?_, fun x => hKm 1 (right_mem_Icc.2 zero_le_one) x,
    Complex.ext rfl (by simp [K, hun, hga]), Complex.ext rfl (by simp [K, hun, hgb]),
    Complex.ext rfl (by simp [K, hun, hga']), Complex.ext rfl (by simp [K, hun, hgb'])⟩
  · exact equivRealProdCLM.symm.continuous.comp ((continuous_re.comp continuous_snd).prodMk
      (hKc.comp (by fun_prop : Continuous fun p : ℝ × ℂ => (p.1, p.2.im, p.2.re))))
  · have hsw : Function.Bijective fun z : ℂ => (⟨z.im, z.re⟩ : ℂ) :=
      Function.Involutive.bijective fun z => rfl
    exact hsw.comp ((bijective_shear (F := fun y x => K t y x)
      (hKc.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (t, p.1, p.2)))
      (hKm t ht) fun y x => hKf t x y).comp hsw)
  · have h3 := hKm t ht z.re (abs_lt.1 hz).1
    have h4 := hKm t ht z.re (abs_lt.1 hz).2
    simp only [hKf t z.re (-1) (by simp), hKf t z.re 1 (by simp)] at h3 h4
    exact abs_lt.2 ⟨h3, h4⟩
  · by_cases hz1 : |z.re| = 1 ∧ |z.im| < 1
    · exact Or.inr hz1
    refine Or.inl (Complex.ext rfl ?_)
    rcases le_or_gt 1 |z.im| with h3 | h3
    · exact hKf t _ _ h3
    have hz1 : |z.re| ≠ 1 := fun h => hz1 ⟨h, h3⟩
    have h4 : u z.re * (g z.im - z.im) = 0 := by
      by_contra! h
      refine hz1 ?_
      rw [hη₁ z hz ((hu _ (left_ne_zero_of_mul h)).trans_le
        ((min_le_right _ _).trans (min_le_left _ _))) ?_, abs_one]
      by_contra! h5
      exact h (by rw [hgr _ h5.le, sub_self, mul_zero])
    have h5 : v z.re * (g' z.im - z.im) = 0 := by
      by_contra! h
      refine hz1 ?_
      rw [hη₂ z hz ((by simpa using hv _ (left_ne_zero_of_mul h) : |z.re - -1| < η).trans_le
        ((min_le_right _ _).trans (min_le_right _ _))) ?_, abs_neg, abs_one]
      by_contra! h5
      exact h (by rw [hgr' _ h5.le, sub_self, mul_zero])
    simp [K, h4, h5]

/-- **The Alexander trick in the square.** -/
private theorem exists_shrinking {Φ : ℂ ≃ₜ ℂ} (hΦ : ∀ z, z ∉ interior (box (-1) 1) → Φ z = z) :
    ∃ F : ℝ → ℂ → ℂ, Continuous (fun p : ℝ × ℂ => F p.1 p.2) ∧ (∀ z, F 0 z = z) ∧
      (∀ z, F 1 z = Φ z) ∧ (∀ t, Function.Bijective (F t)) ∧
      (∃ C, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, dist (F t z) z ≤ C) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, z ∉ interior (box (-1) 1) → F t z = z := by
  obtain ⟨C, hC⟩ := (isCompact_box (-1) 1).exists_bound_of_continuousOn
    (f := fun z => Φ z - z) (by fun_prop)
  have hb : ∀ z, ‖Φ z - z‖ ≤ max C 0 := fun z => by
    by_cases hz : z ∈ interior (box (-1) 1)
    · exact (hC z (interior_subset hz)).trans (le_max_left _ _)
    · simp [hΦ z hz]
  let F : ℝ → ℂ → ℂ := fun t z => z + t • (Φ (t⁻¹ • z) - t⁻¹ • z)
  have hne : ∀ {t : ℝ}, t ≠ 0 → ∀ z, F t z = t • Φ (t⁻¹ • z) := fun ht z => by
    simp only [F, smul_sub, smul_smul, mul_inv_cancel₀ ht, one_smul, add_sub_cancel]
  refine ⟨F, ?_, fun z => by simp [F], fun z => by simp [F], fun t => ?_,
    ⟨max C 0, fun t ht z => ?_⟩, fun t ht z hz => ?_⟩
  · refine continuous_snd.add (continuous_iff_continuousAt.2 ?_)
    rintro ⟨t₀, x₀⟩
    rcases eq_or_ne t₀ 0 with rfl | ht
    · rw [ContinuousAt, zero_smul]
      exact Tendsto.zero_smul_isBoundedUnder_le (continuous_fst.tendsto' _ _ rfl)
        (isBoundedUnder_of ⟨max C 0, fun q => hb _⟩)
    · have hc : ContinuousAt (fun q : ℝ × ℂ => q.1⁻¹ • q.2) (t₀, x₀) :=
        (continuousAt_fst.inv₀ ht).smul continuousAt_snd
      exact continuousAt_fst.smul ((Φ.continuous.continuousAt.comp hc).sub hc)
  · rcases eq_or_ne t 0 with rfl | ht
    · rw [show F 0 = id from funext fun z => by simp [F]]
      exact Function.bijective_id
    · rw [show F t = fun z => t • Φ (t⁻¹ • z) from funext (hne ht)]
      exact ((Homeomorph.smulOfNeZero t⁻¹ (inv_ne_zero ht)).trans
        (Φ.trans (Homeomorph.smulOfNeZero t ht))).bijective
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hb _)
  · rcases ht.1.eq_or_lt with rfl | h0
    · simp [F]
    rw [hne h0.ne', hΦ _ fun h => hz ?_, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
    rw [interior_box] at h ⊢
    have key : ∀ x : ℝ, t⁻¹ * x ∈ Ioo (-1 : ℝ) 1 → x ∈ Ioo (-1 : ℝ) 1 := fun x hx => by
      rw [inv_mul_eq_div, mem_Ioo, lt_div_iff₀ h0, div_lt_iff₀ h0] at hx
      constructor <;> linarith [hx.1, hx.2, ht.2]
    exact ⟨key _ (by simpa using h.1), key _ (by simpa using h.2)⟩

/-- The statement for the plane of the complex numbers and a band whose right end is read
upwards. -/
private theorem exists_isotopy_of_strictMonoOn {D : Set ℂ}
    (hface : ∀ z ∈ D, z ∉ interior (box (-1) 1))
    (hside : ∀ z : ℂ, |z.re| = 1 → |z.im| < 1 → ∀ᶠ w in 𝓝 z, w ∈ D → w.re = z.re)
    {ρ : ℂ → ℂ} (hρ : ContinuousOn ρ (box (-1) 1)) (hinj : InjOn ρ (box (-1) 1))
    (hin : ∀ z ∈ box (-1) 1, |z.re| < 1 → ρ z ∈ interior (box (-1) 1))
    (hend : ∀ z ∈ box (-1) 1, |z.re| = 1 → (ρ z).re = z.re ∧ |(ρ z).im| < 1)
    (hmono : StrictMonoOn (fun y : ℝ => (ρ ⟨1, y⟩).im) (Icc (-1) 1)) :
    ∃ F : ℝ → ℂ → ℂ, Continuous (fun p : ℝ × ℂ => F p.1 p.2) ∧ (∀ z, F 0 z = z) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Function.Bijective (F t)) ∧
      (∃ C, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, dist (F t z) z ≤ C) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ D, F t z = z ∨
        (|z.re| = 1 ∧ |z.im| < 1 ∧ (F t z).re = z.re ∧ |(F t z).im| < 1)) ∧
      F 1 '' (ρ '' box (-1) 1) = box (-(1 / 2)) (1 / 2) := by
  have hmem : ∀ {s y : ℝ}, |s| = 1 → y ∈ Icc (-1) 1 → (⟨s, y⟩ : ℂ) ∈ box (-1) 1 :=
    fun hs hy => ⟨abs_le.1 hs.le, hy⟩
  have h1 : (-1 : ℝ) ∈ Icc (-1) 1 ∧ (1 : ℝ) ∈ Icc (-1) 1 := by simp
  have him : ∀ {s y : ℝ}, |s| = 1 → y ∈ Icc (-1) 1 → ρ ⟨s, y⟩ = ⟨s, (ρ ⟨s, y⟩).im⟩ ∧
      (ρ ⟨s, y⟩).im ∈ Ioo (-1) 1 := fun hs hy =>
    ⟨Complex.ext (hend _ (hmem hs hy) hs).1 rfl, abs_lt.1 (hend _ (hmem hs hy) hs).2⟩
  have hleft : StrictMonoOn (fun y : ℝ => (ρ ⟨-1, y⟩).im) (Icc (-1) 1) ∨
      StrictAntiOn (fun y : ℝ => (ρ ⟨-1, y⟩).im) (Icc (-1) 1) := by
    refine ContinuousOn.strictMonoOn_of_injOn_Icc' (by norm_num) ?_ fun y hy y' hy' h => ?_
    · exact continuous_im.comp_continuousOn (hρ.comp (equivRealProdCLM.symm.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn fun y hy => hmem (by simp) hy)
    · have h2 : ρ ⟨-1, y⟩ = ρ ⟨-1, y'⟩ := by
        rw [(him (by simp) hy).1, (him (by simp) hy').1]
        exact Complex.ext rfl h
      exact congrArg im (hinj (hmem (by simp) hy) (hmem (by simp) hy') h2)
  obtain ⟨ε, a, b, hε, ha, hab, hb, hval, hup, hlow⟩ : ∃ ε a b : ℝ, |ε| = 1 ∧ -1 < a ∧ a < b ∧
      b < 1 ∧ (∀ y ∈ Icc (-1) 1, (ρ ⟨-1, y⟩).im ∈ Icc a b) ∧ (ρ ⟨-1, ε⟩).im = b ∧
      (ρ ⟨-1, -ε⟩).im = a := by
    rcases hleft with h | h
    · exact ⟨1, _, _, abs_one, (him (by simp) h1.1).2.1, h h1.1 h1.2 (by norm_num),
        (him (by simp) h1.2).2.2,
        fun y hy => ⟨h.monotoneOn h1.1 hy hy.1, h.monotoneOn hy h1.2 hy.2⟩,
        rfl, rfl⟩
    · exact ⟨-1, _, _, by simp, (him (by simp) h1.2).2.1, h h1.1 h1.2 (by norm_num),
        (him (by simp) h1.1).2.2,
        fun y hy => ⟨h.antitoneOn hy h1.2 hy.2, h.antitoneOn h1.1 hy hy.1⟩,
        rfl, by rw [neg_neg]⟩
  obtain ⟨S, hSc, hS0, hSb, hSre, hSim, hSf, hSD, hSm, hSr, hSr', hSl, hSl'⟩ :=
    exists_slide_isotopy hside (him abs_one h1.1).2.1 (hmono h1.1 h1.2 (by norm_num))
      (him abs_one h1.2).2.2 ha hab hb
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hSi : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ interior (box (-1) 1), S t z ∈ interior (box (-1) 1) :=
    fun t ht z hz => by
      rw [interior_box] at hz ⊢
      exact ⟨by rw [mem_preimage, hSre]; exact hz.1, abs_lt.1 (hSim t ht z (abs_lt.2 hz.2))⟩
  have hSend : ∀ z ∈ box (-1) 1, |z.re| = 1 →
      ((S 1 ∘ ρ) z).re = z.re ∧ |((S 1 ∘ ρ) z).im| ≤ 1 / 2 := fun z hz hz1 => by
    refine ⟨(hSre _ _).trans (hend z hz hz1).1, abs_le.2 ?_⟩
    obtain ⟨x, y⟩ := z
    have h2 := (him hz1 hz.2).1
    rcases (abs_eq zero_le_one).1 hz1 with h | h <;> dsimp only at h <;> subst h
    · have h3 := (hSm 1).monotone (hmono.monotoneOn h1.1 hz.2 hz.2.1)
      have h4 := (hSm 1).monotone (hmono.monotoneOn hz.2 h1.2 hz.2.2)
      rw [hSr] at h3
      rw [hSr'] at h4
      rw [Function.comp_apply, h2]
      exact ⟨h3, h4⟩
    · have h3 := (hSm (-1)).monotone (hval y hz.2).1
      have h4 := (hSm (-1)).monotone (hval y hz.2).2
      rw [hSl] at h3
      rw [hSl'] at h4
      rw [Function.comp_apply, h2]
      exact ⟨h3, h4⟩
  have hSright : ∀ y, |y| = 1 → (S 1 ∘ ρ) ⟨1, y⟩ = ⟨1, y / 2⟩ := fun y hy => by
    rw [Function.comp_apply, (him abs_one (abs_le.1 hy.le)).1]
    rcases (abs_eq zero_le_one).1 hy with rfl | rfl
    · exact hSr'
    · rw [hSr]
      norm_num
  have hSleft : ∀ y, |y| = 1 → (S 1 ∘ ρ) ⟨-1, y⟩ = ⟨-1, ε * y / 2⟩ := fun y hy => by
    rw [Function.comp_apply, (him (by simp) (abs_le.1 hy.le)).1]
    have h2 : ε * ε = 1 := by
      rw [← abs_mul_abs_self, hε, one_mul]
    rcases (abs_eq_abs.1 (hy.trans hε.symm)) with rfl | rfl
    · rw [hup, hSl', h2]
    · rw [hlow, hSl, mul_neg, h2, neg_div]
  obtain ⟨Φ, hΦ, hΦρ⟩ := exists_homeomorph_band (ρ := S 1 ∘ ρ)
    ((hSc.comp (by fun_prop : Continuous fun z : ℂ => ((1 : ℝ), z))).comp_continuousOn hρ)
    ((hSb 1 h01).injective.comp_injOn hinj) (fun z hz hz1 => hSi 1 h01 _ (hin z hz hz1))
    hSend hSright hε hSleft
  obtain ⟨A, hAc, hA0, hA1, hAb, ⟨C, hC⟩, hAf⟩ := exists_shrinking hΦ
  refine ⟨fun t z => A t (S t z), ?_, fun z => (hA0 _).trans (hS0 z),
    fun t ht => (hAb t).comp (hSb t ht), ⟨C + 2, fun t ht z => ?_⟩, fun t ht z hz => ?_, ?_⟩
  · exact hAc.comp (continuous_fst.prodMk hSc)
  · refine (dist_triangle _ (S t z) _).trans (add_le_add (hC t ht _) ?_)
    rw [dist_of_re_eq (hSre t z), Real.dist_eq]
    rcases le_or_gt 1 |z.im| with h | h
    · simp [hSf t z h]
    · have h2 := abs_lt.1 (hSim t ht z h)
      have h3 := abs_lt.1 h
      exact abs_le.2 ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩
  · rcases hSD t z hz with h | h
    · left
      beta_reduce
      rw [h]
      exact hAf t ht z (hface z hz)
    · have h2 : A t (S t z) = S t z := hAf t ht _ fun h3 => by
        rw [interior_box, mem_reProdIm, hSre] at h3
        exact (abs_lt.2 h3.1).ne h.1
      right
      beta_reduce
      rw [h2]
      exact ⟨h.1, h.2, hSre t z, hSim t ht z h.2⟩
  · rw [← hΦρ, image_image, image_image]
    exact image_congr fun z _ => hA1 _

/-- The statement for the plane of the complex numbers. -/
private theorem exists_isotopy_band {D : Set ℂ} (hface : ∀ z ∈ D, z ∉ interior (box (-1) 1))
    (hside : ∀ z : ℂ, |z.re| = 1 → |z.im| < 1 → ∀ᶠ w in 𝓝 z, w ∈ D → w.re = z.re)
    {ρ : ℂ → ℂ} (hρ : ContinuousOn ρ (box (-1) 1)) (hinj : InjOn ρ (box (-1) 1))
    (hin : ∀ z ∈ box (-1) 1, |z.re| < 1 → ρ z ∈ interior (box (-1) 1))
    (hend : ∀ z ∈ box (-1) 1, |z.re| = 1 → (ρ z).re = z.re ∧ |(ρ z).im| < 1) :
    ∃ F : ℝ → ℂ → ℂ, Continuous (fun p : ℝ × ℂ => F p.1 p.2) ∧ (∀ z, F 0 z = z) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Function.Bijective (F t)) ∧
      (∃ C, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, dist (F t z) z ≤ C) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ D, F t z = z ∨
        (|z.re| = 1 ∧ |z.im| < 1 ∧ (F t z).re = z.re ∧ |(F t z).im| < 1)) ∧
      F 1 '' (ρ '' box (-1) 1) = box (-(1 / 2)) (1 / 2) := by
  have hmem : ∀ {y : ℝ}, y ∈ Icc (-1) 1 → (⟨1, y⟩ : ℂ) ∈ box (-1) 1 := fun hy => ⟨by simp, hy⟩
  have hright : StrictMonoOn (fun y : ℝ => (ρ ⟨1, y⟩).im) (Icc (-1) 1) ∨
      StrictAntiOn (fun y : ℝ => (ρ ⟨1, y⟩).im) (Icc (-1) 1) := by
    refine ContinuousOn.strictMonoOn_of_injOn_Icc' (by norm_num) ?_ fun y hy y' hy' h => ?_
    · exact continuous_im.comp_continuousOn (hρ.comp (equivRealProdCLM.symm.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn fun y hy => hmem hy)
    · exact congrArg im (hinj (hmem hy) (hmem hy') (Complex.ext
        ((hend _ (hmem hy) (by simp)).1.trans (hend _ (hmem hy') (by simp)).1.symm) h))
  rcases hright with h | h
  · exact exists_isotopy_of_strictMonoOn hface hside hρ hinj hin hend h
  -- otherwise the band is read downwards
  have hconj : ∀ z ∈ box (-1) 1, star z ∈ box (-1) 1 := fun z hz =>
    ⟨hz.1, by simpa using hz.2.2, by simpa using neg_le_of_neg_le hz.2.1⟩
  have himg : star '' box (-1) 1 = box (-1) 1 :=
    Subset.antisymm (image_subset_iff.2 hconj) fun z hz => ⟨star z, hconj z hz, star_star z⟩
  have hmono : StrictMonoOn (fun y : ℝ => ((ρ ∘ star) ⟨1, y⟩).im) (Icc (-1) 1) :=
    fun y hy y' hy' hyy => h ⟨by linarith [hy'.2], by linarith [hy'.1]⟩
      ⟨by linarith [hy.2], by linarith [hy.1]⟩ (neg_lt_neg hyy)
  obtain ⟨F, h1, h2, h3, h4, h5, h6⟩ := exists_isotopy_of_strictMonoOn hface hside (ρ := ρ ∘ star)
    (hρ.comp continuous_star.continuousOn hconj)
    (hinj.comp star_injective.injOn hconj) (fun z hz hz1 => hin _ (hconj z hz) hz1)
    (fun z hz hz1 => hend _ (hconj z hz) hz1) hmono
  refine ⟨F, h1, h2, h3, h4, h5, ?_⟩
  rwa [image_comp, himg] at h6

/-- **A band across a square is straightened** by an isotopy of the plane that moves a closed set
off the open square along the two sides of the square at most, if near them the set lies on their
lines.  The band runs from one upright side to the other one through the open square. -/
theorem exists_isotopy_straight_band {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hface : ∀ x ∈ D, ¬ (|x 0| < 1 ∧ |x 1| < 1))
    (hside : ∀ x : EuclideanSpace ℝ (Fin 2), |x 0| = 1 → |x 1| < 1 →
      ∀ᶠ y in 𝓝 x, y ∈ D → y 0 = x 0)
    {ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hρ : ContinuousOn ρ Knot.unitSquare) (hinj : InjOn ρ Knot.unitSquare)
    (hin : ∀ z ∈ Knot.unitSquare, |z 0| < 1 → |ρ z 0| < 1 ∧ |ρ z 1| < 1)
    (hend : ∀ z ∈ Knot.unitSquare, |z 0| = 1 → ρ z 0 = z 0 ∧ |ρ z 1| < 1) :
    ∃ χ : ℝ → EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => χ p.1 p.2) ∧ (∀ x, χ 0 x = x) ∧
      (∃ C, ∀ t x, dist (χ t x) x ≤ C) ∧
      (∀ t, ∀ x ∈ D, χ t x = x ∨
        (|x 0| = 1 ∧ |x 1| < 1 ∧ χ t x 0 = x 0 ∧ |χ t x 1| < 1)) ∧
      χ 1 '' (ρ '' Knot.unitSquare) = {x | |x 0| ≤ 1 ∧ |x 1| ≤ 1 / 2} := by
  set e := Complex.orthonormalBasisOneI.repr
  have he0 : ∀ z : ℂ, e z 0 = z.re := fun z => by simp [e]
  have he1 : ∀ z : ℂ, e z 1 = z.im := fun z => by simp [e]
  have he0' : ∀ x, (e.symm x).re = x 0 := fun x => by rw [← he0, e.apply_symm_apply]
  have he1' : ∀ x, (e.symm x).im = x 1 := fun x => by rw [← he1, e.apply_symm_apply]
  have hsq : ∀ z, z ∈ box (-1) 1 ↔ e z ∈ Knot.unitSquare := fun z => by
    simp [Knot.unitSquare, mem_reProdIm, he0, he1, abs_le]
  obtain ⟨F, hFc, hF0, hFb, ⟨C, hC⟩, hFD, hF1⟩ := exists_isotopy_band (D := e ⁻¹' D)
    (ρ := fun z => e.symm (ρ (e z))) (fun z hz h => hface _ hz (by
      rw [interior_box] at h
      rw [he0, he1]
      exact ⟨abs_lt.2 h.1, abs_lt.2 h.2⟩))
    (fun z hz hz1 => by
      filter_upwards [e.continuous.continuousAt.eventually
        (hside (e z) (by rwa [he0]) (by rwa [he1]))] with w hw hwD
      simpa only [he0] using hw hwD)
    (e.symm.continuous.comp_continuousOn (hρ.comp e.continuous.continuousOn fun z hz =>
      (hsq z).1 hz))
    (fun z hz w hw h => e.injective (hinj ((hsq z).1 hz) ((hsq w).1 hw) (e.symm.injective h)))
    (fun z hz hz1 => by
      rw [interior_box]
      have := hin _ ((hsq z).1 hz) (by rwa [he0])
      exact ⟨by rw [mem_preimage, he0']; exact abs_lt.1 this.1,
        by rw [mem_preimage, he1']; exact abs_lt.1 this.2⟩)
    (fun z hz hz1 => by
      rw [he0', he1', ← he0 z]
      exact hend _ ((hsq z).1 hz) (by rwa [he0]))
  set τ : ℝ → ℝ := fun t => projIcc 0 1 zero_le_one t
  have hτ : ∀ t, τ t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc 0 1 zero_le_one t).2
  have hτc : Continuous τ := continuous_subtype_val.comp continuous_projIcc
  have hFt : ∀ t, Continuous (F t) := fun t =>
    hFc.comp (by fun_prop : Continuous fun z : ℂ => (t, z))
  choose f hf using fun t => exists_homeomorph_of_bijective (hFt (τ t)) (hFb (τ t) (hτ t))
  have hχ : ∀ t x, ((e.symm.toHomeomorph.trans (f t)).trans e.toHomeomorph) x =
      e (F (τ t) (e.symm x)) := fun t x => congrArg e (hf t _)
  refine ⟨fun t => (e.symm.toHomeomorph.trans (f t)).trans e.toHomeomorph, ?_, fun x => ?_,
    ⟨C, fun t x => ?_⟩, fun t x hx => ?_, ?_⟩
  · simp only [hχ]
    exact e.continuous.comp (hFc.comp
      ((hτc.comp continuous_fst).prodMk (e.symm.continuous.comp continuous_snd)))
  · rw [hχ, show τ 0 = 0 by simp [τ], hF0, e.apply_symm_apply]
  · rw [hχ, ← e.symm.dist_map, e.symm_apply_apply]
    exact hC _ (hτ t) _
  · rw [hχ, he0, he1, ← he0' x, ← he1' x]
    exact (hFD _ (hτ t) (e.symm x) (by simpa using hx)).imp
      (fun h => by rw [h, e.apply_symm_apply]) id
  · have hbox : e '' box (-1) 1 = Knot.unitSquare := by
      ext x
      refine ⟨?_, fun hx => ⟨e.symm x, (hsq _).2 (by rwa [e.apply_symm_apply]), by simp⟩⟩
      rintro ⟨z, hz, rfl⟩
      exact (hsq z).1 hz
    have h1 : τ 1 = 1 := by simp [τ]
    rw [← hbox, image_congr fun x _ => hχ 1 x, h1, image_image, image_image]
    have h2 : (fun z => e (F 1 (e.symm (ρ (e z))))) '' box (-1) 1 =
        e '' box (-(1 / 2)) (1 / 2) := by
      rw [← hF1, image_image, image_image]
    rw [h2]
    ext x
    simp only [e.image_eq_preimage_symm, mem_preimage, mem_reProdIm, he0', he1', mem_Icc, abs_le,
      mem_ofPred_eq]

end FurtherProofs.DiscPair
