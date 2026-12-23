/-
The sides of the arcs of crossing curves and the regions next to them.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realisable.Picture

/-!
# The two sides of an arc

The strip of an end stays on one side of its arc, since the charts along the arc agree on the
upper side, and near a crossing that side is the corner of the end.  So the strips of the two ends
of an arc are on opposite sides, and the regions next to an arc are those of their corners.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsUpperStrip`: the strip of an end is on the upper side.
* `FloerTheory.BorderedUniqueness.cornerRegion`: the region of a corner.

## Main results

* `FloerTheory.BorderedUniqueness.IsCodePicture.eventually_ray`: the sides near a crossing.
* `FloerTheory.BorderedUniqueness.IsCodePicture.isUpperStrip_edge`: the opposite sides.
* `FloerTheory.BorderedUniqueness.IsCodePicture.eventually_region`: the regions next to an arc.
-/

noncomputable section

open Set Filter Topology Function Metric HeegaardFloer

namespace FloerTheory.BorderedUniqueness

variable {m : ℕ} {S : Type*} [TopologicalSpace S] {κ : Type*} {K : κ → Circle → S}
  {own : Fin m × ZMod 4 → κ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {pt : Fin m → S}
  {c : Fin m → OpenPartialHomeomorph S ℂ} {strip : Fin m × ZMod 4 → ℝ → ℝ → S}
  {side : S → OpenPartialHomeomorph S ℂ}

/-- At the middle of the arc of `d` its strip is on the upper side. -/
def IsUpperStrip (strip : Fin m × ZMod 4 → ℝ → ℝ → S)
    (side : S → OpenPartialHomeomorph S ℂ) (d : Fin m × ZMod 4) : Prop :=
  ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < (side (strip d (1 / 2) 0) (strip d (1 / 2) s)).im

/-- The region of a corner off the curves. -/
def cornerRegion (K : κ → Circle → S) (c : Fin m → OpenPartialHomeomorph S ℂ)
    (d : Fin m × ZMod 4) : Set S :=
  connectedComponentIn (curvePoints K)ᶜ
    ((c d.1).symm ((1 + Complex.I) / 4 * Complex.I ^ d.2.val))

/-- The point of a corner that names its region is in its quarter. -/
theorem middle_mem_sector (j : ZMod 4) : (1 + Complex.I) / 4 * Complex.I ^ j.val ∈ sector j := by
  have e : ∀ n : ℕ, Complex.I ^ n * (-Complex.I) ^ n = 1 := fun n => by
    rw [← mul_pow]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one, norm_div, Complex.norm_ofNat,
      div_lt_one four_pos]
    exact (norm_add_le _ _).trans_lt (by simp; norm_num)
  all_goals rw [mul_assoc, e, mul_one]; simp

/-- A quarter and the one before it are the two sides of the radius between them. -/
theorem turned_pred (z : ℂ) (j : ZMod 4) :
    (z * (-Complex.I) ^ (j - 1).val).re = -(z * (-Complex.I) ^ j.val).im ∧
      (z * (-Complex.I) ^ (j - 1).val).im = (z * (-Complex.I) ^ j.val).re := by
  have h4 := (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3)
  rcases h4 j with rfl | rfl | rfl | rfl <;>
    simp [show (0 : ZMod 4) - 1 = 3 by decide, show (1 : ZMod 4).val = 1 from rfl,
      show (2 : ZMod 4) - 1 = 1 by decide, show (2 : ZMod 4).val = 2 from rfl,
      show (3 : ZMod 4) - 1 = 2 by decide, show (3 : ZMod 4).val = 3 from rfl, pow_succ]

/-- A filtered radius and a point near it. -/
theorem turned_ray_add (r : ℝ) (j : ZMod 4) (w : ℂ) :
    ((r : ℂ) * Complex.I ^ j.val + w * Complex.I ^ j.val) * (-Complex.I) ^ j.val = r + w := by
  have e : Complex.I ^ j.val * (-Complex.I) ^ j.val = 1 := by rw [← mul_pow]; simp
  rw [add_mul, mul_assoc, mul_assoc, e, mul_one, mul_one]

/-- A continuous function without zeros on a preconnected set of the plane has one sign there. -/
theorem mul_pos_of_isPreconnected_prod {R : Set (ℝ × ℝ)} (hR : IsPreconnected R)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f R) (h0 : ∀ q ∈ R, f q ≠ 0) {q q' : ℝ × ℝ} (hq : q ∈ R)
    (hq' : q' ∈ R) : 0 < f q * f q' := by
  by_contra hcon
  rcases lt_or_gt_of_ne (h0 q hq) with hl | hl
  · obtain ⟨x, hx, hx'⟩ := hR.intermediate_value hq hq' hf
      ⟨hl.le, by nlinarith [not_lt.1 hcon]⟩
    exact h0 x hx hx'
  · obtain ⟨x, hx, hx'⟩ := hR.intermediate_value hq' hq hf
      ⟨by nlinarith [not_lt.1 hcon], hl.le⟩
    exact h0 x hx hx'

namespace IsCodePicture

variable (h : IsCodePicture K own edge pt c strip side)
include h

/-- A quarter at a crossing is off the curves. -/
theorem corner_subset (p : Fin m) (j : ZMod 4) :
    (c p).symm '' sector j ⊆ (curvePoints K)ᶜ := by
  rintro _ ⟨z, hz, rfl⟩ hmem
  rcases (h.axis p z (Manifold3.sector_subset_ball j hz)).1 hmem with h' | h'
  exacts [Manifold3.im_ne_zero_of_mem_sector hz h', Manifold3.re_ne_zero_of_mem_sector hz h']

/-- A quarter lies in its region. -/
theorem corner_subset_region (d : Fin m × ZMod 4) :
    (c d.1).symm '' sector d.2 ⊆ cornerRegion K c d :=
  ((Manifold3.convex_sector d.2).isPreconnected.image _ ((c d.1).continuousOn_symm.mono fun _ hz =>
    h.target d.1 ▸ Manifold3.sector_subset_ball d.2 hz)).subset_connectedComponentIn
      (mem_image_of_mem _ (middle_mem_sector d.2)) (h.corner_subset d.1 d.2)

/-- The strip is off the curves in the region of its corner. -/
theorem strip_mem_region (d : Fin m × ZMod 4) {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Ioc (0 : ℝ) 1) : strip d t s ∈ cornerRegion K c d := by
  have h0 := h.corner_subset_region d (h.strip_off d s hs).1
  rw [cornerRegion, connectedComponentIn_eq h0]
  exact (isPreconnected_Icc.image (fun u => strip d u s)
    ((h.strip_continuous d).comp (continuousOn_id.prodMk continuousOn_const)
      fun u hu => ⟨hu, Ioc_subset_Icc_self hs⟩)).subset_connectedComponentIn
    ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
    (by rintro _ ⟨u, hu, rfl⟩; exact (h.strip_off d s hs).2.2 u hu) ⟨t, ht, rfl⟩

/-- The next corner is in the same region. -/
theorem cornerRegion_faceNext (d : Fin m × ZMod 4) :
    cornerRegion K c (faceNext edge d) = cornerRegion K c d := by
  have h1 := h.strip_mem_region d (right_mem_Icc.2 zero_le_one) (right_mem_Ioc.2 zero_lt_one)
  have h2 := h.corner_subset_region (faceNext edge d)
    (h.strip_off d 1 (right_mem_Ioc.2 zero_lt_one)).2.1
  rw [cornerRegion] at h1 h2
  rw [cornerRegion, cornerRegion, connectedComponentIn_eq h1, connectedComponentIn_eq h2]

/-- An inner point of an arc has a rectangle of the strip in its chart off the axis. -/
theorem exists_rectangle (d : Fin m × ZMod 4) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ ε > 0, ε ≤ 1 ∧ ∀ q : ℝ × ℝ, |q.1 - t| < ε → 0 ≤ q.2 → q.2 < ε →
      q.1 ∈ Ioo (0 : ℝ) 1 ∧ strip d q.1 q.2 ∈ (side (strip d t 0)).source ∧
        (0 < q.2 → (side (strip d t 0) (strip d q.1 q.2)).im ≠ 0) := by
  obtain ⟨hmem, hnp⟩ := h.strip_mem d t ht
  obtain ⟨hsrc, -, -⟩ := h.side_centre _ ⟨hmem, hnp⟩
  have hcont : Tendsto (uncurry (strip d)) (𝓝[Icc 0 1 ×ˢ Icc 0 1] (t, 0))
      (𝓝 (strip d t 0)) :=
    h.strip_continuous d (t, 0) ⟨Ioo_subset_Icc_self ht, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    (hcont ((side (strip d t 0)).open_source.mem_nhds hsrc))
  refine ⟨min (min δ 1) (min t (1 - t)), by simp [hδ, ht.1, ht.2], le_trans (min_le_left _ _)
    (min_le_right _ _), fun q h1 h2 h3 => ?_⟩
  have hq : q.1 ∈ Ioo (0 : ℝ) 1 := by
    have a := abs_lt.1 (h1.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have b := abs_lt.1 (h1.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    exact ⟨by linarith [a.1], by linarith [b.2]⟩
  have hq2 : q.2 < 1 := h3.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hin : q ∈ ball (t, (0 : ℝ)) δ ∩ Icc 0 1 ×ˢ Icc 0 1 := by
    refine ⟨?_, Ioo_subset_Icc_self hq, h2, hq2.le⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg h2]
    exact ⟨h1.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
      h3.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  refine ⟨hq, hball hin, fun hpos him => ?_⟩
  exact (h.strip_off d q.2 ⟨hpos, hq2.le⟩).2.2 q.1 (Ioo_subset_Icc_self hq)
    (((h.side_axis _ ⟨hmem, hnp⟩ _ (hball hin)).2).2 him)

/-- The strip stays on one side along its arc. -/
theorem strip_side (d : Fin m × ZMod 4) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), strip d t s ∈ (side (strip d t 0)).source ∧
      (side (strip d t 0) (strip d t s)).im ≠ 0 ∧
      (0 < (side (strip d t 0) (strip d t s)).im ↔ IsUpperStrip strip side d) := by
  classical
  set P : ℝ → Prop := fun t =>
    ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < (side (strip d t 0) (strip d t s)).im
  set N : ℝ → Prop := fun t =>
    ∀ᶠ s in 𝓝[>] (0 : ℝ), (side (strip d t 0) (strip d t s)).im < 0
  -- near an angle the sign is one
  have key : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ᶠ t' in 𝓝 t, (P t ∧ P t') ∨ (N t ∧ N t') := by
    intro t ht
    obtain ⟨ε, hε, hε1, hrec⟩ := h.exists_rectangle d ht
    obtain ⟨hy, hy'⟩ := h.strip_mem d t ht
    set y := strip d t 0
    set R := Ioo (t - ε) (t + ε) ×ˢ Ioo (0 : ℝ) ε
    set f : ℝ × ℝ → ℝ := fun q => (side y (strip d q.1 q.2)).im
    have hR : ∀ q ∈ R, |q.1 - t| < ε ∧ 0 ≤ q.2 ∧ q.2 < ε := fun q hq =>
      ⟨abs_sub_lt_iff.2 ⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, hq.2.1.le, hq.2.2⟩
    have hc : ContinuousOn f R := by
      refine Complex.continuous_im.comp_continuousOn ((side y).continuousOn.comp
        ((h.strip_continuous d).mono fun q hq => ?_) fun q hq => ?_) <;>
        obtain ⟨h1, h2, h3⟩ := hR q hq
      · exact ⟨Ioo_subset_Icc_self (hrec q h1 h2 h3).1, h2, h3.le.trans hε1⟩
      · exact (hrec q h1 h2 h3).2.1
    have hne : ∀ q ∈ R, f q ≠ 0 := fun q hq =>
      (hrec q (hR q hq).1 (hR q hq).2.1 (hR q hq).2.2).2.2 hq.2.1
    have hq₀ : (t, ε / 2) ∈ R :=
      ⟨⟨by linarith, by linarith⟩, ⟨half_pos hε, half_lt_self hε⟩⟩
    have hsame : ∀ q ∈ R, 0 < f (t, ε / 2) * f q := fun q hq =>
      mul_pos_of_isPreconnected_prod
        (isPreconnected_Ioo.prod isPreconnected_Ioo) hc hne hq₀ hq
    filter_upwards [Metric.ball_mem_nhds t hε] with t' ht'
    rw [Metric.mem_ball, Real.dist_eq] at ht'
    -- at `t` and at `t'` the sign is that at the middle of the rectangle
    have hat : ∀ u, |u - t| < ε → (0 < f (t, ε / 2) → P u) ∧ (f (t, ε / 2) < 0 → N u) := by
      intro u hu
      obtain ⟨huI, hus, -⟩ := hrec (u, 0) hu le_rfl hε
      obtain ⟨εu, hεu, -, hrecu⟩ := h.exists_rectangle d huI
      have hlim : Tendsto (fun s => strip d u s) (𝓝[>] 0) (𝓝 (strip d u 0)) := by
        have := ((h.strip_continuous d).comp (continuousOn_const.prodMk continuousOn_id)
          fun s hs => ⟨Ioo_subset_Icc_self huI, hs⟩ : ContinuousOn (fun s => strip d u s) (Icc 0 1))
          0 (left_mem_Icc.2 zero_le_one)
        exact this.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))
      have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
          (0 < (side (strip d u 0) (strip d u s)).im ↔ 0 < f (u, s)) ∧
            (side (strip d u 0) (strip d u s)).im ≠ 0 ∧ 0 < f (t, ε / 2) * f (u, s) := by
        filter_upwards [hlim.eventually (h.side_coherent y ⟨hy, hy'⟩ _
          ⟨hus, (h.strip_mem d u huI).1⟩), Ioo_mem_nhdsGT hεu, Ioo_mem_nhdsGT hε] with s h1 h2 h3
        refine ⟨h1, (hrecu (u, s) (by simpa using hεu) h2.1.le h2.2).2.2 h2.1, hsame _ ?_⟩
        exact ⟨by constructor <;> linarith [(abs_sub_lt_iff.1 hu).1, (abs_sub_lt_iff.1 hu).2], h3⟩
      constructor <;> intro hsign <;> filter_upwards [hev] with s ⟨h1, h2, h3⟩
      · exact h1.2 ((pos_iff_pos_of_mul_pos h3).1 hsign)
      · exact lt_of_le_of_ne (not_lt.1 fun hpos =>
          hsign.not_gt ((pos_iff_pos_of_mul_pos h3).2 (h1.1 hpos))) h2
    rcases lt_or_gt_of_ne (hne _ hq₀) with hlt | hgt
    · exact .inr ⟨(hat t (by simpa using hε)).2 hlt, (hat t' ht').2 hlt⟩
    · exact .inl ⟨(hat t (by simpa using hε)).1 hgt, (hat t' ht').1 hgt⟩
  have hPN : ∀ t, P t → ¬N t := fun t hP hN => by
    obtain ⟨s, h1, h2⟩ := (hP.and hN).exists
    exact lt_asymm h1 h2
  have hconst : P t ↔ P (1 / 2) := by
    have hloc : ContinuousOn (fun t => decide (P t)) (Ioo 0 1) := fun u hu =>
      (continuousWithinAt_const (b := decide (P u))).congr_of_eventuallyEq
        (nhdsWithin_le_nhds ((key u hu).mono fun u' hu' => decide_eq_decide.2 <| by
          rcases hu' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          exacts [iff_of_true h2 h1, iff_of_false (fun h' => hPN _ h' h2) fun h' => hPN _ h' h1]))
        rfl
    exact decide_eq_decide.1
      (isPreconnected_Ioo.constant hloc ht ⟨by norm_num, by norm_num⟩)
  obtain ⟨ε, hε, -, hrec⟩ := h.exists_rectangle d ht
  have hPt : P t ∨ N t := (key t ht).self_of_nhds.imp And.left And.left
  have hsrc : ∀ᶠ s in 𝓝[>] (0 : ℝ), strip d t s ∈ (side (strip d t 0)).source ∧
      (side (strip d t 0) (strip d t s)).im ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsGT hε] with s hs
    exact ⟨(hrec (t, s) (by simpa using hε) hs.1.le hs.2).2.1,
      (hrec (t, s) (by simpa using hε) hs.1.le hs.2).2.2 hs.1⟩
  rcases hPt with hP | hN
  · filter_upwards [hsrc, hP] with s hs hs'
    exact ⟨hs.1, hs.2, iff_of_true hs' (hconst.1 hP)⟩
  · filter_upwards [hsrc, hN] with s hs hs'
    exact ⟨hs.1, hs.2, iff_of_false hs'.not_gt fun h' => hPN t (hconst.2 h') hN⟩

/-- In a crossing chart the beginning of a strip is in the corner of its end. -/
theorem exists_strip_sector (d : Fin m × ZMod 4) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) δ, ∀ s ∈ Ioc (0 : ℝ) δ,
      strip d t s ∈ (c d.1).source ∧ c d.1 (strip d t s) ∈ sector d.2 := by
  have hlim : Tendsto (uncurry (strip d)) (𝓝[Icc 0 1 ×ˢ Icc 0 1] ((0 : ℝ), 0))
      (𝓝 (pt d.1)) := by
    have := h.strip_continuous d (0, 0) ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
    rwa [ContinuousWithinAt, show uncurry (strip d) ((0 : ℝ), (0 : ℝ)) = pt d.1 from
      (h.strip_ends d).1] at this
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    (hlim ((c d.1).open_source.mem_nhds (h.pt_mem_source d.1).1))
  set δ' := min δ 1 / 2
  have hm := lt_min hδ one_pos
  have hδ' : δ' ∈ Ioc (0 : ℝ) 1 ∧ δ' < δ := by
    simp only [δ']
    exact ⟨⟨half_pos hm, by linarith [min_le_right δ 1]⟩, by linarith [min_le_left δ 1]⟩
  have hin : ∀ q ∈ Icc 0 δ' ×ˢ Ioc 0 δ', strip d q.1 q.2 ∈ (c d.1).source ∧
      q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun q hq => by
    have hI : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨⟨hq.1.1, hq.1.2.trans hδ'.1.2⟩, hq.2.1.le, hq.2.2.trans hδ'.1.2⟩
    refine ⟨hball ⟨?_, hI⟩, hI⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      abs_of_nonneg hq.1.1, abs_of_nonneg hq.2.1.le]
    exact ⟨hq.1.2.trans_lt hδ'.2, hq.2.2.trans_lt hδ'.2⟩
  set G := (fun q : ℝ × ℝ => c d.1 (strip d q.1 q.2)) '' (Icc 0 δ' ×ˢ Ioc 0 δ')
  have hG : IsPreconnected G :=
    (isPreconnected_Icc.prod isPreconnected_Ioc).image _ ((c d.1).continuousOn.comp
      ((h.strip_continuous d).mono fun q hq => (hin q hq).2) fun q hq => (hin q hq).1)
  have hoff : ∀ z ∈ G, z ∈ ball (0 : ℂ) 1 ∧ z.re ≠ 0 ∧ z.im ≠ 0 := by
    rintro _ ⟨q, hq, rfl⟩
    have hb := h.target d.1 ▸ (c d.1).map_source (hin q hq).1
    have hno : ¬((c d.1 (strip d q.1 q.2)).im = 0 ∨ (c d.1 (strip d q.1 q.2)).re = 0) := fun h' =>
      (h.strip_off d q.2 ⟨hq.2.1, (hin q hq).2.2.2⟩).2.2 q.1 (hin q hq).2.1
        ((c d.1).left_inv (hin q hq).1 ▸ (h.axis d.1 _ hb).2 h')
    exact ⟨hb, fun h' => hno (.inr h'), fun h' => hno (.inl h')⟩
  obtain ⟨z, hz, hze⟩ := (h.strip_off d δ' hδ'.1).1
  have h₀ : c d.1 (strip d 0 δ') ∈ sector d.2 := by
    rw [← hze, (h.symm_mem (Manifold3.sector_subset_ball _ hz)).2]
    exact hz
  refine ⟨δ', hδ'.1, fun t ht s hs => ⟨(hin (t, s) ⟨ht, hs⟩).1,
    Manifold3.subset_sector_of_isPreconnected hG (fun z hz => (hoff z hz).1)
      (fun z hz => (hoff z hz).2.1) (fun z hz => (hoff z hz).2.2)
      ⟨(0, δ'), ⟨left_mem_Icc.2 hδ'.1.1.le, right_mem_Ioc.2 hδ'.1.1⟩, rfl⟩ h₀
      ⟨(t, s), ⟨ht, hs⟩, rfl⟩⟩⟩

/-- **Near a crossing the side of the strip is the corner of its end.** -/
theorem eventually_ray (d : Fin m × ZMod 4) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 ∧
      (c d.1).symm (r * Complex.I ^ d.2.val) ∈ arcSet strip d ∧
      ∀ᶠ x in 𝓝 ((c d.1).symm (r * Complex.I ^ d.2.val)), x ∉ curvePoints K →
        x ∈ (c d.1).source ∧
        ((0 < (side ((c d.1).symm (r * Complex.I ^ d.2.val)) x).im ↔ IsUpperStrip strip side d) →
          c d.1 x ∈ sector d.2) ∧
        (¬(0 < (side ((c d.1).symm (r * Complex.I ^ d.2.val)) x).im ↔
            IsUpperStrip strip side d) → c d.1 x ∈ sector (d.2 - 1)) := by
  obtain ⟨δ, hδ, hsec⟩ := h.exists_strip_sector d
  obtain ⟨r₀, hr₀, hrad⟩ := h.exists_radius_subset_image d hδ.1
  filter_upwards [Ioo_mem_nhdsGT hr₀.1] with r hr
  have hr1 : r < 1 := hr.2.trans_le hr₀.2
  obtain ⟨t, ht, hte⟩ := hrad r hr
  have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  set z₀ : ℂ := r * Complex.I ^ d.2.val
  set y := (c d.1).symm z₀
  have hte' : strip d t 0 = y := hte
  have hyI := h.strip_mem d t htI
  rw [hte'] at hyI
  refine ⟨hr1, ⟨t, htI, hte⟩, ?_⟩
  obtain ⟨hys, hy0, -⟩ := h.side_centre y hyI
  have hz₀ : z₀ ∈ ball (0 : ℂ) 1 := ray_mem_ball ⟨hr.1, hr1⟩ d.2
  -- the chart along the arc read in the chart at the crossing
  set g : ℂ → ℂ := fun w => z₀ + w * Complex.I ^ d.2.val
  have hg : Continuous g := by fun_prop
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.1
    (hg.continuousAt.preimage_mem_nhds (x := 0) (t := ball (0 : ℂ) 1 ∩
      (c d.1).symm ⁻¹' (side y).source ∩ {z | 0 < (z * (-Complex.I) ^ d.2.val).re}) <| by
      rw [show g 0 = z₀ by simp [g]]
      refine Filter.inter_mem (Filter.inter_mem (isOpen_ball.mem_nhds hz₀) ?_) ?_
      · exact ((c d.1).continuousAt_symm (h.target d.1 ▸ hz₀)).preimage_mem_nhds
          ((side y).open_source.mem_nhds hys)
      · refine (isOpen_lt continuous_const (by fun_prop)).mem_nhds ?_
        show 0 < ((r : ℂ) * Complex.I ^ d.2.val * (-Complex.I) ^ d.2.val).re
        exact (ray_turned hr.1 d.2 d.2).2.2 rfl)
  set T : ℂ → ℂ := fun w => side y ((c d.1).symm (g w))
  have hdata : ∀ w ∈ ball (0 : ℂ) ρ, g w ∈ ball (0 : ℂ) 1 ∧
      (c d.1).symm (g w) ∈ (side y).source ∧ (g w * (-Complex.I) ^ d.2.val).re = r + w.re ∧
        (g w * (-Complex.I) ^ d.2.val).im = w.im ∧ 0 < r + w.re := fun w hw => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hsub hw
    have e := turned_ray_add r d.2 w
    have hre : (g w * (-Complex.I) ^ d.2.val).re = r + w.re := by
      show ((z₀ + w * Complex.I ^ d.2.val) * _).re = _; rw [e]; simp
    refine ⟨h1, h2, hre, ?_, hre ▸ h3⟩
    show ((z₀ + w * Complex.I ^ d.2.val) * _).im = _; rw [e]; simp
  have hTaxis : ∀ w ∈ ball (0 : ℂ) ρ, (T w).im = 0 ↔ w.im = 0 := fun w hw => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hdata w hw
    rw [← (h.side_axis y hyI _ h2).2, h.axis d.1 _ h1]
    constructor
    · intro h'
      have hturn : (g w * (-Complex.I) ^ d.2.val).im = 0 ∨
          (g w * (-Complex.I) ^ d.2.val).re = 0 := by
        have h4' := (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) d.2
        rcases h4' with e | e | e | e <;> rw [e] <;>
          simp [show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
            show (3 : ZMod 4).val = 3 from rfl, pow_succ] <;> tauto
      rw [h3, h4] at hturn
      exact hturn.resolve_right h5.ne'
    · intro h'
      rw [h'] at h4
      have e' : g w = ((r + w.re : ℝ) : ℂ) * Complex.I ^ d.2.val := by
        simp only [g, z₀, Complex.ofReal_add, add_mul]
        rw [show w = (w.re : ℂ) from Complex.ext rfl (by simp [h'])]
        simp
      have hlt : r + w.re < 1 := by
        rw [e', mem_ball_zero_iff, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one,
          Complex.norm_real, Real.norm_of_nonneg h5.le] at h1
        exact h1
      exact (h.axis d.1 _ h1).1 (e' ▸ h.ray_mem_curvePoints d.1 d.2 ⟨h5, hlt⟩)
  have hTc : ContinuousOn T (ball 0 ρ) := by
    refine (side y).continuousOn.comp ((c d.1).continuousOn_symm.comp hg.continuousOn ?_) ?_
    · exact fun w hw => by rw [h.target]; exact (hdata w hw).1
    · exact fun w hw => (hdata w hw).2.1
  have hopen : T '' ball 0 ρ ∈ 𝓝 0 := by
    have hI : (Complex.I : ℂ) ^ d.2.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    have h1 : IsOpen (g '' ball 0 ρ) :=
      ((Homeomorph.mulRight₀ _ hI).trans (Homeomorph.addLeft z₀)).isOpenMap _ isOpen_ball
    have h2 : IsOpen ((c d.1).symm '' (g '' ball 0 ρ)) :=
      (c d.1).symm.isOpen_image_of_subset_source h1
        (by rintro _ ⟨w, hw, rfl⟩; rw [(c d.1).symm_source, h.target]; exact (hdata w hw).1)
    have h3 : IsOpen (side y '' ((c d.1).symm '' (g '' ball 0 ρ))) :=
      (side y).isOpen_image_of_subset_source h2
        (by rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact (hdata w hw).2.1)
    rw [show T '' ball 0 ρ = side y '' ((c d.1).symm '' (g '' ball 0 ρ)) by
      simp only [image_image]; rfl]
    refine h3.mem_nhds ⟨y, ⟨z₀, ⟨0, mem_ball_self hρ, by simp [g]⟩, rfl⟩, hy0⟩
  obtain ⟨e, he, hsign⟩ := FloerAnalysis.CornerChart.exists_sign_of_axis hρ hTc hopen
    Complex.imCLM (v := Complex.I) Complex.I_im hTaxis
  -- the coordinate near the point
  set w : S → ℂ := fun x => (c d.1 x - z₀) * (-Complex.I) ^ d.2.val
  have hgw : ∀ x, g (w x) = c d.1 x := fun x => by
    simp only [g, w, mul_assoc, show (-Complex.I) ^ d.2.val * Complex.I ^ d.2.val = 1 by
      rw [← mul_pow]; simp, mul_one, add_sub_cancel]
  have hcy : y ∈ (c d.1).source ∧ c d.1 y = z₀ := h.symm_mem hz₀
  have hwy : ∀ᶠ x in 𝓝 y, x ∈ (c d.1).source ∧ w x ∈ ball (0 : ℂ) ρ := by
    refine ((c d.1).open_source.eventually_mem hcy.1).and ?_
    have : Tendsto w (𝓝 y) (𝓝 0) := by
      have := (((c d.1).continuousAt hcy.1).sub (continuousAt_const (y := z₀))).mul
        (continuousAt_const (y := ((-Complex.I) ^ d.2.val : ℂ)))
      simpa [w, hcy.2, Pi.mul_def, Pi.sub_def] using this.tendsto
    exact this.eventually (ball_mem_nhds 0 hρ)
  -- the sign of the coordinate is that of the strip
  have hup : (e = 1 ↔ IsUpperStrip strip side d) := by
    have hlim : Tendsto (fun s => strip d t s) (𝓝[>] 0) (𝓝 y) := by
      have := ((h.strip_continuous d).comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs => ⟨Ioo_subset_Icc_self htI, hs⟩ : ContinuousOn (fun s => strip d t s) (Icc 0 1))
        0 (left_mem_Icc.2 zero_le_one)
      rw [ContinuousWithinAt] at this
      simp only [Function.comp_def, uncurry, id, hte'] at this
      exact this.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))
    obtain ⟨s, ⟨hsrc, hne, hiff⟩, hwρ, hs⟩ :=
      ((h.strip_side d htI).and ((hlim.eventually hwy).and
        (Ioo_mem_nhdsGT hδ.1))).exists
    rw [hte'] at hiff
    have hsec' := (hsec t ⟨ht.1.le, (ht.2.trans_le (min_le_left _ _)).le⟩ s
      ⟨hs.1, hs.2.le⟩).2
    set u := w (strip d t s)
    obtain ⟨-, -, hre, him, -⟩ := hdata u hwρ.2
    rw [hgw] at hre him
    have hupos : 0 < u.im := him ▸ hsec'.2.2
    have hT : T u = side y (strip d t s) := by
      simp only [T, u, hgw, (c d.1).left_inv hwρ.1]
    have hs' := hsign u hwρ.2 hupos.ne'
    simp only [Complex.imCLM_apply, hT] at hs'
    rw [← hiff]
    rcases he with rfl | rfl
    · simp only [Int.cast_one, one_mul] at hs'
      exact iff_of_true rfl ((pos_iff_pos_of_mul_pos hs').1 hupos)
    · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_pos] at hs'
      exact iff_of_false (by norm_num) fun h' => absurd (mul_pos hupos h') hs'.not_gt
  filter_upwards [hwy] with x ⟨hxs, hxρ⟩ hxΓ
  obtain ⟨hb, -, hre, him, hpos⟩ := hdata (w x) hxρ
  rw [hgw] at hb hre him
  have hT : T (w x) = side y x := by simp only [T, hgw, (c d.1).left_inv hxs]
  have hw0 : (w x).im ≠ 0 := fun h' => by
    have h0 := (hTaxis _ hxρ).2 h'
    rw [hT] at h0
    have hxsrc : x ∈ (side y).source := by
      have := (hdata (w x) hxρ).2.1
      rwa [hgw, (c d.1).left_inv hxs] at this
    exact hxΓ ((h.side_axis y hyI x hxsrc).2.2 h0)
  have hs' := hsign (w x) hxρ hw0
  simp only [Complex.imCLM_apply, hT] at hs'
  -- the two quarters are the signs of the coordinate
  have hpos' : (0 < (side y x).im ↔ IsUpperStrip strip side d) ↔ 0 < (w x).im := by
    rw [← hup]
    rcases he with rfl | rfl
    · simp only [Int.cast_one, one_mul] at hs'
      simp [pos_iff_pos_of_mul_pos hs']
    · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_pos] at hs'
      rcases mul_neg_iff.1 hs' with ⟨a, b⟩ | ⟨a, b⟩ <;>
        simp [a, b, a.not_gt, b.not_gt, show ¬((-1 : ℤ) = 1) by norm_num]
  have hnorm : ‖c d.1 x‖ < 1 := mem_ball_zero_iff.1 hb
  refine ⟨hxs, fun hh => ⟨hnorm, hre ▸ hpos, him ▸ hpos'.1 hh⟩, fun hh => ⟨hnorm, ?_, ?_⟩⟩
  · rw [(turned_pred _ _).1, him]
    exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 fun h' => hh (hpos'.2 h')) hw0)
  · rw [(turned_pred _ _).2, hre]
    exact hpos

/-- The radius of the second end of an arc is at its end. -/
theorem exists_finish (d : Fin m × ZMod 4) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[<] (1 : ℝ), ∃ r ∈ Ioo (0 : ℝ) ε,
      strip d t 0 = (c (edge d).1).symm (r * Complex.I ^ (edge d).2.val) := by
  obtain ⟨hs, h0⟩ := h.pt_mem_source (edge d).1
  have hlim : Tendsto (fun t => ‖c (edge d).1 (strip d t 0)‖) (𝓝[<] 1) (𝓝 0) := by
    have := h.strip_zero_continuous d 1 (right_mem_Icc.2 zero_le_one)
    rw [ContinuousWithinAt, (h.strip_ends d).2] at this
    have := (((c (edge d).1).continuousAt hs).norm.tendsto.comp
      (this.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one))))
    rw [h0, norm_zero] at this
    exact this
  filter_upwards [h.strip_finish d, hlim.eventually (eventually_lt_nhds hε)] with t ⟨r, hr, e⟩ ht
  refine ⟨r, ⟨hr.1, ?_⟩, e⟩
  rw [e, (h.symm_mem (ray_mem_ball hr _)).2] at ht
  simpa [abs_of_pos hr.1] using ht

variable [T2Space S] [Finite κ]

/-- An arc and the arc from its other end have the same points. -/
theorem arcSet_edge (d : Fin m × ZMod 4) : arcSet strip (edge d) = arcSet strip d := by
  obtain ⟨r₀, hr₀, hrad⟩ := h.exists_radius_subset (edge d)
  obtain ⟨t, ⟨r, hr, e⟩, ht⟩ := ((h.exists_finish d hr₀.1).and
    (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
  have h1 : (c (edge d).1).symm (r * Complex.I ^ (edge d).2.val) ∈ arcSet strip d := ⟨t, ht, e⟩
  exact Subset.antisymm (h.arcSet_subset_arcSet h1 (hrad r hr))
    (h.arcSet_subset_arcSet (hrad r hr) h1)

omit [T2Space S] [Finite κ] in
/-- **The strips of the two ends of an arc are on opposite sides.** -/
theorem isUpperStrip_edge (d : Fin m × ZMod 4) :
    IsUpperStrip strip side (edge d) ↔ ¬IsUpperStrip strip side d := by
  obtain ⟨ρ, hρ, hray⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h.eventually_ray (edge d))
  have hsec : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
      c (edge d).1 (strip d t s) ∈ sector ((edge d).2 - 1) := by
    have hlim : Tendsto (uncurry (strip d)) (𝓝[Icc 0 1 ×ˢ Icc 0 1] ((1 : ℝ), 0))
        (𝓝 (pt (edge d).1)) := by
      have := h.strip_continuous d (1, 0)
        ⟨right_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
      rwa [ContinuousWithinAt, show uncurry (strip d) ((1 : ℝ), (0 : ℝ)) = pt (edge d).1 from
        (h.strip_ends d).2] at this
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
      (hlim ((c (edge d).1).open_source.mem_nhds (h.pt_mem_source (edge d).1).1))
    set δ' := min δ 1 / 2
    have hm := lt_min hδ one_pos
    have hδ' : 0 < δ' ∧ δ' < δ ∧ δ' < 1 := by
      simp only [δ']
      exact ⟨half_pos hm, by linarith [min_le_left δ 1], by linarith [min_le_right δ 1]⟩
    set D := Icc (1 - δ') 1 ×ˢ Ioc (0 : ℝ) δ'
    have hI : ∀ q ∈ D, q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun q hq =>
      ⟨⟨by linarith [hq.1.1], hq.1.2⟩, hq.2.1.le, by linarith [hq.2.2]⟩
    have hin : ∀ q ∈ D, strip d q.1 q.2 ∈ (c (edge d).1).source := fun q hq => by
      refine hball ⟨?_, hI q hq⟩
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_lt,
        abs_lt]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
    set G := (fun q : ℝ × ℝ => c (edge d).1 (strip d q.1 q.2)) '' D
    have hG : IsPreconnected G :=
      (isPreconnected_Icc.prod isPreconnected_Ioc).image _ ((c (edge d).1).continuousOn.comp
        ((h.strip_continuous d).mono hI) hin)
    have hoff : ∀ z ∈ G, z ∈ ball (0 : ℂ) 1 ∧ z.re ≠ 0 ∧ z.im ≠ 0 := by
      rintro _ ⟨q, hq, rfl⟩
      have hb := h.target (edge d).1 ▸ (c (edge d).1).map_source (hin q hq)
      have hno : ¬((c (edge d).1 (strip d q.1 q.2)).im = 0 ∨
          (c (edge d).1 (strip d q.1 q.2)).re = 0) := fun h' =>
        (h.strip_off d q.2 ⟨hq.2.1, (hI q hq).2.2⟩).2.2 q.1 (hI q hq).1
          ((c (edge d).1).left_inv (hin q hq) ▸ (h.axis (edge d).1 _ hb).2 h')
      exact ⟨hb, fun h' => hno (.inr h'), fun h' => hno (.inl h')⟩
    obtain ⟨z, hz, hze⟩ := (h.strip_off d δ' ⟨hδ'.1, hδ'.2.2.le⟩).2.1
    have h₀ : c (edge d).1 (strip d 1 δ') ∈ sector ((edge d).2 - 1) := by
      rw [← hze]
      simp only [faceNext] at hz ⊢
      rw [(h.symm_mem (Manifold3.sector_subset_ball _ hz)).2]
      exact hz
    filter_upwards [Ioo_mem_nhdsLT (show 1 - δ' < 1 by linarith [hδ'.1])] with t ht
    refine ⟨⟨by linarith [ht.1], ht.2⟩, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT hδ'.1] with s hs
    exact Manifold3.subset_sector_of_isPreconnected hG (fun z hz => (hoff z hz).1)
      (fun z hz => (hoff z hz).2.1) (fun z hz => (hoff z hz).2.2)
      ⟨(1, δ'), ⟨right_mem_Icc.2 (by linarith [hδ'.1]), right_mem_Ioc.2 hδ'.1⟩, rfl⟩ h₀
      ⟨(t, s), ⟨Ioo_subset_Icc_self ht, hs⟩, rfl⟩
  obtain ⟨t, ⟨r, hr, e⟩, ht, hts⟩ := ((h.exists_finish d hρ).and hsec).exists
  obtain ⟨-, -, hev⟩ := hray hr
  rw [← e] at hev
  have hlim : Tendsto (fun s => strip d t s) (𝓝[>] 0) (𝓝 (strip d t 0)) := by
    have := ((h.strip_continuous d).comp (continuousOn_const.prodMk continuousOn_id)
      fun s hs => ⟨Ioo_subset_Icc_self ht, hs⟩ : ContinuousOn (fun s => strip d t s) (Icc 0 1))
      0 (left_mem_Icc.2 zero_le_one)
    exact this.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))
  obtain ⟨s, hside, hsec', hx, hs⟩ := ((h.strip_side d ht).and (hts.and
    ((hlim.eventually hev).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))))).exists
  obtain ⟨-, hyes, -⟩ := hx ((h.strip_off d s ⟨hs.1, hs.2.le⟩).2.2 t (Ioo_subset_Icc_self ht))
  have hne : ¬(IsUpperStrip strip side d ↔ IsUpperStrip strip side (edge d)) := fun hh => by
    have := Manifold3.sector_eq_of_mem hsec' (hyes (hside.2.2.trans hh))
    exact (show ∀ j : ZMod 4, j - 1 ≠ j by decide) _ this
  tauto

/-- **Next to an arc are the regions of its two ends, each on the side of its strip.** -/
theorem eventually_region (d : Fin m × ZMod 4) {y : S} (hy : y ∈ arcSet strip d) :
    ∀ᶠ x in 𝓝 y, x ∉ curvePoints K → x ∈ (side y).source ∧
      ((0 < (side y x).im ↔ IsUpperStrip strip side d) → x ∈ cornerRegion K c d) ∧
      (¬(0 < (side y x).im ↔ IsUpperStrip strip side d) →
        x ∈ cornerRegion K c (edge d)) := by
  have hyI : y ∈ curvePoints K \ range pt :=
    ⟨mem_iUnion.2 ⟨_, (h.arcSet_subset d hy).1⟩, (h.arcSet_subset d hy).2⟩
  obtain ⟨hys, hy0, htgt⟩ := h.side_centre y hyI
  -- a side is met by a strip of an end with that side
  have key : ∀ e : Fin m × ZMod 4, y ∈ arcSet strip e → ∀ x ∈ (side y).source, x ∉ curvePoints K →
      (0 < (side y x).im ↔ IsUpperStrip strip side e) → x ∈ cornerRegion K c e := by
    intro e ⟨t, ht, hte⟩ x hx hxΓ hiff
    have hside := h.strip_side e ht
    rw [show strip e t 0 = y from hte] at hside
    obtain ⟨s, ⟨hsrc, hne, hs⟩, hsI⟩ := (hside.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    have hxne : (side y x).im ≠ 0 := fun h' => hxΓ ((h.side_axis y hyI x hx).2.2 h')
    set H : Set ℂ := ball 0 1 ∩ {z | 0 < (side y x).im * z.im}
    have hH : IsPreconnected H := ((convex_ball 0 1).inter
      (convex_halfSpace_gt ((side y x).im • Complex.imCLM).toLinearMap.isLinear 0)).isPreconnected
    have hsub : (side y).symm '' H ⊆ (curvePoints K)ᶜ := by
      rintro _ ⟨z, hz, rfl⟩ hm
      have hzt : z ∈ (side y).target := htgt ▸ hz.1
      have := ((h.side_axis y hyI _ ((side y).map_target hzt)).2).1 hm
      rw [(side y).right_inv hzt] at this
      have h2 : 0 < (side y x).im * z.im := hz.2
      rw [this, mul_zero] at h2
      exact lt_irrefl 0 h2
    have hmem : ∀ x' ∈ (side y).source, 0 < (side y x).im * (side y x').im →
        x' ∈ (side y).symm '' H := fun x' hx' hpos =>
      ⟨side y x', ⟨htgt ▸ (side y).map_source hx', hpos⟩, (side y).left_inv hx'⟩
    have hsx : 0 < (side y x).im * (side y (strip e t s)).im := by
      rcases lt_or_gt_of_ne hxne with h1 | h1 <;> rcases lt_or_gt_of_ne hne with h2 | h2
      · exact mul_pos_of_neg_of_neg h1 h2
      · exact absurd (hiff.2 (hs.1 h2)) h1.not_gt
      · exact absurd (hs.2 (hiff.1 h1)) h2.not_gt
      · exact mul_pos h1 h2
    have hreg := h.strip_mem_region e (Ioo_subset_Icc_self ht) ⟨hsI.1, hsI.2.le⟩
    rw [cornerRegion] at hreg ⊢
    rw [connectedComponentIn_eq hreg]
    exact ((hH.image _ ((side y).continuousOn_symm.mono fun z hz => htgt ▸ hz.1))
      ).subset_connectedComponentIn (hmem _ hsrc hsx) hsub
      (hmem x hx (mul_self_pos.2 hxne))
  filter_upwards [(side y).open_source.eventually_mem hys] with x hx hxΓ
  refine ⟨hx, key d hy x hx hxΓ, fun hh => key (edge d) ((h.arcSet_edge d).symm ▸ hy) x hx hxΓ ?_⟩
  rw [h.isUpperStrip_edge]
  tauto

end IsCodePicture

end FloerTheory.BorderedUniqueness

end
