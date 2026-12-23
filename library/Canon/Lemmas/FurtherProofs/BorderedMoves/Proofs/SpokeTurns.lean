/-
The loops along the cores run once along the arcs.
-/
import Canon.Lemmas.FurtherProofs.BorderedMoves.Proofs.SpokeLoops

/-!
# The loops along the cores on the arcs

An embedding of the radii along the arcs of a system carries the loop along a core to a loop that
runs once along its arc, in the sense in which the arc leaves the puncture by the ray of the core.

## Main results

* `FurtherProofs.IsSpokeGerm.exists_turns`: the turn of the loop on the circle of the arc.
-/

open scoped Topology Real unitInterval ComplexConjugate
open Set Filter Metric Function BorderedFloer BorderedFloer.PointedMatchedCircle
  FloerTheory.BorderedMoves FloerTheory.BorderedUniqueness FloerTheory.BorderedUniqueness.Baer

noncomputable section

namespace FurtherProofs

variable {k : ℕ} (Z : PointedMatchedCircle k)

/-- The start of the loop along a core. -/
theorem spokeLoop_of_le (q : Fin (4 * k)) {t : I} (ht : (t : ℝ) ≤ 1 / 4) :
    spokeLoop Z q t = Z.planePoint ((4 * t : ℝ) * sectorPoint q (-Real.log 2 : ℝ)) := by
  rw [spokeLoop, Path.trans_apply, dif_pos (by linarith), Path.trans_apply, dif_pos (by
    show 2 * (t : ℝ) ≤ 1 / 2
    linarith)]
  show Z.planePoint ((2 * (2 * (t : ℝ)) : ℝ) * _) = _
  ring_nf

/-- The middle of the loop along a core. -/
theorem spokeLoop_of_mem (q : Fin (4 * k)) {t : I} (ht : (t : ℝ) ∈ Icc (1 / 4 : ℝ) (1 / 2)) :
    spokeLoop Z q t = Z.sideMap q (((8 * t - 3) * Real.log 2 : ℝ)) := by
  rcases ht.1.eq_or_lt with h | h
  · rw [spokeLoop_of_le Z q h.ge, ← h]
    refine Eq.trans ?_ ((corePath Z q).source.symm.trans (congrArg (Z.sideMap q) ?_))
    · norm_num
    · norm_num
  · rw [spokeLoop, Path.trans_apply, dif_pos ht.2, Path.trans_apply, dif_neg (by
      show ¬ 2 * (t : ℝ) ≤ 1 / 2
      linarith)]
    show Z.sideMap q (((2 * (2 * (2 * (t : ℝ)) - 1) - 1) * Real.log 2 : ℝ)) = _
    ring_nf

/-- The end of the loop along a core. -/
theorem spokeLoop_of_ge (q : Fin (4 * k)) {t : I} (ht : 1 / 2 ≤ (t : ℝ)) :
    spokeLoop Z q t =
      Z.planePoint ((2 - 2 * t : ℝ) * sectorPoint (Z.partner q) (-Real.log 2 : ℝ)) := by
  rcases ht.eq_or_lt with h | h
  · rw [spokeLoop_of_mem Z q ⟨by linarith, h.ge⟩, ← h]
    refine Eq.trans (congrArg (Z.sideMap q) ?_) ((corePath Z q).target.trans ?_)
    · norm_num
    · norm_num
  · rw [spokeLoop, Path.trans_apply, dif_neg (by linarith)]
    show Z.planePoint ((1 - (2 * (t : ℝ) - 1) : ℝ) * _) = _
    ring_nf

/-- In the middle the loop along a core is on it. -/
theorem spokeLoop_mem_core (q : Fin (4 * k)) {t : I} (ht : (t : ℝ) ∈ Icc (1 / 4 : ℝ) (1 / 2)) :
    spokeLoop Z q t ∈ Surface.handleCore Z (Z.matching q) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hs : |(8 * (t : ℝ) - 3) * Real.log 2| ≤ Real.log 2 := by
    rw [abs_mul, abs_of_pos hl]
    exact mul_le_of_le_one_left hl.le (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  rw [Z.handleCore_eq rfl]
  exact ⟨⟨_, ofReal_mem_sideBox q hs⟩, ⟨Complex.ofReal_im _, by rwa [Complex.ofReal_re]⟩,
    (spokeLoop_of_mem Z q ht).symm⟩

/-- The loop along a core is on the radii. -/
theorem spokeLoop_mem_radii (q : Fin (4 * k)) (t : I) : spokeLoop Z q t ∈ Z.radii (1 / 2) := by
  have hdisc : ∀ (p : Fin (4 * k)) {c : ℝ}, c ∈ Icc (0 : ℝ) 1 →
      Z.planePoint (c * sectorPoint p (-Real.log 2 : ℝ)) ∈ Z.radii (1 / 2) := fun p c hc =>
    Or.inl ⟨_, by
      rw [mem_closedBall_zero_iff, norm_mul, norm_sectorPoint_half, Complex.norm_real,
        Real.norm_of_nonneg hc.1]
      linarith [hc.2], rfl⟩
  rcases le_total (t : ℝ) (1 / 4) with h1 | h1
  · rw [spokeLoop_of_le Z q h1]
    exact hdisc q ⟨by linarith [t.2.1], by linarith⟩
  rcases le_total (t : ℝ) (1 / 2) with h2 | h2
  · obtain ⟨p, r, -, hr, he⟩ := spokeLoop_mem_core Z q ⟨h1, h2⟩
    exact Or.inr ⟨p, r, ⟨by linarith [hr.1], hr.2⟩, he⟩
  · rw [spokeLoop_of_ge Z q h2]
    exact hdisc _ ⟨by linarith [t.2.2], by linarith⟩

/-- The loop along a core does not meet itself. -/
theorem injOn_spokeLoop (q : Fin (4 * k)) : InjOn (spokeLoop Z q) {1}ᶜ := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn : ∀ (p : Fin (4 * k)) (c : ℝ), ‖(c : ℂ) * sectorPoint p (-Real.log 2 : ℝ)‖ = |c| / 2 :=
    fun p c => by rw [norm_mul, norm_sectorPoint_half, Complex.norm_real, Real.norm_eq_abs]; ring
  -- points of the strip are seen from the plane
  have hside : ∀ s : ℝ, |s| ≤ Real.log 2 → ∃ z : ℂ, ‖z‖ = Real.exp (-|s|) ∧
      Z.sideMap q s = Z.planePoint z := fun s hs => by
    have hs' := ofReal_mem_sideBox q hs
    rcases le_total s 0 with h | h
    · exact ⟨_, by rw [norm_sectorPoint, Complex.ofReal_re, abs_of_nonpos h, neg_neg],
        (Z.sideEmb_eq_or q ⟨s, hs'⟩).1 h⟩
    · exact ⟨_, by rw [norm_sectorPoint, Complex.neg_re, Complex.ofReal_re, abs_of_nonneg h],
        (Z.sideEmb_eq_or q ⟨s, hs'⟩).2 h⟩
  have hinj : ∀ s s' : ℝ, |s| ≤ Real.log 2 → |s'| ≤ Real.log 2 → Z.sideMap q s = Z.sideMap q s' →
      s = s' := fun s s' hs hs' h => by
    have := (Z.isOpenEmbedding_sideEmb q).injective (a₁ := ⟨s, ofReal_mem_sideBox q hs⟩)
      (a₂ := ⟨s', ofReal_mem_sideBox q hs'⟩) h
    exact Complex.ofReal_injective (congrArg Subtype.val this)
  have hne : sectorPoint q (-Real.log 2 : ℝ) ≠ sectorPoint (Z.partner q) (-Real.log 2 : ℝ) :=
    fun h => by
      have h1 := (corePath Z q).source.trans ((congrArg Z.planePoint h).trans
        (corePath Z q).target.symm)
      have h2 := hinj _ _ (by norm_num [abs_of_pos hl]) (by norm_num [abs_of_pos hl]) h1
      norm_num at h2
      linarith
  intro t ht t' ht' h
  wlog hle : (t : ℝ) ≤ t' generalizing t t'
  · exact (this ht' ht h.symm (le_of_not_ge hle)).symm
  have h0 := t.2.1
  have h1 : (t' : ℝ) < 1 := lt_of_le_of_ne t'.2.2 fun e => ht' (Subtype.ext e)
  -- a point near the centre is not in the middle
  have hmid : ∀ (p : Fin (4 * k)) (c : ℝ) (r : I), |c| ≤ 1 → (r : ℝ) ∈ Ioo (1 / 4 : ℝ) (1 / 2) →
      Z.planePoint ((c : ℂ) * sectorPoint p (-Real.log 2 : ℝ)) ≠ spokeLoop Z q r :=
    fun p c r hc hr he => by
      have hs : |(8 * (r : ℝ) - 3) * Real.log 2| < Real.log 2 := by
        rw [abs_mul, abs_of_pos hl]
        exact mul_lt_of_lt_one_left hl (abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      rw [spokeLoop_of_mem Z q ⟨hr.1.le, hr.2.le⟩] at he
      obtain ⟨z, hz, hz'⟩ := hside _ hs.le
      have h2 := Z.eq_of_planePoint_eq (by rw [hn]; linarith)
        (by rw [hz, Real.exp_le_one_iff, neg_nonpos]; exact abs_nonneg _) (he.trans hz')
      have h3 := hn p c
      rw [h2, hz] at h3
      have h4 := Real.exp_lt_exp.2 (neg_lt_neg hs)
      rw [Real.exp_neg (Real.log 2), Real.exp_log two_pos] at h4
      linarith
  rcases le_or_gt (t : ℝ) (1 / 4) with h2 | h2
  · rcases le_or_gt (t' : ℝ) (1 / 4) with h3 | h3
    · rw [spokeLoop_of_le Z q h2, spokeLoop_of_le Z q h3] at h
      have h4 := congrArg norm (Z.eq_of_planePoint_eq (by
        rw [hn, abs_of_nonneg (by linarith)]; linarith) (by
        rw [hn, abs_of_nonneg (by linarith)]; linarith) h)
      rw [hn, hn, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h4
      exact Subtype.ext (by linarith)
    rcases lt_or_ge (t' : ℝ) (1 / 2) with h4 | h4
    · rw [spokeLoop_of_le Z q h2] at h
      exact absurd h (hmid q _ t' (by rw [abs_of_nonneg (by linarith)]; linarith) ⟨h3, h4⟩)
    · rw [spokeLoop_of_le Z q h2, spokeLoop_of_ge Z q h4] at h
      have h5 := Z.eq_of_planePoint_eq (by
        rw [hn, abs_of_nonneg (by linarith)]; linarith) (by
        rw [hn, abs_of_nonneg (by linarith)]; linarith) h
      have h6 := congrArg norm h5
      rw [hn, hn, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h6
      have h7 : (4 * t : ℝ) = 2 - 2 * t' := by linarith
      rw [h7] at h5
      refine absurd (mul_left_cancel₀ ?_ h5) hne
      exact_mod_cast (by linarith : (0 : ℝ) < 2 - 2 * t').ne'
  rcases lt_or_ge (t : ℝ) (1 / 2) with h3 | h3
  · rcases lt_or_ge (t' : ℝ) (1 / 2) with h4 | h4
    · rw [spokeLoop_of_mem Z q ⟨h2.le, h3.le⟩, spokeLoop_of_mem Z q ⟨by linarith, h4.le⟩] at h
      have h5 := hinj _ _ ?_ ?_ h
      · exact Subtype.ext (by linarith [mul_right_cancel₀ hl.ne' h5])
      all_goals
        rw [abs_mul, abs_of_pos hl]
        exact mul_le_of_le_one_left hl.le (abs_le.2 ⟨by linarith, by linarith⟩)
    · rw [spokeLoop_of_ge Z q h4] at h
      exact absurd h.symm (hmid _ _ t (by rw [abs_of_nonneg (by linarith)]; linarith) ⟨h2, h3⟩)
  · rw [spokeLoop_of_ge Z q h3, spokeLoop_of_ge Z q (h3.trans hle)] at h
    have h4 := congrArg norm (Z.eq_of_planePoint_eq (by
      rw [hn, abs_of_nonneg (by linarith)]; linarith) (by
      rw [hn, abs_of_nonneg (by linarith)]; linarith) h)
    rw [hn, hn, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h4
    exact Subtype.ext (by linarith)

variable {Z} {H : AnalyticBorderedDiagram Z} {A : AlphaSystem H} {foot : Fin (2 * k) → Fin (4 * k)}
  {ε : ℝ} {O : Set Z.Surface} {f : Z.Surface → H.Surface}

/-- Near the centre the radii are on the rays. -/
theorem IsSpokeGerm.map_planePoint (h : IsSpokeGerm A foot ε O f)
    (hang : ∀ q, H.angle q = -midAngle q) (q : Fin (4 * k)) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    f (Z.planePoint (c * sectorPoint q (-Real.log 2 : ℝ))) = linePoint H q (ε / 2 * c) := by
  rw [h.disc.self_of_nhdsSet _ (by
    rw [mem_closedBall_zero_iff, norm_mul, norm_sectorPoint_half, Complex.norm_real,
      Real.norm_of_nonneg hc.1]
    linarith [hc.2]), linePoint]
  congr 1
  have h1 := mul_exp_conj hang ε q (-Real.log 2 : ℝ)
  rw [map_mul, Complex.conj_ofReal, mul_left_comm, ← h1, Complex.conj_ofReal, Complex.exp_add,
    ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log two_pos]
  push_cast
  ring

/-- Near the puncture the rays of an arc of a system are on it. -/
theorem linePoint_mem_arc (A : AlphaSystem H) (q : Fin (4 * k)) {u : ℝ} (hu : u ∈ Ico 0 (A.1 : ℝ)) :
    linePoint H q u ∈ range (A.2.arc (Z.matching q)) := by
  have hA : 0 < (A.1 : ℝ) := A.1.2.1
  set z : ℂ := ((u / A.1 : ℝ) : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I)
  have hn : ‖z‖ = u / A.1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hu.1 hA.le)]
  have h := (A.2.arc_rays (Z.matching q) z (by
    rw [mem_ball_zero_iff, hn]; exact (div_lt_one hA).2 hu.2)).2 (Or.inr ⟨q, rfl, by rw [hn]⟩)
  rwa [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hA.ne'] at h

/-- **The loop along a core runs once along its arc.** -/
theorem IsSpokeGerm.exists_turns (h : IsSpokeGerm A foot ε O f)
    (hang : ∀ q, H.angle q = -midAngle q) (hfoot : ∀ i, Z.matching (foot i) = i) (hε : 0 < ε)
    (hεA : ε < A.1) (i : Fin (2 * k)) :
    f '' range (spokeLoop Z (foot i)) = range (A.2.arc i) ∧
      ∃ (s : ℝ) (u : ℝ → ℝ), StartsBy A (foot i) s ∧ Continuous u ∧ u 0 = 0 ∧ u 1 = s ∧
        ∀ t : I, A.2.arc i (Circle.exp (2 * π * u t)) = f (spokeLoop Z (foot i) t) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  set q := foot i
  set l := spokeLoop Z q
  -- the loop in three parts
  have hpart : ∀ t : I, f (l t) = linePoint H q (2 * ε * t) ∧ (t : ℝ) ≤ 1 / 4 ∨
      l t ∈ Surface.handleCore Z i ∧ (t : ℝ) ∈ Icc (1 / 4 : ℝ) (1 / 2) ∨
      f (l t) = linePoint H (Z.partner q) (ε * (1 - t)) ∧ 1 / 2 ≤ (t : ℝ) := fun t => by
    rcases le_total (t : ℝ) (1 / 4) with h1 | h1
    · refine Or.inl ⟨?_, h1⟩
      rw [spokeLoop_of_le Z q h1, h.map_planePoint hang q ⟨by linarith [t.2.1], by linarith⟩]
      congr 1
      ring
    rcases le_total (t : ℝ) (1 / 2) with h2 | h2
    · exact Or.inr (Or.inl ⟨(congrArg (Surface.handleCore Z) (hfoot i)).subset
        (spokeLoop_mem_core Z q ⟨h1, h2⟩), h1, h2⟩)
    · refine Or.inr (Or.inr ⟨?_, h2⟩)
      rw [spokeLoop_of_ge Z q h2, h.map_planePoint hang _ ⟨by linarith [t.2.2], by linarith⟩]
      congr 1
      ring
  have hO : ∀ t, l t ∈ O := fun t => h.subset (spokeLoop_mem_radii Z q t)
  have hcl : Continuous fun t => f (l t) := h.continuousOn.comp_continuous l.continuous hO
  let Γ : ℝ → H.Surface := fun t =>
    if t < 0 then linePoint H q (2 * ε * t) else f (l (projIcc 0 1 zero_le_one t))
  have hΓ : ∀ t : I, Γ t = f (l t) := fun t => by
    simp only [Γ, if_neg (not_lt.2 t.2.1), projIcc_val]
  have hΓc : ContinuousOn Γ (Icc 0 1) :=
    continuousOn_iff_continuous_domRestrict.2 (hcl.congr fun t => (hΓ t).symm)
  have hinj : InjOn Γ (Ico 0 1) := fun t ht t' ht' e => by
    have h1 := hΓ ⟨t, Ico_subset_Icc_self ht⟩
    have h2 := hΓ ⟨t', Ico_subset_Icc_self ht'⟩
    exact congrArg Subtype.val (injOn_spokeLoop Z q (x₁ := ⟨t, Ico_subset_Icc_self ht⟩)
      (x₂ := ⟨t', Ico_subset_Icc_self ht'⟩) (fun e => ht.2.ne (congrArg Subtype.val e))
      (fun e => ht'.2.ne (congrArg Subtype.val e))
      (h.injOn (hO _) (hO _) (h1.symm.trans (e.trans h2))))
  have hline0 : ∀ p, linePoint H p 0 = H.puncture := fun p => by
    rw [linePoint, Complex.ofReal_zero, zero_mul, ← H.endChart_spec.2.1,
      H.endChart.left_inv H.endChart_spec.1]
  have hpu : f (Z.planePoint 0) = H.puncture := by
    have h1 := h.map_planePoint hang q ⟨le_rfl, zero_le_one⟩
    rwa [Complex.ofReal_zero, zero_mul, mul_zero, hline0] at h1
  have h0 : Γ 0 = H.puncture := (hΓ 0).trans ((congrArg f l.source).trans hpu)
  have h1 : Γ 1 = H.puncture := (hΓ 1).trans ((congrArg f l.target).trans hpu)
  have him : Γ '' Icc 0 1 = range (A.2.arc (Z.matching q)) := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨t, ht, rfl⟩
      rw [hΓ ⟨t, ht⟩]
      rcases hpart ⟨t, ht⟩ with h1 | h1 | h1
      · rw [h1.1]
        exact linePoint_mem_arc A q ⟨by have := ht.1; positivity, by
          have : (t : ℝ) ≤ 1 / 4 := h1.2
          show 2 * ε * t < A.1
          nlinarith⟩
      · rw [hfoot]
        exact ((h.image i).subset ⟨_, h1.1, rfl⟩).1
      · rw [h1.1, ← Z.matching_partner]
        exact linePoint_mem_arc A _ ⟨mul_nonneg hε.le (sub_nonneg.2 ht.2), by
          have : (1 / 2 : ℝ) ≤ t := h1.2
          show ε * (1 - t) < A.1
          nlinarith⟩
    · by_cases hxe : x ∈ endDisc H (ε / 2)
      · obtain ⟨z, hz, rfl⟩ := hxe
        rw [mem_ball_zero_iff] at hz
        have hz0 := norm_nonneg z
        rcases eq_linePoint_of_mem A (by linarith) hx with h1 | h1
        · have ht : ‖z‖ / (2 * ε) ≤ 1 / 4 := by
            rw [div_le_iff₀ (by positivity)]
            linarith
          have ht' : ‖z‖ / (2 * ε) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
          refine ⟨_, ht', (hΓ ⟨_, ht'⟩).trans ?_⟩
          rw [h1, spokeLoop_of_le Z q ht, h.map_planePoint hang q ⟨by
            have := ht'.1
            show 0 ≤ 4 * (‖z‖ / (2 * ε))
            linarith, by
            show 4 * (‖z‖ / (2 * ε)) ≤ 1
            linarith⟩]
          congr 1
          show ε / 2 * (4 * (‖z‖ / (2 * ε))) = ‖z‖
          field_simp
          ring
        · have ht : ‖z‖ / ε ≤ 1 / 2 := by
            rw [div_le_iff₀ hε]
            linarith
          have ht0 : 0 ≤ ‖z‖ / ε := by positivity
          have ht' : 1 - ‖z‖ / ε ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          refine ⟨_, ht', (hΓ ⟨_, ht'⟩).trans ?_⟩
          rw [h1, spokeLoop_of_ge Z q (t := ⟨_, ht'⟩) (by
            show 1 / 2 ≤ 1 - ‖z‖ / ε
            linarith), h.map_planePoint hang _ ⟨by
            show 0 ≤ 2 - 2 * (1 - ‖z‖ / ε)
            linarith, by
            show 2 - 2 * (1 - ‖z‖ / ε) ≤ 1
            linarith⟩]
          congr 1
          show ε / 2 * (2 - 2 * (1 - ‖z‖ / ε)) = ‖z‖
          field_simp
          ring
      · rw [hfoot] at hx
        obtain ⟨y, hy, rfl⟩ := (h.image i).superset ⟨hx, hxe⟩
        rw [Z.handleCore_eq (hfoot i)] at hy
        obtain ⟨w, ⟨hw0, hw⟩, rfl⟩ := hy
        have hw' := abs_le.1 hw
        have hs : (w : ℂ).re / Real.log 2 ∈ Icc (-1 : ℝ) 1 :=
          ⟨by rw [le_div_iff₀ hl]; linarith [hw'.1], by rw [div_le_iff₀ hl]; linarith [hw'.2]⟩
        have ht' : ((w : ℂ).re / Real.log 2 + 3) / 8 ∈ Icc (0 : ℝ) 1 :=
          ⟨by linarith [hs.1], by linarith [hs.2]⟩
        refine ⟨_, ht', (hΓ ⟨_, ht'⟩).trans (congrArg f ?_)⟩
        rw [spokeLoop_of_mem Z q (t := ⟨_, ht'⟩) ⟨by
          show 1 / 4 ≤ ((w : ℂ).re / Real.log 2 + 3) / 8
          linarith [hs.1], by
          show ((w : ℂ).re / Real.log 2 + 3) / 8 ≤ 1 / 2
          linarith [hs.2]⟩]
        refine congrArg (Z.sideMap q) (Complex.ext ?_ (hw0 ▸ Complex.ofReal_im _))
        rw [Complex.ofReal_re]
        show (8 * (((w : ℂ).re / Real.log 2 + 3) / 8) - 3) * Real.log 2 = _
        field_simp
        ring
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), Γ t = linePoint H q (2 * ε * t) := by
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with t ht
    by_cases h2 : t < 0
    · exact if_pos h2
    · have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨not_lt.1 h2, by linarith [show t < 1 / 4 from ht]⟩
      rw [hΓ ⟨t, ht'⟩]
      rcases hpart ⟨t, ht'⟩ with h1 | h1 | h1
      · exact h1.1
      · exact absurd h1.2.1 (not_le.2 ht)
      · exact absurd h1.2 (by
          have : t < 1 / 4 := ht
          show ¬ 1 / 2 ≤ t
          linarith)
  obtain ⟨s, hs, u, hu, hu0, hu1, harc⟩ := Baer.exists_turns A hΓc hinj him h0 h1
  refine ⟨?_, s, u, startsBy_of_turns (by positivity) hs hu hu0 hinj hnear hu1 harc, hu, hu0, hu1,
    fun t => by rw [← hΓ t, ← harc t t.2, hfoot]⟩
  rw [hfoot] at him
  rw [← him, ← range_comp, ← Subtype.range_coe (s := Icc (0 : ℝ) 1), ← range_comp]
  exact congrArg range (funext fun t => (hΓ t).symm)

end FurtherProofs

end
