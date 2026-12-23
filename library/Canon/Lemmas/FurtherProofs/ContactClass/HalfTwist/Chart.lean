/-
A chart about an arc of a page of an open book.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Strips
import Canon.Lemmas.FloerApplications.Contact.StripSign
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Angles
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.TurnedStrip

/-!
# A chart about an arc of a page

A strip in the page of angle `π` of an open book, turned with the pages, gives a chart of a
neighbourhood of its middle arc in which the angle is that of `exp (i t) * (ζ ^ 2 - 1)`: the two
strands of the binding at the ends of the arc are the lines `ζ = 1` and `ζ = -1`.

## Main results

* `HalfTwist.exists_chart`: the chart.
-/

open Set Function Filter Topology FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}

/-- The point of the strip over a point of the plane. -/
def stripPoint (σ ν : ℝ → ℝ) (p : ℝ × ℂ) : ℝ × ℝ :=
  (if p.2 = 1 then 1 else if p.2 = -1 then 0 else σ (ratio p.2).re,
    (ν (ratio p.2).re * (p.1 + turn p.2) + (ratio p.2).im) / 16)

/-- A large box about the segment from `-1` to `1`. -/
def largeBox : Set (ℝ × ℂ) := Ioo (-(3 / 2)) (3 / 2) ×ˢ Metric.ball 0 (9 / 2)

/-- The box is open. -/
theorem isOpen_largeBox : IsOpen largeBox := isOpen_Ioo.prod Metric.isOpen_ball

/-- On the segment between the two points the first coordinate is real and there is no turn. -/
theorem ratio_ofReal {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ratio x = ((Real.log (1 + x) - Real.log (1 - x) : ℝ) : ℂ) ∧ turn x = 0 := by
  have h1 : Complex.log (1 + x) = (Real.log (1 + x) : ℝ) := by
    rw [Complex.ofReal_log (neg_le_iff_add_nonneg'.1 hx.1.le)]
    push_cast
    rfl
  have h2 : Complex.log (1 - x) = (Real.log (1 - x) : ℝ) := by
    rw [Complex.ofReal_log (sub_nonneg.2 hx.2.le)]
    push_cast
    rfl
  refine ⟨?_, ?_⟩
  · rw [ratio, h1, h2, Complex.ofReal_sub]
  · rw [turn, h1, h2, ← Complex.ofReal_add, Complex.ofReal_im]

/-- Every real number is the first coordinate of a point of the segment. -/
theorem exists_ratio_eq (a : ℝ) : ∃ x ∈ Ioo (-1 : ℝ) 1, ratio x = (a : ℂ) := by
  have h0 := Real.exp_pos a
  have h1 : 0 < Real.exp a + 1 := add_pos h0 zero_lt_one
  have hx : (Real.exp a - 1) / (Real.exp a + 1) ∈ Ioo (-1 : ℝ) 1 := by
    rw [mem_Ioo, lt_div_iff₀ h1, div_lt_iff₀ h1]
    constructor <;> linarith
  refine ⟨_, hx, (ratio_ofReal hx).1.trans (congrArg _ ?_)⟩
  have h2 : 1 + (Real.exp a - 1) / (Real.exp a + 1) = 2 * Real.exp a / (Real.exp a + 1) := by
    field_simp
    ring
  have h3 : 1 - (Real.exp a - 1) / (Real.exp a + 1) = 2 / (Real.exp a + 1) := by
    field_simp
    ring
  rw [h2, h3, ← Real.log_div (by positivity) (by positivity), div_div_div_cancel_right₀ h1.ne',
    mul_div_cancel_left₀ _ two_ne_zero, Real.log_exp]

/-- A turned point of a tube near the end of a strip. -/
theorem pageTurn_tube {H : ℝ → M → M}
    (htube : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ u : ℝ,
      H u (T i p) = T i (p.1, (Circle.exp u : ℂ) * p.2))
    (j : Fin n) (a t : ℝ) {k : ℝ} (hk : 0 ≤ k) (hk1 : k ≤ 1) {ζ : ℂ}
    (hζ : 0 < (ratio ζ).re) {r : ℝ}
    (hr : r = if ζ = 1 then 0 else k * Real.exp (-(ratio ζ).re)) :
    H (t + turn ζ) (T j (a, ((-r : ℝ) : ℂ))) =
      T j (a, k * ((ζ - 1) / (ζ + 1)) * Complex.exp ((t + 2 * (1 + ζ).arg : ℝ) * Complex.I)) := by
  have h1 : Real.exp (-(ratio ζ).re) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hζ.le)
  have h0 := Real.exp_pos (-(ratio ζ).re)
  have hr1 : ‖((-r : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, norm_neg, hr]
    split_ifs
    · simp
    · rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_one₀ hk1 h0.le h1
  rw [htube j (a, ((-r : ℝ) : ℂ)) hr1]
  congr 2
  rcases eq_or_ne ζ 1 with rfl | h
  · simp [hr]
  · have h' : ζ ≠ -1 := by
      rintro rfl
      have := re_pos_of_re_ratio_pos hζ
      norm_num at this
    rw [hr, if_neg h, Circle.coe_exp]
    exact exp_turn_mul h h' t k

variable [IsManifold (𝓡 3) ∞ M]

/-- **The chart about an arc of a page** and the arc in it. -/
theorem exists_chart_axis {o : Manifold.Orientation (𝓡 3) M} (hT : T.PreservesOrientation o)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x)
    {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => H p.1 p.2)
    (hadd : ∀ s t x, H (s + t) x = H s (H t x))
    (hturn : HeegaardFloer.IsContactDiagram.IsPageTurn L π fun t => (H t).toHomeomorph)
    (htube : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ u : ℝ,
      H u (T i p) = T i (p.1, (Circle.exp u : ℂ) * p.2))
    {κ : Type*} {F : κ → ℝ × ℝ → M} {δ : ℝ} (h : IsStripSystem π T δ F) (i : κ) {η : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    ∃ (Φ : ℝ × ℂ → M) (j₁ j₀ : Fin n) (t₁ t₀ c₁ c₀ k₁ k₀ : ℝ), 0 < c₁ ∧ 0 < c₀ ∧
      0 < k₁ ∧ 0 < k₀ ∧ F i (1, 0) = L j₁ t₁ ∧ F i (0, 0) = L j₀ t₀ ∧
      (∀ p ∈ largeBox, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Φ p) ∧ InjOn Φ largeBox ∧
      (∀ p ∈ largeBox, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt o Φ p) ∧
      (∀ p ∈ largeBox, p.2 ≠ 1 → p.2 ≠ -1 → Φ p ∉ ⋃ i, range (L i) ∧
        π (Φ p) * ‖(1 + p.2) * (1 - p.2)‖ =
          Complex.exp (p.1 * Complex.I) * (p.2 ^ 2 - 1)) ∧
      (∀ p ∈ largeBox, η ≤ (ratio p.2).re → Φ p = T j₁ (endMap t₁ c₁ k₁ p)) ∧
      (∀ p ∈ largeBox, (ratio p.2).re ≤ -η → Φ p = T j₀ (endMap t₀ c₀ k₀ (p.1, -p.2))) ∧
      (∀ p ∈ largeBox, ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, Φ p = H (p.1 + turn p.2) (F i z) ∧
        (|(ratio p.2).re| < η ∨ z.1 ≤ δ ∨ 1 - δ ≤ z.1)) ∧
      (∀ u ∈ Icc (-1 : ℝ) 1, F i (1, u) = L j₁ (t₁ + c₁ * u) ∧ F i (0, u) = L j₀ (t₀ - c₀ * u)) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, ∃ x ∈ Ioo (-1 : ℝ) 1, Φ (0, (x : ℂ)) = F i (u, 0)) ∧
      ∀ x ∈ Ioo (-1 : ℝ) 1, ∃ u ∈ Ioo (0 : ℝ) 1, Φ (0, (x : ℂ)) = F i (u, 0) := by
  by_contra hG
  obtain ⟨σ, ν, hσ, hν, hσ', hσI, hν1, hl, hr⟩ := exists_stretch h.pos h.le_quarter hη hη'
  obtain ⟨j₁, t₁, c₁, k₁, hc₁, hk₁, hk₁', he₁⟩ := h.exists_end_one i
  obtain ⟨j₀, t₀, c₀, k₀, hc₀, hk₀, hk₀', he₀⟩ := h.exists_end_zero i
  have hδ := h.pos
  have hδ4 := h.le_quarter
  let Φ : ℝ × ℂ → M := fun p => H (p.1 + turn p.2) (F i (stripPoint σ ν p))
  have hu : ∀ p ∈ largeBox, (stripPoint σ ν p).2 ∈ Ioo (-1 : ℝ) 1 := fun p hp =>
    abs_lt.1 (abs_add_lt (hν1 _) (abs_lt.2 hp.1) p.2)
  -- the first coordinate of the strip near the ends
  have hS1 : ∀ p : ℝ × ℂ, η ≤ (ratio p.2).re → (stripPoint σ ν p).1 ∈ Icc (1 - δ) 1 ∧
      1 - (stripPoint σ ν p).1 = if p.2 = 1 then 0 else δ * Real.exp (-(ratio p.2).re) := by
    intro p hp1
    have h1 : p.2 ≠ -1 := fun h1 => by
      have := re_pos_of_re_ratio_pos (hη.trans_le hp1)
      rw [h1] at this
      norm_num at this
    have h2 := Real.exp_pos (-(ratio p.2).re)
    have h3 : Real.exp (-(ratio p.2).re) ≤ 1 := Real.exp_le_one_iff.2
        (neg_nonpos.2 (hη.le.trans hp1))
    have h5 : 1 - (stripPoint σ ν p).1 =
        if p.2 = 1 then 0 else δ * Real.exp (-(ratio p.2).re) := by
      rw [stripPoint, (hr _ hp1).1]
      split_ifs <;> simp
    have h6 : 1 - (stripPoint σ ν p).1 ∈ Icc 0 δ := by
      rw [h5]
      split_ifs
      · exact ⟨le_rfl, hδ.le⟩
      · exact ⟨by positivity, mul_le_of_le_one_right hδ.le h3⟩
    exact ⟨⟨sub_le_comm.1 h6.2, sub_nonneg.1 h6.1⟩, h5⟩
  have hS0 : ∀ p : ℝ × ℂ, (ratio p.2).re ≤ -η → (stripPoint σ ν p).1 ∈ Icc 0 δ ∧
      (stripPoint σ ν p).1 = if -p.2 = 1 then 0 else δ * Real.exp (-(ratio (-p.2)).re) := by
    intro p hp1
    have hp2 : η ≤ (ratio (-p.2)).re := by
      rw [ratio_neg, Complex.neg_re]
      exact le_neg.2 hp1
    have h1 : p.2 ≠ 1 := fun h1 => by
      have := re_pos_of_re_ratio_pos (hη.trans_le hp2)
      rw [h1] at this
      norm_num at this
    have h2 := Real.exp_pos (-(ratio (-p.2)).re)
    have h3 : Real.exp (-(ratio (-p.2)).re) ≤ 1 := Real.exp_le_one_iff.2
        (neg_nonpos.2 (hη.le.trans hp2))
    have h5 : (stripPoint σ ν p).1 =
        if -p.2 = 1 then 0 else δ * Real.exp (-(ratio (-p.2)).re) := by
      rw [stripPoint, (hl _ hp1).1, if_neg h1, ratio_neg, Complex.neg_re, neg_neg]
      simp only [neg_eq_iff_eq_neg]
    refine ⟨?_, h5⟩
    rw [h5]
    split_ifs
    · exact ⟨le_rfl, hδ.le⟩
    · exact ⟨by positivity, mul_le_of_le_one_right hδ.le h3⟩
  -- the two ends
  have hone : ∀ p ∈ largeBox, η ≤ (ratio p.2).re →
      Φ p = T j₁ (endMap t₁ c₁ (k₁ * δ) p) := fun p hp hp1 => by
    have h4 : (stripPoint σ ν p).2 = (p.1 + 2 * (1 + p.2).arg) / 16 := by
      rw [← turn_add_im_ratio, stripPoint, (hr _ hp1).2]
      ring
    show H (p.1 + turn p.2) (F i ((stripPoint σ ν p).1, (stripPoint σ ν p).2)) = _
    rw [he₁ _ (hS1 p hp1).1 _ (Ioo_subset_Icc_self (hu p hp)), h4, pageTurn_tube
      (H := fun t => H t) htube j₁ _ p.1 (mul_nonneg hk₁.le hδ.le)
          ((mul_le_of_le_one_right hk₁.le (hδ4.trans (by norm_num))).trans hk₁')
        (hη.trans_le hp1) (by
        rw [(hS1 p hp1).2]
        split_ifs
        · simp
        · ring)]
    simp [endMap]
  have hzero : ∀ p ∈ largeBox, (ratio p.2).re ≤ -η →
      Φ p = T j₀ (endMap t₀ c₀ (k₀ * δ) (p.1, -p.2)) := fun p hp hp1 => by
    have hp2 : η ≤ (ratio (-p.2)).re := by
      rw [ratio_neg, Complex.neg_re]
      exact le_neg.2 hp1
    have h4 : -(stripPoint σ ν p).2 = (p.1 + 2 * (1 + -p.2).arg) / 16 := by
      rw [← turn_add_im_ratio, stripPoint, (hl _ hp1).2, turn_neg, ratio_neg, Complex.neg_im]
      ring
    show H (p.1 + turn p.2) (F i ((stripPoint σ ν p).1, (stripPoint σ ν p).2)) = _
    rw [he₀ _ (hS0 p hp1).1 _ (Ioo_subset_Icc_self (hu p hp)), sub_eq_add_neg, ← mul_neg, h4,
      ← turn_neg, pageTurn_tube (H := fun t => H t) htube j₀ _ p.1 (mul_nonneg hk₀.le hδ.le)
        ((mul_le_of_le_one_right hk₀.le (hδ4.trans (by norm_num))).trans hk₀') (hη.trans_le hp2) (by
          rw [(hS0 p hp1).2]
          split_ifs
          · simp
          · ring)]
    simp [endMap]
  -- off the two lines
  have hin : ∀ p ∈ largeBox, p.2 ≠ 1 → p.2 ≠ -1 →
      stripPoint σ ν p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := fun p hp h1 h2 => by
    refine ⟨?_, hu p hp⟩
    rw [stripPoint, if_neg h1, if_neg h2]
    exact hσI _
  have hoff : ∀ p ∈ largeBox, p.2 ≠ 1 → p.2 ≠ -1 → Φ p ∉ ⋃ i, range (L i) ∧
      π (Φ p) * ‖(1 + p.2) * (1 - p.2)‖ = Complex.exp (p.1 * Complex.I) * (p.2 ^ 2 - 1) := by
    intro p hp h1 h2
    obtain ⟨h3, h4⟩ := h.mem_page i _ ⟨(hin p hp h1 h2).1, Ioo_subset_Icc_self (hu p hp)⟩
    refine ⟨fun h5 => h4 ?_, ?_⟩
    · have h6 := hturn.2.2.1 (p.1 + turn p.2) _ h5
      rwa [(H (p.1 + turn p.2)).injective h6] at h5
    · have h5 : π (Φ p) = Circle.exp (p.1 + turn p.2) * π (F i (stripPoint σ ν p)) :=
        hturn.2.2.2 _ _ h4
      have h6 : p.2 ^ 2 - 1 = -((1 + p.2) * (1 - p.2)) := by ring
      rw [h5, h3, h6]
      conv_rhs => rw [one_add_mul_one_sub]
      rw [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add]
      ring
  have htb : ∀ j q, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T j) q := fun j q => by
    have := isLocalDiffeomorphAt_tube T j q
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this
  -- the map is a local diffeomorphism
  have hloc : ∀ p ∈ largeBox, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Φ p := fun p hp => by
    have hnhds := isOpen_largeBox.mem_nhds hp
    by_cases hA : 4 * ‖1 - p.2‖ < 3 * ‖1 + p.2‖
    · have h1 := re_pos_of_re_ratio_pos (lt_of_lt_of_le (by norm_num) (quarter_le_re_ratio hA))
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((isLocalDiffeomorphAt_endMap t₁ hc₁.ne' (mul_pos hk₁ hδ).ne'
          (Or.inl (by simp; exact add_pos zero_lt_one h1))).comp _ _ (htb j₁ _)) ?_
      filter_upwards [hnhds, (isOpen_lt (by fun_prop) (by fun_prop) :
        IsOpen {q : ℝ × ℂ | 4 * ‖1 - q.2‖ < 3 * ‖1 + q.2‖}).mem_nhds hA] with q hq hq'
      exact (hone q hq (hη'.trans (quarter_le_re_ratio hq'))).symm
    by_cases hB : 4 * ‖1 + p.2‖ < 3 * ‖1 - p.2‖
    · have hle : ∀ q : ℝ × ℂ, 4 * ‖1 + q.2‖ < 3 * ‖1 - q.2‖ → 1 / 4 ≤ (ratio (-q.2)).re :=
        fun q hq => quarter_le_re_ratio (by simpa [← sub_eq_add_neg] using hq)
      have h1 := re_pos_of_re_ratio_pos (lt_of_lt_of_le (by norm_num) (hle p hB))
      let e : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
        (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((e.toDiffeomorph.isLocalDiffeomorph p).comp _ _
          ((isLocalDiffeomorphAt_endMap t₀ hc₀.ne' (mul_pos hk₀ hδ).ne'
            (p := e p) (Or.inl (by simp [e] at h1 ⊢; exact h1.trans_le zero_le_one))).comp _ _
                (htb j₀ _))) ?_
      filter_upwards [hnhds, (isOpen_lt (by fun_prop) (by fun_prop) :
        IsOpen {q : ℝ × ℂ | 4 * ‖1 + q.2‖ < 3 * ‖1 - q.2‖}).mem_nhds hB] with q hq hq'
      refine (hzero q hq ?_).symm
      have := hle q hq'
      rw [ratio_neg, Complex.neg_re] at this
      exact le_neg.2 (hη'.trans this)
    -- the rays are covered
    have hray : ∀ ζ : ℂ, ‖ζ‖ < 9 / 2 → 1 - ζ ∉ Complex.slitPlane → 4 * ‖1 - ζ‖ < 3 * ‖1 + ζ‖ := by
      intro ζ hζ h1
      rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h1
      have h2 : ζ = (ζ.re : ℂ) := Complex.ext rfl (by simpa using h1.2)
      have h3 : 1 ≤ ζ.re := by simpa using h1.1
      have h4 : ζ.re < 9 / 2 := (Complex.re_le_norm ζ).trans_lt hζ
      rw [h2, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonpos (sub_nonpos.2 h3), Real.norm_of_nonneg
            (add_nonneg zero_le_one (zero_le_one.trans h3))]
      linarith
    have hp2 : ‖p.2‖ < 9 / 2 := mem_ball_zero_iff.1 hp.2
    have h1 : 1 - p.2 ∈ Complex.slitPlane := by
      by_contra h1
      exact hA (hray _ hp2 h1)
    have h2 : 1 + p.2 ∈ Complex.slitPlane := by
      by_contra h2
      refine hB ?_
      have := hray (-p.2) (by rwa [norm_neg]) (by simpa using h2)
      simpa [← sub_eq_add_neg] using this
    have hne : ∀ q : ℝ × ℂ, 1 - q.2 ∈ Complex.slitPlane → 1 + q.2 ∈ Complex.slitPlane →
        q.2 ≠ 1 ∧ q.2 ≠ -1 := fun q h3 h4 =>
      ⟨fun h5 => by simp [h5] at h3, fun h5 => by simp [h5] at h4⟩
    have hmap : ∀ q : ℝ × ℂ, q.2 ≠ 1 → q.2 ≠ -1 →
        ((stripMap σ ν q).2.re, (stripMap σ ν q).2.im) = stripPoint σ ν q := fun q h3 h4 => by
      simp [stripMap, stripPoint, h3, h4]
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((isLocalDiffeomorphAt_stripMap hσ hν hσ' h2 h1).comp _ _
        (isLocalDiffeomorphAt_turnedStrip hsm hH hturn
          (isOpen_Ioo.prod isOpen_Ioo) (h.contMDiffOn i) (h.mfderiv_injective i)
          (fun q hq => h.mem_page i q ⟨hq.1, Ioo_subset_Icc_self hq.2⟩) (by
            rw [hmap p (hne p h1 h2).1 (hne p h1 h2).2]
            exact hin p hp (hne p h1 h2).1 (hne p h1 h2).2))) ?_
    filter_upwards [(Complex.isOpen_slitPlane.preimage
      (by fun_prop : Continuous fun q : ℝ × ℂ => 1 - q.2)).mem_nhds h1,
      (Complex.isOpen_slitPlane.preimage
      (by fun_prop : Continuous fun q : ℝ × ℂ => 1 + q.2)).mem_nhds h2] with q h3 h4
    show H (stripMap σ ν q).1 (F i ((stripMap σ ν q).2.re, (stripMap σ ν q).2.im)) = _
    rw [hmap q (hne q h3 h4).1 (hne q h3 h4).2]
    rfl
  -- whole turns keep the ends of the strip
  have hper : ∀ p ∈ largeBox, η ≤ |(ratio p.2).re| → ∀ m : ℤ,
      H (m * (2 * Real.pi)) (F i (stripPoint σ ν p)) = F i (stripPoint σ ν p) := by
    intro p hp hA m
    have hm : (Circle.exp (m * (2 * Real.pi)) : ℂ) = 1 := by
      rw [Circle.coe_exp, Complex.exp_eq_one_iff]
      exact ⟨m, by push_cast; exact mul_assoc _ _ _⟩
    have hu' := Ioo_subset_Icc_self (hu p hp)
    rcases le_abs.1 hA with hA | hA
    · obtain ⟨hs, -⟩ := hS1 p hA
      rw [show stripPoint σ ν p = ((stripPoint σ ν p).1, (stripPoint σ ν p).2) from rfl,
        he₁ _ hs _ hu']
      refine (htube j₁ (_, _) ?_ _).trans (by rw [hm, one_mul])
      rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg (mul_nonneg hk₁.le (sub_nonneg.2 hs.2))]
      nlinarith [hs.1, hs.2]
    · obtain ⟨hs, -⟩ := hS0 p (le_neg.2 hA)
      rw [show stripPoint σ ν p = ((stripPoint σ ν p).1, (stripPoint σ ν p).2) from rfl,
        he₀ _ hs _ hu']
      refine (htube j₀ (_, _) ?_ _).trans (by rw [hm, one_mul])
      rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg (mul_nonneg hk₀.le hs.1)]
      nlinarith [hs.1, hs.2]
  have hσm : StrictMono σ := strictMono_of_deriv_pos fun x => by
    obtain ⟨d, hd0, hd'⟩ := hσ' x
    rwa [hd'.deriv]
  have hν1' : ∀ x, η ≤ |x| → ν x = 1 ∨ ν x = -1 := fun x hx => by
    rcases le_abs.1 hx with hx | hx
    · exact Or.inl (hr x hx).2
    · exact Or.inr (hl x (le_neg.2 hx)).2
  have hI : ∀ p : ℝ × ℂ, (stripPoint σ ν p).1 ∈ Icc (0 : ℝ) 1 := fun p => by
    rw [stripPoint]
    dsimp only
    split_ifs
    · simp
    · simp
    · exact Ioo_subset_Icc_self (hσI _)
  have hFinj : ∀ p ∈ largeBox, ∀ q ∈ largeBox, F i (stripPoint σ ν p) = F i (stripPoint σ ν q) →
      stripPoint σ ν p = stripPoint σ ν q := fun p hp q hq he =>
    h.injOn i ⟨hI p, Ioo_subset_Icc_self (hu p hp)⟩ ⟨hI q, Ioo_subset_Icc_self (hu q hq)⟩ he
  have hbind : ∀ p ∈ largeBox, p.2 = 1 ∨ p.2 = -1 → Φ p = F i (stripPoint σ ν p) ∧
      F i (stripPoint σ ν p) ∈ (⋃ i, range (L i)) ∧ η ≤ |(ratio p.2).re| := by
    intro p hp h1
    have hu' := Ioo_subset_Icc_self (hu p hp)
    have hq : η ≤ (ratio 1).re := hη'.trans (quarter_le_re_ratio (by norm_num))
    have key : F i (stripPoint σ ν p) ∈ (⋃ i, range (L i)) ∧ η ≤ |(ratio p.2).re| := by
      rcases h1 with h1 | h1
      · refine ⟨mem_iUnion.2 ⟨j₁, t₁ + c₁ * (stripPoint σ ν p).2, ?_⟩, ?_⟩
        · rw [← T.core, show stripPoint σ ν p = (1, (stripPoint σ ν p).2) from
            Prod.ext (by simp [stripPoint, h1]) rfl, he₁ 1 (by simp [hδ.le]) _ hu']
          simp
        · rw [h1]
          exact hq.trans (le_abs_self _)
      · refine ⟨mem_iUnion.2 ⟨j₀, t₀ - c₀ * (stripPoint σ ν p).2, ?_⟩, ?_⟩
        · rw [← T.core, show stripPoint σ ν p = (0, (stripPoint σ ν p).2) from
            Prod.ext (by norm_num [stripPoint, h1]) rfl, he₀ 0 (by simp [hδ.le]) _ hu']
          simp
        · rw [h1, ratio_neg, Complex.neg_re, abs_neg]
          exact hq.trans (le_abs_self _)
    exact ⟨hturn.2.2.1 _ _ key.1, key⟩
  have hinj : InjOn Φ largeBox := by
    intro p hp q hq he
    by_cases hp1 : p.2 = 1 ∨ p.2 = -1
    · obtain ⟨h1, h2, hA⟩ := hbind p hp hp1
      have hq1 : q.2 = 1 ∨ q.2 = -1 := by
        by_contra hq1
        obtain ⟨h3, h4⟩ := not_or.1 hq1
        refine (hoff q hq h3 h4).1 ?_
        rw [← he, h1]
        exact h2
      have heq := hFinj p hp q hq (by rw [← h1, he, (hbind q hq hq1).1])
      have h3 : p.2 = q.2 := by
        have h4 := congrArg Prod.fst heq
        have h5 : (-1 : ℂ) ≠ 1 := by norm_num
        rcases hp1 with hp1 | hp1 <;> rcases hq1 with hq1 | hq1 <;>
          simp [stripPoint, hp1, hq1, h5] at h4 ⊢
      refine Prod.ext ?_ h3
      have h4 := congrArg Prod.snd heq
      simp only [stripPoint, ← h3] at h4
      rcases hν1' _ hA with h5 | h5 <;> rw [h5] at h4 <;> linarith
    · have hq1 : ¬ (q.2 = 1 ∨ q.2 = -1) := fun hq1 => by
        obtain ⟨h3, h4⟩ := not_or.1 hp1
        refine (hoff p hp h3 h4).1 ?_
        rw [he, (hbind q hq hq1).1]
        exact (hbind q hq hq1).2.1
      obtain ⟨hp1, hp2⟩ := not_or.1 hp1
      obtain ⟨hq1, hq2⟩ := not_or.1 hq1
      -- the two angles differ by whole turns
      have hang : ∀ r ∈ largeBox, r.2 ≠ 1 → r.2 ≠ -1 →
          π (Φ r) = -(Circle.exp (r.1 + turn r.2) : ℂ) := fun r hr h1 h2 => by
        obtain ⟨h3, h4⟩ := h.mem_page i _ ⟨(hin r hr h1 h2).1, Ioo_subset_Icc_self (hu r hr)⟩
        have h5 : π (Φ r) = Circle.exp (r.1 + turn r.2) * π (F i (stripPoint σ ν r)) :=
          hturn.2.2.2 _ _ h4
        rw [h5, h3, mul_neg_one]
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Subtype.ext (neg_injective
        ((hang p hp hp1 hp2).symm.trans ((congrArg π he).trans (hang q hq hq1 hq2)))))
      have hx : H (m * (2 * Real.pi)) (F i (stripPoint σ ν p)) = F i (stripPoint σ ν q) := by
        refine (H (q.1 + turn q.2)).injective ?_
        show H (q.1 + turn q.2) (H (m * (2 * Real.pi)) _) = Φ q
        rw [← hadd, ← hm]
        exact he
      have hpi := Real.pi_gt_three
      -- between the ends there is no whole turn
      have hm0 : |(ratio p.2).re| < η → |(ratio q.2).re| < η → m = 0 := fun h3 h4 => by
        have h5 := abs_lt.1 (abs_turn_lt (h3.trans_le hη') (mem_ball_zero_iff.1 hp.2))
        have h6 := abs_lt.1 (abs_turn_lt (h4.trans_le hη') (mem_ball_zero_iff.1 hq.2))
        have h7 := hp.1
        have h8 := hq.1
        have h9 : |(m : ℝ)| < 1 := by
          rw [abs_lt]
          constructor <;> nlinarith [h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, h8.1, h8.2]
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast h9)
      have hxx : F i (stripPoint σ ν p) = F i (stripPoint σ ν q) := by
        rcases le_or_gt η |(ratio p.2).re| with h3 | h3
        · rw [← hx, hper p hp h3]
        · rcases le_or_gt η |(ratio q.2).re| with h4 | h4
          · refine (H (m * (2 * Real.pi))).injective ?_
            exact hx.trans (hper q hq h4 m).symm
          · rw [← hx, hm0 h3 h4, Int.cast_zero, zero_mul]
            exact (hturn.2.1 _).symm
      have heq := hFinj p hp q hq hxx
      have hre : (ratio p.2).re = (ratio q.2).re := hσm.injective (by
        have := congrArg Prod.fst heq
        simpa [stripPoint, hp1, hp2, hq1, hq2] using this)
      have him := congrArg Prod.snd heq
      simp only [stripPoint, hm, ← hre] at him
      have hexp : Complex.exp (ratio p.2) = Complex.exp (ratio q.2) := by
        rw [Complex.exp_eq_exp_iff_exists_int]
        rcases le_or_gt η |(ratio p.2).re| with h3 | h3
        · rcases hν1' _ h3 with h4 | h4
          · refine ⟨-m, Complex.ext (by simp [hre]) ?_⟩
            rw [h4] at him
            simp
            linarith
          · refine ⟨m, Complex.ext (by simp [hre]) ?_⟩
            rw [h4] at him
            simp
            linarith
        · refine ⟨0, Complex.ext (by simp [hre]) ?_⟩
          rw [hm0 h3 (hre ▸ h3)] at him
          simp at him ⊢
          exact him
      rw [exp_ratio hp1 hp2, exp_ratio hq1 hq2,
        div_eq_div_iff (one_sub_ne_zero hp1) (one_sub_ne_zero hq1)] at hexp
      have hζ : p.2 = q.2 := by linear_combination hexp / 2
      refine Prod.ext ?_ hζ
      rw [hζ] at hm
      have h7 := hp.1
      have h8 := hq.1
      have h9 : |(m : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> nlinarith [h7.1, h7.2, h8.1, h8.2]
      rw [Int.abs_lt_one_iff.1 (by exact_mod_cast h9 : |m| < 1)] at hm
      simpa using hm
  -- the orientation on the line `ζ = 1`
  have hbase : ((0, 1) : ℝ × ℂ) ∈ largeBox := ⟨by norm_num, by norm_num⟩
  have hor : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o Φ (0, 1) := by
    have h1 : Φ =ᶠ[𝓝 ((0, 1) : ℝ × ℂ)] T j₁ ∘ endMap t₁ c₁ (k₁ * δ) := by
      filter_upwards [isOpen_largeBox.mem_nhds hbase, (isOpen_lt (by fun_prop) (by fun_prop) :
        IsOpen {q : ℝ × ℂ | 4 * ‖1 - q.2‖ < 3 * ‖1 + q.2‖}).mem_nhds (by norm_num)] with q hq hq'
      exact hone q hq (hη'.trans (quarter_le_re_ratio hq'))
    refine (Manifold.Orientation.PreservesAt.comp (hT j₁ _)
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _
        (det_fderiv_endMap_pos t₁ hc₁ (mul_pos hk₁ hδ).ne'))
      ((htb j₁ _).contMDiffAt.mdifferentiableAt (by simp)) ?_).congr_of_eventuallyEq h1.symm
    exact (isLocalDiffeomorphAt_endMap t₁ hc₁.ne' (mul_pos hk₁ hδ).ne'
      (Or.inl (by norm_num))).contMDiffAt.mdifferentiableAt (by simp)
  -- the segment between the two lines
  have haxis : ∀ x ∈ Ioo (-1 : ℝ) 1, Φ (0, (x : ℂ)) = F i (σ (ratio x).re, 0) := fun x hx => by
    obtain ⟨h1, h2⟩ := ratio_ofReal hx
    have h3 : (x : ℂ) ≠ 1 := fun h => hx.2.ne (by exact_mod_cast h)
    have h4 : (x : ℂ) ≠ -1 := fun h => hx.1.ne' (by exact_mod_cast h)
    show H (0 + turn x) (F i (stripPoint σ ν (0, (x : ℂ)))) = _
    rw [stripPoint, if_neg h3, if_neg h4, h2, add_zero, mul_zero, h1, Complex.ofReal_im, add_zero,
      zero_div]
    exact hturn.2.1 _
  refine hG ⟨Φ, j₁, j₀, t₁, t₀, c₁, c₀, k₁ * δ, k₀ * δ, hc₁, hc₀, mul_pos hk₁ hδ, mul_pos hk₀ hδ,
    ?_, ?_, hloc, hinj, fun p hp => ?_, hoff, hone, hzero, fun p hp =>
      ⟨stripPoint σ ν p, ⟨hI p, hu p hp⟩, rfl, ?_⟩, fun u hu' => ⟨?_, ?_⟩, fun u hu' => ?_,
      fun x hx => ⟨_, hσI _, haxis x hx⟩⟩
  · rw [he₁ 1 (by simp [hδ.le]) 0 (by simp), ← T.core]
    simp
  · rw [he₀ 0 (by simp [hδ.le]) 0 (by simp), ← T.core]
    simp
  · exact Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
      (n := ∞) (by simp) ((convex_Ioo _ _).prod (convex_ball _ _)).isPreconnected hloc hbase hor hp
  · refine (lt_or_ge _ _).imp_right fun h1 => ?_
    rcases le_abs.1 h1 with h1 | h1
    · exact Or.inr (hS1 p h1).1.1
    · exact Or.inl (hS0 p (le_neg.2 h1)).1.2
  · rw [he₁ 1 (by simp [hδ.le]) u hu', ← T.core]
    simp
  · rw [he₀ 0 (by simp [hδ.le]) u hu', ← T.core]
    simp
  · have hm : 0 < min u (1 - u) := lt_min hu'.1 (sub_pos.2 hu'.2)
    let A : ℝ := max η (-Real.log (min u (1 - u)))
    have hA : δ * Real.exp (-A) ≤ min u (1 - u) := by
      have h1 : Real.exp (-A) ≤ min u (1 - u) := (Real.exp_le_exp.2 (
        neg_le.2 (le_max_right η (-Real.log (min u (1 - u)))))).trans_eq (Real.exp_log hm)
      nlinarith [Real.exp_pos (-A)]
    have hηA : η ≤ A := le_max_left _ _
    obtain ⟨a, -, ha⟩ := intermediate_value_Icc (show -A ≤ A from neg_le_self (hη.le.trans hηA))
        hσ.continuous.continuousOn
      (show u ∈ Icc (σ (-A)) (σ A) by
        rw [(hl (-A) (neg_le_neg hηA)).1, (hr A hηA).1]
        exact ⟨hA.trans (min_le_left _ _), le_sub_comm.1 (hA.trans (min_le_right _ _))⟩)
    obtain ⟨x, hx, hxa⟩ := exists_ratio_eq a
    refine ⟨x, hx, ?_⟩
    rw [haxis x hx, hxa, Complex.ofReal_re, ha]

/-- **The chart about an arc of a page.** -/
theorem exists_chart {o : Manifold.Orientation (𝓡 3) M} (hT : T.PreservesOrientation o)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x)
    {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => H p.1 p.2)
    (hadd : ∀ s t x, H (s + t) x = H s (H t x))
    (hturn : HeegaardFloer.IsContactDiagram.IsPageTurn L π fun t => (H t).toHomeomorph)
    (htube : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ u : ℝ,
      H u (T i p) = T i (p.1, (Circle.exp u : ℂ) * p.2))
    {κ : Type*} {F : κ → ℝ × ℝ → M} {δ : ℝ} (h : IsStripSystem π T δ F) (i : κ) {η : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    ∃ (Φ : ℝ × ℂ → M) (j₁ j₀ : Fin n) (t₁ t₀ c₁ c₀ k₁ k₀ : ℝ), 0 < c₁ ∧ 0 < c₀ ∧
      0 < k₁ ∧ 0 < k₀ ∧ F i (1, 0) = L j₁ t₁ ∧ F i (0, 0) = L j₀ t₀ ∧
      (∀ p ∈ largeBox, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Φ p) ∧ InjOn Φ largeBox ∧
      (∀ p ∈ largeBox, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt o Φ p) ∧
      (∀ p ∈ largeBox, p.2 ≠ 1 → p.2 ≠ -1 → Φ p ∉ ⋃ i, range (L i) ∧
        π (Φ p) * ‖(1 + p.2) * (1 - p.2)‖ =
          Complex.exp (p.1 * Complex.I) * (p.2 ^ 2 - 1)) ∧
      (∀ p ∈ largeBox, η ≤ (ratio p.2).re → Φ p = T j₁ (endMap t₁ c₁ k₁ p)) ∧
      (∀ p ∈ largeBox, (ratio p.2).re ≤ -η → Φ p = T j₀ (endMap t₀ c₀ k₀ (p.1, -p.2))) ∧
      ∀ p ∈ largeBox, ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, Φ p = H (p.1 + turn p.2) (F i z) ∧
        (|(ratio p.2).re| < η ∨ z.1 ≤ δ ∨ 1 - δ ≤ z.1) := by
  obtain ⟨Φ, j₁, j₀, t₁, t₀, c₁, c₀, k₁, k₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    -⟩ := exists_chart_axis hT hsm hH hadd hturn htube h i hη hη'
  exact ⟨Φ, j₁, j₀, t₁, t₀, c₁, c₀, k₁, k₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

end FurtherProofs.ContactClass.HalfTwist
