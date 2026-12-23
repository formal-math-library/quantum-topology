/-
Lemmas only: the plane regions between a thin slide and the circles before it.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinCrossings
import Canon.Lemmas.FloerTheory.Invariance.Slide.Index.PlaneRing
import Canon.Lemmas.FloerAnalysis.HS.PantsRegions

/-!
# The regions of a thin slide in the plane

The thin slid circle meets the old circle in two points left of the band and runs outside the
kept circle and its small translate.  So its inside less the three other discs is a ring, the
part of the old disc outside it is a crescent, and so are the two differences of the kept discs.

## Main results

* `FloerTheory.Slide.thinForm_neg_of_roundForm`: the crescent of the old disc is round.
* `FloerTheory.Slide.euler_thinRing`, `FloerTheory.Slide.euler_thinCap`,
  `FloerTheory.Slide.euler_keptCrescent`: the shapes.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy
  AlgebraicTopology
open FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.Slide

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {K : Set S} {B : SlideFrame S d K} {ν η : ℝ} (P : IsThinParam B ν η)
include P

/-- The thin slid circle is the zero set of its form. -/
theorem mem_range_thinCurve_iff (z : ℂ) :
    z ∈ range (thinCurve B ν η) ↔ thinForm B ν η z = 0 := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have := P.η_le; have := P.η_pos
  have hlr : B.shape.oldLeft + η < B.shape.keptRight + η := by linarith
  have hk := P.slidProfile_pos z.re
  rw [thinCurve, mem_range_profileCurve_iff hlr fun x _ => P.slidProfile_pos x, thinForm]
  refine ⟨fun ⟨_, h⟩ => by rw [h]; ring, fun h => ⟨?_, by linarith⟩⟩
  constructor <;> by_contra! hc
  · nlinarith [mul_pos (mul_pos (show 0 < B.shape.oldLeft + η - z.re by linarith)
      (show 0 < B.shape.keptRight + η - z.re by linarith)) hk, sq_nonneg z.im]
  · nlinarith [mul_pos (mul_pos (show 0 < z.re - (B.shape.oldLeft + η) by linarith)
      (show 0 < z.re - (B.shape.keptRight + η) by linarith)) hk, sq_nonneg z.im]

/-- Inside the thin slid circle the abscissa is inside its diameter. -/
theorem re_mem_Ioo_of_thinForm_neg {z : ℂ} (h : thinForm B ν η z < 0) :
    z.re ∈ Ioo (B.shape.oldLeft + η) (B.shape.keptRight + η) := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have := P.η_le; have := P.η_pos
  have hk := P.slidProfile_pos z.re
  rw [thinForm] at h
  constructor <;> by_contra! hc
  · nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ B.shape.oldLeft + η - z.re by linarith)
      (show 0 ≤ B.shape.keptRight + η - z.re by linarith)) hk.le, sq_nonneg z.im]
  · nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ z.re - (B.shape.oldLeft + η) by linarith)
      (show 0 ≤ z.re - (B.shape.keptRight + η) by linarith)) hk.le, sq_nonneg z.im]

/-- Inside a kept disc or its translate is inside the thin slid circle and outside the old one. -/
theorem thinForm_neg_of_roundForm {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ η / 2) {z : ℂ}
    (h : roundForm (B.shape.keptLeft + t) (B.shape.keptRight + t) z ≤ 0) :
    thinForm B ν η z < 0 ∧ 0 < roundForm B.shape.oldLeft B.shape.oldRight z := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have := P.η_le; have := P.η_pos
  refine ⟨?_, roundForm_pos_of_lt B.shape.old_lt.le (by linarith) (by linarith) h⟩
  rw [roundForm_eq] at h
  have hI := mem_Icc_of_form_nonpos (by linarith) h
  have := P.lt_slid_of_kept (p := B.shape.keptLeft + t) (q := B.shape.keptRight + t)
    (by linarith) (by linarith) (by linarith) hI
  rw [thinForm]
  linarith

/-- The abscissa where the thin slid circle crosses the old one, left of the band: on the
diameter of the thin circle it is higher exactly right of it, and near it it is round. -/
theorem exists_old_meet : ∃ c : ℝ,
    c ∈ Ioo (B.shape.oldLeft + η) B.shape.oldRight ∧
    (∀ x ∈ Ioo (B.shape.oldLeft + η) (B.shape.keptRight + η),
      ((x - B.shape.oldLeft) * (B.shape.oldRight - x) <
        (x - (B.shape.oldLeft + η)) * (B.shape.keptRight + η - x) * slidProfile B ν η x ↔
          c < x)) ∧
    ∀ z : ℂ, roundForm B.shape.oldLeft B.shape.oldRight z < 0 →
      (0 < thinForm B ν η z ↔
        0 < roundForm (B.shape.oldLeft + η) (B.shape.oldRight + ν * η) z) := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have hη := P.η_pos; have := P.η_le; have hν := P.ν_pos; have hν' := P.ν_le
  have hνη : 0 < ν * η := mul_pos hν hη
  have hνη' : ν * η ≤ η := by nlinarith
  set oL := B.shape.oldLeft with hoL
  set oR := B.shape.oldRight with hoR
  set c := oR - ν * (oR - oL - η) / (1 + ν) with hc
  set j := oR + ν * η - 2 * thinSigma B ν with hj
  have hσ : 2 * thinSigma B ν = (oR - oL) * ν / 4 := by unfold thinSigma oldWidth; ring
  have hW : 0 < oR - oL - η := by linarith
  have hq : 0 < ν * (oR - oL - η) / (1 + ν) := by positivity
  have hcj : c < j := by
    have h1 : ν * (oR - oL - η) / 2 ≤ ν * (oR - oL - η) / (1 + ν) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    have h2 : 0 < ν * (oR - oL - η - 2 * η) := mul_pos hν (by linarith)
    linarith
  have hc1 : oL + η < c := by
    have h1 : ν * (oR - oL - η) / (1 + ν) < oR - oL - η := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  -- left of the junction the thin circle is round
  have hround : ∀ x ≤ j, (x - (oL + η)) * (B.shape.keptRight + η - x) * slidProfile B ν η x =
      (x - (oL + η)) * (oR + ν * η - x) := fun x hx =>
    P.isThinShape.mul_thinProfile_of_le (h := √ν * outWidth B) hx
  have hlin : ∀ x, (x - (oL + η)) * (oR + ν * η - x) - (x - oL) * (oR - x) =
      (1 + ν) * η * (x - c) := fun x => by
    rw [hc]
    field_simp
    ring
  have hpos : 0 < (1 + ν) * η := by positivity
  have hnear : ∀ x ∈ Icc oL oR, j ≤ x → (x - oL) * (oR - x) <
      (x - (oL + η)) * (B.shape.keptRight + η - x) * slidProfile B ν η x := fun x hx hjx =>
    lt_slid_of_ge P hx hjx
  refine ⟨c, ⟨hc1, by linarith⟩, fun x hx => ?_, fun z hz => ?_⟩
  · rcases le_total x j with hxj | hxj
    · rw [hround x hxj]
      constructor
      · intro h
        exact lt_of_not_ge fun hge => by nlinarith [hlin x]
      · intro h
        nlinarith [hlin x]
    · refine iff_of_true ?_ (hcj.trans_le hxj)
      rcases le_or_gt x oR with ho | ho
      · exact hnear x ⟨by linarith, ho⟩ hxj
      · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1]) (by linarith))
          (mul_pos (mul_pos (by linarith [hx.1]) (by linarith [hx.2])) (P.slidProfile_pos x))
  · obtain ⟨hI, him⟩ := re_mem_Icc_of_roundForm_neg (by linarith) hz
    rw [thinForm, roundForm_eq]
    rcases le_total z.re j with hxj | hxj
    · have := hround _ hxj
      constructor <;> intro h <;> linarith
    · have h1 := hnear _ hI hxj
      have h2 := hlin z.re
      have h3 : 0 < (1 + ν) * η * (z.re - c) := mul_pos hpos (by linarith)
      constructor <;> intro h <;> linarith

/-- **The crescent of the old disc** outside the thin slid circle is connected of Euler
characteristic one. -/
theorem euler_thinCap :
    IsPreconnected {z : ℂ | roundForm B.shape.oldLeft B.shape.oldRight z < 0 ∧
        0 < thinForm B ν η z} ∧
      {z : ℂ | roundForm B.shape.oldLeft B.shape.oldRight z < 0 ∧
        0 < thinForm B ν η z}.Nonempty ∧
      eulerCharacteristic {z : ℂ | roundForm B.shape.oldLeft B.shape.oldRight z < 0 ∧
        0 < thinForm B ν η z} = 1 := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have hη := P.η_pos; have := P.η_le
  have hνη : 0 < ν * η := mul_pos P.ν_pos hη
  have hνη' : ν * η ≤ η := by nlinarith [P.ν_le]
  obtain ⟨c, -, -, hcap⟩ := exists_old_meet P
  rw [show {z : ℂ | roundForm B.shape.oldLeft B.shape.oldRight z < 0 ∧ 0 < thinForm B ν η z} =
    {z : ℂ | roundForm B.shape.oldLeft B.shape.oldRight z < 0 ∧
      0 < roundForm (B.shape.oldLeft + η) (B.shape.oldRight + ν * η) z} from
    Set.ext fun z => and_congr_right fun hz => hcap z hz]
  have hx : roundForm B.shape.oldLeft B.shape.oldRight ((B.shape.oldLeft + η / 2 : ℝ) : ℂ) < 0 ∧
      0 < roundForm (B.shape.oldLeft + η) (B.shape.oldRight + ν * η)
        ((B.shape.oldLeft + η / 2 : ℝ) : ℂ) := by
    simp only [roundForm_eq, Complex.ofReal_re, Complex.ofReal_im]
    constructor <;> nlinarith
  obtain ⟨h1, h2⟩ := euler_crescent (c := B.shape.oldRight + ν * η / 2)
    (mul_pos_of_neg_of_neg (by linarith) (by linarith))
    (mul_neg_of_neg_of_pos (by linarith) (by linarith)) hx
  exact ⟨h1, ⟨_, hx⟩, h2⟩

/-- **The crescents of the kept discs.**  Either difference of the kept disc and its translate is
connected of Euler characteristic one. -/
theorem euler_keptCrescent {s t : ℝ} (hst : s = η / 2 ∧ t = 0 ∨ s = 0 ∧ t = η / 2) :
    IsPreconnected {z : ℂ | roundForm (B.shape.keptLeft + s) (B.shape.keptRight + s) z < 0 ∧
        0 < roundForm (B.shape.keptLeft + t) (B.shape.keptRight + t) z} ∧
      {z : ℂ | roundForm (B.shape.keptLeft + s) (B.shape.keptRight + s) z < 0 ∧
        0 < roundForm (B.shape.keptLeft + t) (B.shape.keptRight + t) z}.Nonempty ∧
      eulerCharacteristic {z : ℂ |
        roundForm (B.shape.keptLeft + s) (B.shape.keptRight + s) z < 0 ∧
        0 < roundForm (B.shape.keptLeft + t) (B.shape.keptRight + t) z} = 1 := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have := P.η_pos; have := P.η_le
  obtain ⟨x, c, hx, hc, hc'⟩ : ∃ x c : ℝ,
      (roundForm (B.shape.keptLeft + s) (B.shape.keptRight + s) x < 0 ∧
        0 < roundForm (B.shape.keptLeft + t) (B.shape.keptRight + t) x) ∧
      0 < (B.shape.keptLeft + s - c) * (B.shape.keptRight + s - c) ∧
      (B.shape.keptLeft + t - c) * (B.shape.keptRight + t - c) < 0 := by
    simp only [roundForm_eq, Complex.ofReal_re, Complex.ofReal_im]
    rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨B.shape.keptRight + η / 4, B.shape.keptLeft + η / 4,
        ⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
    · exact ⟨B.shape.keptLeft + η / 4, B.shape.keptRight + η / 4,
        ⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
  obtain ⟨h1, h2⟩ := euler_crescent hc hc' hx
  exact ⟨h1, ⟨_, hx⟩, h2⟩

/-- **The ring.**  The inside of the thin slid circle outside the old disc, the kept one and its
translate is connected of Euler characteristic zero. -/
theorem euler_thinRing :
    IsPreconnected {z : ℂ | thinForm B ν η z < 0 ∧
        0 < roundForm B.shape.oldLeft B.shape.oldRight z ∧
        0 < roundForm B.shape.keptLeft B.shape.keptRight z ∧
        0 < roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) z} ∧
      {z : ℂ | thinForm B ν η z < 0 ∧
        0 < roundForm B.shape.oldLeft B.shape.oldRight z ∧
        0 < roundForm B.shape.keptLeft B.shape.keptRight z ∧
        0 < roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) z}.Nonempty ∧
      eulerCharacteristic {z : ℂ | thinForm B ν η z < 0 ∧
        0 < roundForm B.shape.oldLeft B.shape.oldRight z ∧
        0 < roundForm B.shape.keptLeft B.shape.keptRight z ∧
        0 < roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) z} = 0 := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have hη := P.η_pos; have := P.η_le
  obtain ⟨c, ⟨hc1, hc2⟩, hold, -⟩ := exists_old_meet P
  set u : ℝ → ℝ := fun x =>
    (x - (B.shape.oldLeft + η)) * (B.shape.keptRight + η - x) * slidProfile B ν η x with hu
  set l : ℝ → ℝ := fun x => max ((x - B.shape.oldLeft) * (B.shape.oldRight - x))
    (max ((x - B.shape.keptLeft) * (B.shape.keptRight - x))
      ((x - (B.shape.keptLeft + η / 2)) * (B.shape.keptRight + η / 2 - x))) with hl
  have hk : Continuous (slidProfile B ν η) := P.contDiff_slidProfile.continuous
  have hu0 : ∀ x ∈ Ioo c (B.shape.keptRight + η), 0 < u x := fun x hx =>
    mul_pos (mul_pos (by linarith [hx.1]) (by linarith [hx.2])) (P.slidProfile_pos x)
  have hkept : ∀ x ∈ Ioo c (B.shape.keptRight + η), ∀ t, 0 ≤ t → t ≤ η / 2 →
      (x - (B.shape.keptLeft + t)) * (B.shape.keptRight + t - x) < u x := fun x hx t ht ht' => by
    by_cases h : 0 ≤ (x - (B.shape.keptLeft + t)) * (B.shape.keptRight + t - x)
    · exact P.lt_slid_of_kept (by linarith) (by linarith) (by linarith)
        ⟨by nlinarith, by nlinarith⟩
    · linarith [hu0 x hx]
  refine euler_ring (l := l) (u := u) (by fun_prop) (by fun_prop) (a := c)
    (c₁ := B.shape.oldRight) (d₁ := B.shape.keptLeft) (c₂ := B.shape.keptRight + η / 2)
    (b := B.shape.keptRight + η) hc2.le (by linarith) (by linarith) (by linarith) hu0
    (fun x hx => ?_) (fun x hx => ?_) fun z => ?_
  · have h0 := hkept x hx 0 le_rfl (by linarith)
    simp only [add_zero] at h0
    exact max_lt ((hold x ⟨by linarith [hx.1], hx.2⟩).2 hx.1)
      (max_lt h0 (hkept x hx (η / 2) (by linarith) le_rfl))
  · simp only [hl, max_lt_iff]
    obtain ⟨hx1, hx2⟩ := hx
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_contra! h
      obtain ⟨h4, h5⟩ := h
      rcases le_or_gt x B.shape.oldRight with e | e
      · nlinarith
      have h6 : B.shape.keptLeft ≤ x := not_lt.1 fun e' => h4 ⟨e, e'⟩
      have h7 : x ≤ B.shape.keptRight + η / 2 := not_lt.1 fun e' => h5 ⟨e', hx2⟩
      rcases le_or_gt x B.shape.keptRight with e' | e' <;> nlinarith
    · rintro (⟨e1, e2⟩ | ⟨e1, e2⟩) <;> refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · simp only [mem_ofPred_eq, hl, max_lt_iff, roundForm_eq]
    constructor
    · rintro ⟨hT, hO, h0, h1⟩
      have hI := re_mem_Ioo_of_thinForm_neg P hT
      rw [thinForm] at hT
      refine ⟨⟨(hold _ hI).1 ?_, hI.2⟩, ⟨?_, ?_, ?_⟩, ?_⟩ <;> (try simp only [hu]) <;> linarith
    · rintro ⟨-, ⟨hO, h0, h1⟩, hT⟩
      simp only [hu] at hT
      rw [thinForm]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end FloerTheory.Slide

end
