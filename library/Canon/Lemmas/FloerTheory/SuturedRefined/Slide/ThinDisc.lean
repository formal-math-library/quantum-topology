/-
The disc in which the slid circle of a thin slide differs from the old one moved parallel.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinZone
import Canon.Lemmas.FloerTheory.SuturedRefined.Slide.PlanarSlide

/-!
# The disc of a thin slide

The round disc over a diameter from just left of the junction at the old circle to just right of
the kept circle holds all of the thin slid circle that is not the old circle displaced.  Inside
this disc, off the kept circle, one is carried to the other by an isotopy with compact support in
the open disc, and the displaced old circle enters the disc next to the arc only.

## Main results

* `FarFloer.Sutured.exists_thinDisc`: the disc and the isotopies.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric FloerAnalysis FloerAnalysis.HS FarFloer.Signs

noncomputable section

namespace FarFloer.Sutured

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {d : ℕ} {K : Set S} {B : SlideFrame S d K}

set_option maxHeartbeats 600000 in
-- the bounds on the three parts of the profile are checked in one proof
/-- **The disc of a thin slide.**  Near any neighbourhood `U` of the arc there is a disc that the
old circle enters inside `U` only, such that for small parameters the displaced old circle and
the thin circle agree outside it, miss the disc of the kept circle, and are carried to one
another inside it. -/
theorem exists_thinDisc [CompactSpace S] {U : Set ℂ} (hU : IsOpen U)
    (hseg : segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft ⊆ U) :
    ∃ (o : ℂ) (R : ℝ), roundCircle B.shape.oldLeft B.shape.oldRight ∩ closedBall o R ⊆ U ∧
      ∃ ν₀ > 0, ∀ ν ∈ Ioo 0 ν₀, ∀ᶠ η in 𝓝[>] (0 : ℝ), IsThinParam B ν η ∧
        ∃ (c : ℂ) (ρ : ℝ), 0 < ρ ∧ ‖c - o‖ + ρ < R ∧
          sphere c ρ = roundCircle (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) ∧
          closedBall o R \ ball c ρ ⊆ (B.shape.enlarge B.small).pants ∧
          roundCircle (B.shape.oldLeft + η) (B.shape.oldRight + ν * η) ∩ closedBall o R ⊆ U ∧
          range (thinCurve B ν η) \ closedBall o R =
            roundCircle (B.shape.oldLeft + η) (B.shape.oldRight + ν * η) \ closedBall o R ∧
          Disjoint (roundCircle (B.shape.oldLeft + η) (B.shape.oldRight + ν * η) ∪
            range (thinCurve B ν η)) (closedBall c ρ) ∧
          ∃ (S₀ : Set ℂ) (G : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) S₀ᶜ), IsCompact S₀ ∧
            S₀ ⊆ ball o R ∧
            G.map 1 '' (roundCircle (B.shape.oldLeft + η) (B.shape.oldRight + ν * η) ∩
              closedBall o R) = range (thinCurve B ν η) ∩ closedBall o R := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  have hw1 := B.shape.oldRight_lt
  have hkl := B.shape.kept_lt
  obtain ⟨e₀, he₀, hbox⟩ := exists_box_subset hU hw1.le hseg
  have hW : oldWidth B ≤ outWidth B ∧ keptWidth B ≤ outWidth B := by
    unfold oldWidth keptWidth outWidth
    constructor <;> linarith [B.shape.outLeft_lt, B.shape.old_lt, B.shape.keptRight_lt]
  set oW := oldWidth B with hoW
  set kW := keptWidth B with hkW
  set W := outWidth B with hWdef
  have hoW0 : 0 < oW := by linarith
  have hW0 : 0 < W := by linarith
  simp only [oldWidth, keptWidth] at hoW hkW
  obtain ⟨ε, hε, hεδ, hεo, hεe, hεW⟩ : ∃ ε > 0, ε ≤ B.δ ∧ ε ≤ oW / 4 ∧ ε ≤ e₀ ∧
      2 * (W * ε) ≤ e₀ ^ 2 := by
    refine ⟨min (min B.δ (oW / 4)) (min e₀ (e₀ ^ 2 / (2 * W))), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    calc 2 * (W * _) ≤ 2 * (W * (e₀ ^ 2 / (2 * W))) := by
          gcongr
          exact (min_le_right _ _).trans (min_le_right _ _)
      _ = e₀ ^ 2 := by field_simp
  set a := B.shape.oldRight - ε with ha
  set b := B.shape.keptRight + ε with hb
  have hab : a < b := by linarith
  refine ⟨(((a + b) / 2 : ℝ) : ℂ), (b - a) / 2, fun z hz => ?_, ?_⟩
  · obtain ⟨hzJ, hzb⟩ := hz
    rw [mem_closedBall_diameter hab.le] at hzb
    have h1 : (z.re - B.shape.oldLeft) * (z.re - B.shape.oldRight) + z.im ^ 2 = 0 :=
      (roundForm_eq _ _ z).symm.trans hzJ
    have hI := mem_Icc_of_form_nonpos B.shape.old_lt.le h1.le
    have hxa : a ≤ z.re := by
      by_contra h
      nlinarith [sq_nonneg z.im, mul_pos (show 0 < b - z.re by linarith [hI.2])
        (show 0 < a - z.re by linarith)]
    refine hbox z ⟨by linarith, by linarith [hI.2]⟩ (abs_le_of_sq_le_sq ?_ he₀.le)
    linarith [sq_nonneg e₀, mul_le_mul (show z.re - B.shape.oldLeft ≤ W by linarith [hI.2])
      (show B.shape.oldRight - z.re ≤ ε by linarith) (by linarith [hI.2]) hW0.le]
  refine ⟨min (min (1 / 2) (B.δ / oW)) (min (oW * kW / (16 * W ^ 2))
      (min (ε / oW) (ε * kW / (8 * W ^ 2)))),
    by have : 0 < kW := (by linarith); positivity, fun ν hν => ?_⟩
  obtain ⟨hν0, hν'⟩ := hν
  simp only [lt_min_iff] at hν'
  obtain ⟨⟨hν1, hν2⟩, hν3, hν4, hν5⟩ := hν'
  rw [lt_div_iff₀ hoW0] at hν2 hν4
  rw [lt_div_iff₀ (by positivity)] at hν3 hν5
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (min B.δ 1) ε by positivity)] with η hη
  obtain ⟨hη0, hη'⟩ := hη
  simp only [lt_min_iff] at hη'
  obtain ⟨⟨hη1, hη2⟩, hη3⟩ := hη'
  have P : IsThinParam B ν η := ⟨hν0, hν1.le, hν2.le, by linarith [hν3], hη0, hη1.le, hη2⟩
  have H := P.isThinShape
  have hνη : ν * η ≤ η / 2 := by linarith [mul_le_mul_of_nonneg_right hν1.le hη0.le]
  have hνη0 : 0 < ν * η := mul_pos hν0 hη0
  set l := B.shape.oldLeft + η with hldef
  set r₁ := B.shape.oldRight + ν * η with hr₁def
  set l₂ := B.shape.keptLeft - η with hl₂def
  set r₂ := B.shape.keptRight + η with hr₂def
  set σ := thinSigma B ν with hσdef
  have hσ2 : 2 * σ = oW * ν / 4 := by simp only [hσdef, thinSigma]; ring
  have hσ0 := H.pos
  have hσε : 4 * σ ≤ ε := by linarith [show oW * ν = ν * oW from mul_comm _ _]
  set x₀ := r₁ - 2 * σ with hx₀
  set k := slidProfile B ν η
  have hT : ∀ z, z ∈ range (thinCurve B ν η) ↔
      z.re ∈ Icc l r₂ ∧ z.im ^ 2 = (z.re - l) * (r₂ - z.re) * k z.re :=
    mem_range_profileCurve_iff (by linarith) fun x _ => P.slidProfile_pos x
  have hleft : ∀ x ≤ x₀, (x - l) * (r₂ - x) * k x = (x - l) * (r₁ - x) := fun x hx =>
    H.mul_thinProfile_of_le hx
  -- a lower bound of the height of the disc
  have hlow : ∀ x ∈ Icc x₀ (l₂ + 2 * σ), ε / 2 * (kW / 2) ≤ (x - a) * (b - x) := fun x hx =>
    mul_le_mul (by linarith [hx.1]) (by linarith [hx.2]) (by linarith) (by linarith [hx.1])
  have hband : ν * W ^ 2 < ε / 2 * (kW / 2) := by linarith [mul_pos hν0 (pow_pos hW0 2)]
  have hin₁ : ∀ x ∈ Icc x₀ r₁, (x - l) * (r₁ - x) < (x - a) * (b - x) := fun x hx => by
    refine lt_of_le_of_lt ?_ (hband.trans_le (hlow x ⟨hx.1, by linarith [hx.2]⟩))
    calc (x - l) * (r₁ - x) ≤ W * (oW * ν / 4) :=
          mul_le_mul (by linarith [hx.2]) (by linarith [hx.1]) (by linarith [hx.2]) hW0.le
      _ ≤ ν * W ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hW.1 (mul_nonneg hν0.le hW0.le),
          mul_nonneg hν0.le (sq_nonneg W)]
  have hin₂ : ∀ x ∈ Icc x₀ r₂, (x - l) * (r₂ - x) * k x < (x - a) * (b - x) := fun x hx => by
    have hxa : 0 < x - a := by linarith [hx.1]
    have hxb : 0 < b - x := by linarith [hx.2]
    rcases hx.2.eq_or_lt with e | hxr
    · simpa [← e] using mul_pos hxa hxb
    set g := max (max (if x < r₁ - σ then (x - l) * (r₁ - x) else 0)
      (if l₂ + σ < x then (x - l₂) * (r₂ - x) else 0))
        (if x < l₂ + 2 * σ then (√ν * W) ^ 2 else 0) with hg
    have hle : (x - l) * (r₂ - x) * k x ≤ g := H.mul_thinProfile_le ⟨by linarith [hx.1], hxr⟩
      (fun h => le_max_of_le_left (le_max_of_le_left (by rw [if_pos h])))
      (fun h => le_max_of_le_left (le_max_of_le_right (by rw [if_pos h])))
      fun _ h => le_max_of_le_right (by rw [if_pos h])
    refine hle.trans_lt (max_lt (max_lt ?_ ?_) ?_) <;> split_ifs with h
    · exact hin₁ x ⟨hx.1, by linarith⟩
    · exact mul_pos hxa hxb
    · exact (mul_sub_lt_of_nested (by linarith) (by linarith) ⟨h.le.trans' (by linarith), hxr.le⟩)
    · exact mul_pos hxa hxb
    · rw [mul_pow, Real.sq_sqrt hν0.le]
      exact hband.trans_le (hlow x ⟨hx.1, h.le⟩)
    · exact mul_pos hxa hxb
  -- the hole
  set p := B.shape.keptLeft + η / 2 with hp
  set q := B.shape.keptRight + η / 2 with hq
  have hpq : p < q := by linarith
  set c : ℂ := (((p + q) / 2 : ℝ) : ℂ) with hc
  set ρ := (q - p) / 2 with hρ
  have hhole : ∀ z, z ∈ closedBall c ρ ↔ (z.re - p) * (z.re - q) + z.im ^ 2 ≤ 0 := fun z => by
    rw [hc, hρ, mem_closedBall_diameter hpq.le]
    constructor <;> intro h <;> linarith
  refine ⟨P, c, ρ, by linarith, ?_, Set.ext fun z => (roundForm_eq_zero_iff hpq.le z).symm,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hρ]
    rcases abs_cases ((p + q) / 2 - (a + b) / 2) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
  · rintro z ⟨hz, hzc⟩
    rw [mem_closedBall_diameter hab.le] at hz
    have hzc' : 0 ≤ (z.re - p) * (z.re - q) + z.im ^ 2 := by
      by_contra h
      refine hzc (mem_ball_iff_norm.2 ?_)
      rw [hρ, ← sq_lt_sq₀ (norm_nonneg _) (by linarith : (0 : ℝ) ≤ (q - p) / 2), ← sub_neg, hc,
        ← roundForm_eq_norm, roundForm_eq]
      linarith
    have hI : z.re ∈ Icc a b :=
      mem_Icc_of_form_nonpos hab.le (y := z.im) (by linarith)
    refine ⟨?_, ?_, ?_⟩ <;> simp only [PantsShape.enlarge, roundForm_eq]
    · linarith [mul_le_mul (show z.re - a ≤ z.re - (B.shape.outLeft - 8 * B.δ) by linarith)
        (show b - z.re ≤ B.shape.outRight + 8 * B.δ - z.re by linarith) (by linarith [hI.2])
        (by linarith [hI.1])]
    · linarith [sq_nonneg z.im,
        mul_nonneg (show (0 : ℝ) ≤ z.re - (B.shape.oldLeft + 8 * B.δ) by linarith [hI.1])
        (show (0 : ℝ) ≤ z.re - (B.shape.oldRight - 8 * B.δ) by linarith [hI.1])]
    · by_contra h
      have hI' := mem_Icc_of_form_nonpos (by linarith) (not_le.1 h).le
      linarith [mul_le_mul (show z.re - (B.shape.keptLeft + 8 * B.δ) ≤ z.re - p by linarith)
        (show B.shape.keptRight - 8 * B.δ - z.re ≤ q - z.re by linarith) (by linarith [hI'.2])
        (by linarith [hI'.1])]
  · rintro z ⟨hzJ, hzb⟩
    rw [mem_closedBall_diameter hab.le] at hzb
    have h1 : (z.re - l) * (z.re - r₁) + z.im ^ 2 = 0 := (roundForm_eq _ _ z).symm.trans hzJ
    have hI := mem_Icc_of_form_nonpos (by linarith) h1.le
    have hxa : a ≤ z.re := by
      by_contra h
      nlinarith [sq_nonneg z.im, mul_pos (show 0 < b - z.re by linarith [hI.2])
        (show 0 < a - z.re by linarith)]
    refine hbox z ⟨by linarith, by linarith [hI.2]⟩ (abs_le_of_sq_le_sq ?_ he₀.le)
    linarith [sq_nonneg e₀, mul_le_mul (show z.re - l ≤ W by linarith [hI.2])
      (show r₁ - z.re ≤ 2 * ε by linarith) (by linarith [hI.2]) hW0.le]
  · ext z
    simp only [Set.mem_sdiff, mem_closedBall_diameter hab.le, hT]
    show _ ∧ _ ↔ roundForm l r₁ z = 0 ∧ _
    rw [roundForm_eq]
    constructor
    · rintro ⟨⟨hI, him⟩, hout⟩
      have hx : z.re < x₀ := by
        by_contra h
        exact hout (him.trans_lt (hin₂ _ ⟨not_lt.1 h, hI.2⟩)).le
      exact ⟨by linarith [hleft _ hx.le], hout⟩
    · rintro ⟨hJ, hout⟩
      have hI := mem_Icc_of_form_nonpos (by linarith) hJ.le
      have hx : z.re < x₀ := by
        by_contra h
        exact hout (by linarith [hin₁ _ ⟨not_lt.1 h, hI.2⟩])
      exact ⟨⟨⟨hI.1, by linarith⟩, by linarith [hleft _ hx.le]⟩, hout⟩
  · refine disjoint_left.2 ?_
    rintro z (hz | hz) hzc <;> rw [hhole] at hzc
    · have h1 : (z.re - l) * (z.re - r₁) + z.im ^ 2 = 0 := (roundForm_eq _ _ z).symm.trans hz
      linarith [(mem_Icc_of_form_nonpos (by linarith) h1.le).2,
        (mem_Icc_of_form_nonpos hpq.le hzc).1]
    · obtain ⟨-, him⟩ := (hT z).1 hz
      have := P.lt_slid_of_kept (p := p) (q := q) (by linarith) (by linarith) (by linarith)
        (mem_Icc_of_form_nonpos hpq.le hzc)
      linarith
  · obtain ⟨S₀, G, hS₀, hS₀R, hG⟩ := exists_profileShift (a := a) (b := b) (l := l) (r₁ := r₁)
      (r₂ := r₂) (x₀ := x₀) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      P.contDiff_slidProfile P.slidProfile_pos hleft hin₁ hin₂
    exact ⟨S₀, G, hS₀, hS₀R, hG⟩

end FarFloer.Sutured

end
