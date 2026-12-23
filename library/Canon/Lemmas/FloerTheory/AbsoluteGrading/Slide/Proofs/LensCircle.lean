/-
The regions about the circle inside the lens of a slide.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Slide.Proofs.MiddleRegions
import Canon.Lemmas.FloerAnalysis.HS.SlideModelBuild

/-!
# A circle inside the lens of the old and the slid circle

The old circle and the slid one, a little inside the new one, are exchanged by an inversion.  A
circle a little inside their lens goes to one a little outside both.  With the middle circle of
the kept one and its translate these two bound regions of the chart of a slide.

## Main definitions

* `FloerTheory.AbsoluteGrading.LensCircle`: the margin of such a circle.

## Main results

* `FloerTheory.AbsoluteGrading.LensCircle.chart_mem_slideCore`: between them is the core.
* `FloerTheory.AbsoluteGrading.LensCircle.coordinates_spec`: the coordinates round the circle.
-/

open scoped Topology Real
open Set Function Filter HeegaardFloer FloerAnalysis FloerAnalysis.HS

noncomputable section

namespace FloerAnalysis.HS.SlideBase

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)

/-- A point that is inside a hole by at most three sixteenths of a unit is in the skeleton. -/
theorem mem_skeleton_of_near {l r : ℝ} {c : Fin D.d} (hlen : 16 * B.δ < r - l)
    (hband : B.shell c = roundBand B.chart ((l + r) / 2) ((r - l) / 2) B.δ) {z : ℂ}
    (hin : roundForm l r z < 0)
    (hρ : (r - l) / 2 - 3 * B.δ / 16 ≤ ‖z - (((l + r) / 2 : ℝ) : ℂ)‖) :
    B.chart z ∈ B.skeleton := by
  have hδ := B.δ_pos
  have hR : 0 < (r - l) / 2 := by linarith
  have hk : z ≠ ((l + r) / 2 : ℝ) := fun h => by
    rw [h, sub_self, norm_zero] at hρ
    linarith
  obtain ⟨θ, y, rfl, hy⟩ := exists_roundPoint_eq (R := (r - l) / 2) hR hδ hk
  rw [roundForm_eq_norm] at hin
  set ρ := ‖roundPoint ((l + r) / 2) ((r - l) / 2) B.δ (θ, y) - (((l + r) / 2 : ℝ) : ℂ)‖
  have hρR : ρ < (r - l) / 2 := lt_of_pow_lt_pow_left₀ 2 hR.le (by linarith)
  have hyb : |y| ≤ 1 / 4 := by
    rw [abs_le]
    constructor <;> nlinarith [mul_pos hδ (show 0 < ρ by linarith)]
  rw [show B.chart (roundPoint ((l + r) / 2) ((r - l) / 2) B.δ (θ, y)) = B.shell c (θ, y) by
    rw [hband, roundBand, heightClamp_of_abs_le (hyb.trans (by norm_num))]]
  exact B.shell_mem_skeleton hyb

end FloerAnalysis.HS.SlideBase

namespace FloerTheory.AbsoluteGrading

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)

/-- The left end of the slid circle. -/
abbrev cutLeft : ℝ :=
  B.shape.oldLeft + B.δ / 8

/-- The right end of the slid circle. -/
abbrev cutRight : ℝ :=
  B.shape.outRight - B.δ / 8

/-- The pole of the inversion that exchanges the old and the slid circle. -/
abbrev middlePole : ℝ :=
  flipPole B.shape.oldLeft (cutLeft B) B.shape.oldRight (cutRight B)

/-- That inversion. -/
abbrev middleFlip : ℂ → ℂ :=
  flipMap B.shape.oldLeft (cutLeft B) B.shape.oldRight (cutRight B)

/-- That inversion on the axis. -/
abbrev middleReal : ℝ → ℝ :=
  flipReal B.shape.oldLeft (cutLeft B) B.shape.oldRight (cutRight B)

/-- The centre between those of the kept circle and its translate. -/
def middleCentre : ℝ :=
  (B.shape.keptLeft + B.shape.keptRight) / 2 + B.δ / 16

/-- The radius of the kept circle. -/
def middleRadius : ℝ :=
  (B.shape.keptRight - B.shape.keptLeft) / 2

/-- The distances of a base in their order. -/
theorem middle_order :
    0 < B.δ ∧ B.shape.outLeft + 16 * B.δ < B.shape.oldLeft ∧
      B.shape.oldLeft + 16 * B.δ < B.shape.oldRight ∧
      B.shape.oldRight + 16 * B.δ < B.shape.keptLeft ∧
      B.shape.keptLeft + 16 * B.δ < B.shape.keptRight ∧
      B.shape.keptRight + 16 * B.δ < B.shape.outRight := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
  exact ⟨B.δ_pos, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The diameters of the old and the slid circle interlace. -/
theorem cut_order :
    B.shape.oldLeft < cutLeft B ∧ cutLeft B < B.shape.oldRight ∧
      B.shape.oldRight < cutRight B := by
  obtain ⟨h, h1, h2, h3, h4, h5⟩ := middle_order B
  simp only [cutLeft, cutRight]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The margin of a circle inside the lens of the old and the slid circle. -/
structure LensCircle where
  /-- The margin. -/
  ε : ℝ
  ε_pos : 0 < ε
  ε_le : ε ≤ B.δ / 32
  margin : ∀ t ∈ Ioc 0 (2 * ε), cutLeft B + t < middlePole B ∧
    middlePole B < B.shape.oldRight - t ∧ B.shape.outLeft < middleReal B (cutLeft B + t) ∧
    middleReal B (cutLeft B + t) < B.shape.oldLeft ∧
    cutRight B < middleReal B (B.shape.oldRight - t) ∧
    middleReal B (B.shape.oldRight - t) < B.shape.outRight

/-- Such circles exist. -/
theorem nonempty_lensCircle : Nonempty (LensCircle B) := by
  obtain ⟨h, h1, h2, h3, h4, h5⟩ := middle_order B
  obtain ⟨g1, g2, g3⟩ := cut_order B
  obtain ⟨ε, hε, hm⟩ := exists_flipMargin g1 g2 g3 (L := B.shape.outLeft) (R := B.shape.outRight)
    ((le_add_of_nonneg_right (mul_nonneg (by norm_num) h.le)).trans_lt h1)
        (by show B.shape.outRight - B.δ / 8 < _; linarith)
  exact ⟨⟨min ε (B.δ / 32), lt_min hε (div_pos h (by norm_num)), min_le_right _ _,
    fun t ht => hm t ⟨ht.1, ht.2.trans (by linarith [min_le_left ε (B.δ / 32)])⟩⟩⟩

namespace LensCircle

variable {B} (C : LensCircle B)

/-- The left end of the circle. -/
def left : ℝ :=
  cutLeft B + C.ε

/-- Its right end. -/
def right : ℝ :=
  B.shape.oldRight - C.ε

/-- The left end of its image. -/
def farLeft : ℝ :=
  middleReal B C.left

/-- The right end of its image. -/
def farRight : ℝ :=
  middleReal B C.right

/-- Its form. -/
abbrev inner : ℂ → ℝ :=
  roundForm C.left C.right

/-- The form of its image. -/
abbrev outer : ℂ → ℝ :=
  roundForm C.farLeft C.farRight

/-- All the ends in their order. -/
theorem bounds :
    (B.shape.oldLeft < cutLeft B ∧ cutLeft B < C.left ∧ C.left < middlePole B ∧
      middlePole B < C.right ∧ C.right < B.shape.oldRight) ∧
    (B.shape.outLeft < C.farLeft ∧ C.farLeft < B.shape.oldLeft ∧ cutRight B < C.farRight ∧
      C.farRight < B.shape.outRight) ∧
    (C.left ≤ B.shape.oldLeft + B.δ / 4 ∧ B.shape.oldRight - B.δ / 16 ≤ C.right ∧
      cutRight B = B.shape.outRight - B.δ / 8) ∧
    (0 < middleRadius B ∧ middleCentre B - middleRadius B = B.shape.keptLeft + B.δ / 16 ∧
      middleCentre B + middleRadius B = B.shape.keptRight + B.δ / 16) := by
  obtain ⟨h, -, -, -, h4, -⟩ := middle_order B
  have hε := C.ε_pos
  have hε' := C.ε_le
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := C.margin C.ε ⟨hε, by linarith⟩
  refine ⟨⟨(cut_order B).1, ?_, m1, m2, ?_⟩, ⟨m3, m4, m5, m6⟩, ⟨?_, ?_, rfl⟩, ?_, ?_, ?_⟩ <;>
    simp only [left, right, cutLeft, middleRadius, middleCentre] <;> linarith

/-- The forms of the wide holes and the wide rim. -/
theorem mem_window {z : ℂ}
    (h1 : roundForm (B.shape.outLeft - 4 * B.δ) (B.shape.outRight + 4 * B.δ) z ≤ 0)
    (h2 : 0 ≤ roundForm (B.shape.oldLeft + 4 * B.δ) (B.shape.oldRight - 4 * B.δ) z)
    (h3 : 0 ≤ roundForm (B.shape.keptLeft + 4 * B.δ) (B.shape.keptRight - 4 * B.δ) z) :
    z ∈ B.window := by
  obtain ⟨h, o1, o2, o3, o4, o5⟩ := middle_order B
  refine B.enlarge_subset ⟨?_, ?_, ?_⟩ <;>
    simp only [PantsShape.enlarge, roundForm_eq] at * <;> nlinarith

/-- Signs that follow from signs. -/
theorem signs {z : ℂ} :
    (C.inner z ≤ 0 → roundForm B.shape.oldLeft B.shape.oldRight z < 0) ∧
    (roundForm B.shape.oldLeft B.shape.oldRight z ≤ 0 → C.outer z < 0) ∧
    (C.outer z ≤ 0 →
      roundForm B.shape.outLeft B.shape.outRight z < 0 ∧
      roundForm (B.shape.outLeft - 4 * B.δ) (B.shape.outRight + 4 * B.δ) z < 0) ∧
    (roundForm (B.shape.oldLeft + 4 * B.δ) (B.shape.oldRight - 4 * B.δ) z ≤ 0 → C.inner z < 0) ∧
    (roundForm (B.shape.keptLeft + 4 * B.δ) (B.shape.keptRight - 4 * B.δ) z ≤ 0 →
      0 < roundForm B.shape.oldLeft B.shape.oldRight z ∧ C.outer z < 0 ∧
      roundForm (cutLeft B) (cutRight B) z < 0) := by
  obtain ⟨h, o1, o2, o3, o4, o5⟩ := middle_order B
  obtain ⟨⟨b0, b1, b2, b3, b4⟩, ⟨b5, b6, b7, b8⟩, ⟨b9, b10, b11⟩, -⟩ := C.bounds
  refine ⟨fun h' => roundForm_neg_of_nested (by linarith) (by linarith) (by linarith) h',
    fun h' => roundForm_neg_of_nested b6 (by linarith) (by linarith) h',
    fun h' => ?_,
    fun h' => roundForm_neg_of_nested (by linarith) (by linarith) (by linarith) h',
    fun h' => ⟨roundForm_pos_of_lt (by linarith) (by linarith) (by linarith) h',
      roundForm_neg_of_nested (by linarith) (by linarith) (by linarith) h',
      roundForm_neg_of_nested (by linarith) (by linarith) (by linarith) h'⟩⟩
  have h'' := roundForm_neg_of_nested b5 (by linarith) b8 h'
  exact ⟨h'', roundForm_neg_of_nested (by linarith) (by linarith) (by linarith) h''.le⟩

/-- A point in the middle disc is outside the old circle and the one inside the lens, and inside
the image of the latter and the slid circle. -/
theorem middle_signs {z : ℂ}
    (hz : ‖z - (middleCentre B : ℂ)‖ ≤ middleRadius B + B.δ / 8) :
    0 < C.inner z ∧ C.outer z < 0 ∧ 0 < roundForm B.shape.oldLeft B.shape.oldRight z ∧
      roundForm (cutLeft B) (cutRight B) z < 0 := by
  obtain ⟨h, o1, o2, o3, o4, o5⟩ := middle_order B
  obtain ⟨⟨b0, b1, b2, b3, b4⟩, ⟨b5, b6, b7, b8⟩, ⟨b9, b10, b11⟩, r0, r1, r2⟩ := C.bounds
  set ρ := middleRadius B + B.δ / 8
  have hdisc : roundForm (middleCentre B - ρ) (middleCentre B + ρ) z ≤ 0 := by
    rw [roundForm_eq_norm, show (middleCentre B - ρ + (middleCentre B + ρ)) / 2 = middleCentre B
      by ring, show (middleCentre B + ρ - (middleCentre B - ρ)) / 2 = ρ by ring, sub_nonpos]
    exact pow_le_pow_left₀ (norm_nonneg _) hz 2
  exact ⟨roundForm_pos_of_lt (by linarith) (by linarith) (by linarith) hdisc,
    roundForm_neg_of_nested (by linarith) (by linarith) (by linarith) hdisc,
    roundForm_pos_of_lt (by linarith) (by linarith) (by linarith) hdisc,
    roundForm_neg_of_nested (by linarith) (by linarith) (by linarith) hdisc⟩

/-- The deep part of the kept hole is in the middle disc. -/
theorem norm_lt_of_deep {z : ℂ}
    (hz : roundForm (B.shape.keptLeft + 4 * B.δ) (B.shape.keptRight - 4 * B.δ) z ≤ 0) :
    ‖z - (middleCentre B : ℂ)‖ < middleRadius B - B.δ / 8 := by
  obtain ⟨h, o1, o2, o3, o4, o5⟩ := middle_order B
  set k := (B.shape.keptLeft + B.shape.keptRight) / 2
  rw [roundForm_eq_norm,
    show (B.shape.keptLeft + 4 * B.δ + (B.shape.keptRight - 4 * B.δ)) / 2 = k by ring,
    show (B.shape.keptRight - 4 * B.δ - (B.shape.keptLeft + 4 * B.δ)) / 2 =
      middleRadius B - 4 * B.δ by rw [middleRadius]; ring] at hz
  have hk : ‖z - (k : ℂ)‖ ≤ middleRadius B - 4 * B.δ :=
    le_of_pow_le_pow_left₀ two_ne_zero (by rw [middleRadius]; linarith) (sub_nonpos.1 hz)
  have ht := norm_sub_le_norm_sub_add_norm_sub z (k : ℂ) (middleCentre B : ℂ)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    show k - middleCentre B = -(B.δ / 16) by rw [middleCentre]; exact sub_add_cancel_left _ _,
        abs_neg,
    abs_of_pos (div_pos h (by norm_num) : (0 : ℝ) < B.δ / 16)] at ht
  linarith

/-- The side of the circle away from the pants. -/
def innerSide : Set ℂ :=
  {z | C.inner z < 0 ∧ 0 < roundForm (B.shape.oldLeft + 4 * B.δ) (B.shape.oldRight - 4 * B.δ) z}

/-- The side of its image away from the pants. -/
def outerSide : Set ℂ :=
  {z | roundForm (B.shape.outLeft - 4 * B.δ) (B.shape.outRight + 4 * B.δ) z < 0 ∧ 0 < C.outer z}

/-- The wide region between them and the kept circle. -/
def middle : Set ℂ :=
  {z | C.outer z < 0 ∧ 0 < C.inner z ∧
    0 < roundForm (B.shape.keptLeft + 4 * B.δ) (B.shape.keptRight - 4 * B.δ) z}

/-- The closed region between them and a disc round the kept circles. -/
def closedMiddle : Set ℂ :=
  {z | C.outer z ≤ 0 ∧ 0 ≤ C.inner z ∧
    middleRadius B - B.δ / 8 ≤ ‖z - (middleCentre B : ℂ)‖}

/-- The open region between them and the disc of the middle circle. -/
def between : Set ℂ :=
  {z | C.outer z < 0 ∧ 0 < C.inner z ∧ middleRadius B < ‖z - (middleCentre B : ℂ)‖}

/-- The open region between them and a disc that holds both kept circles. -/
def farMiddle : Set ℂ :=
  {z | C.outer z < 0 ∧ 0 < C.inner z ∧
    0 < roundForm (middleCentre B - (middleRadius B + B.δ / 8))
      (middleCentre B + (middleRadius B + B.δ / 8)) z}

/-- The last condition as a distance. -/
theorem mem_farMiddle {z : ℂ} :
    z ∈ C.farMiddle ↔ C.outer z < 0 ∧ 0 < C.inner z ∧
      middleRadius B + B.δ / 8 < ‖z - (middleCentre B : ℂ)‖ := by
  obtain ⟨h, -⟩ := middle_order B
  obtain ⟨-, -, -, r0, -⟩ := C.bounds
  refine and_congr_right' (and_congr_right' ?_)
  set ρ := middleRadius B + B.δ / 8 with hρ
  rw [roundForm_eq_norm, show (middleCentre B - ρ + (middleCentre B + ρ)) / 2 = middleCentre B
    by ring, show (middleCentre B + ρ - (middleCentre B - ρ)) / 2 = ρ by ring, sub_pos]
  exact pow_lt_pow_iff_left₀ (by linarith) (norm_nonneg _) two_ne_zero

/-- The five regions lie in the window. -/
theorem subset_window :
    C.innerSide ⊆ B.window ∧ C.outerSide ⊆ B.window ∧ C.middle ⊆ B.window ∧
      C.closedMiddle ⊆ B.window ∧ C.farMiddle ⊆ C.closedMiddle := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have hO := C.signs.1 hz.1.le
    exact mem_window (C.signs.2.2.1 (C.signs.2.1 hO.le).le).2.le hz.2.le
      (le_of_not_gt fun h => (C.signs.2.2.2.2 h.le).1.not_gt hO)
  · exact mem_window hz.1.le
      (le_of_not_gt fun h => (C.signs.2.1 (C.signs.1 (C.signs.2.2.2.1 h.le).le).le).not_gt hz.2)
      (le_of_not_gt fun h => (C.signs.2.2.2.2 h.le).2.1.not_gt hz.2)
  · exact mem_window (C.signs.2.2.1 hz.1.le).2.le
      (le_of_not_gt fun h => (C.signs.2.2.2.1 h.le).not_gt hz.2.1) hz.2.2.le
  · exact mem_window (C.signs.2.2.1 hz.1).2.le
      (le_of_not_gt fun h => (C.signs.2.2.2.1 h.le).not_ge hz.2.1)
      (le_of_not_gt fun h => (norm_lt_of_deep h.le).not_ge hz.2.2)
  · obtain ⟨z1, z2, z3⟩ := C.mem_farMiddle.1 hz
    exact ⟨z1.le, z2.le, by linarith [B.δ_pos]⟩

/-- **Between the circles is the core.** -/
theorem chart_mem_slideCore {z : ℂ} (hz : z ∈ C.closedMiddle) : B.chart z ∈ B.slideCore := by
  obtain ⟨h, o1, o2, o3, o4, o5⟩ := middle_order B
  have hε' := C.ε_le
  refine B.skeleton_subset_slideCore ?_
  rcases lt_or_ge (roundForm B.shape.oldLeft B.shape.oldRight z) 0 with hO | hO
  · refine B.mem_skeleton_of_near (lt_sub_iff_add_lt'.2 o2) B.shell_slid hO ?_
    have hi := hz.2.1
    simp only [inner, roundForm_eq_norm] at hi
    have hn : (C.right - C.left) / 2 ≤ ‖z - (((C.left + C.right) / 2 : ℝ) : ℂ)‖ :=
      le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by linarith)
    have ht := norm_sub_le_norm_sub_add_norm_sub z
      (((B.shape.oldLeft + B.shape.oldRight) / 2 : ℝ) : ℂ) (((C.left + C.right) / 2 : ℝ) : ℂ)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show (B.shape.oldLeft + B.shape.oldRight) / 2 - (C.left + C.right) / 2 = -(B.δ / 16) by
        simp only [left, right, cutLeft]; ring,
      abs_neg, abs_of_pos (div_pos h (by norm_num) : (0 : ℝ) < B.δ / 16)] at ht
    simp only [left, right, cutLeft] at hn ht
    linarith
  rcases lt_or_ge (roundForm B.shape.keptLeft B.shape.keptRight z) 0 with hK | hK
  · refine B.mem_skeleton_of_near (by linarith) B.shell_kept hK ?_
    have ht := norm_sub_le_norm_sub_add_norm_sub z
      (((B.shape.keptLeft + B.shape.keptRight) / 2 : ℝ) : ℂ) (middleCentre B : ℂ)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show (B.shape.keptLeft + B.shape.keptRight) / 2 - middleCentre B = -(B.δ / 16) by
        rw [middleCentre]; exact sub_add_cancel_left _ _, abs_neg,
      abs_of_pos (div_pos h (by norm_num) : (0 : ℝ) < B.δ / 16)] at ht
    have := hz.2.2
    simp only [middleRadius] at this
    linarith
  exact Or.inl ⟨z, ⟨(C.signs.2.2.1 hz.1).1.le, hO, hK⟩, rfl⟩

/-- Both circles lie in the closed region between them. -/
theorem mem_closedMiddle_of_eq {z : ℂ} (hz : C.inner z = 0 ∨ C.outer z = 0) :
    z ∈ C.closedMiddle := by
  obtain ⟨h, -⟩ := middle_order B
  rcases hz with hz | hz
  · refine ⟨(C.signs.2.1 (C.signs.1 hz.le).le).le, hz.ge, le_of_not_gt fun h' => ?_⟩
    exact (C.middle_signs (z := z) (by linarith)).1.ne' hz
  · refine ⟨hz.le, le_of_not_gt fun h' => (C.signs.2.1 (C.signs.1 h'.le).le).ne hz,
      le_of_not_gt fun h' => ?_⟩
    exact (C.middle_signs (z := z) (by linarith)).2.1.ne hz

/-- The centre of the circle. -/
def centre : ℝ :=
  (C.left + C.right) / 2

/-- Its radius. -/
def radius : ℝ :=
  (C.right - C.left) / 2

/-- The radius is positive, the width of the coordinates round the circle small. -/
theorem radius_pos : 0 < C.radius ∧ 0 < C.ε / 8 := by
  obtain ⟨⟨-, -, b2, b3, -⟩, -⟩ := C.bounds
  rw [radius]
  exact ⟨by linarith, by linarith [C.ε_pos]⟩

/-- **The coordinates round the circle** and their images: both in the window, with the sides as
the height tells. -/
theorem coordinates_spec {θ y : ℝ} (hy : |y| ≤ 2) {z : ℂ}
    (hz : z = roundPoint C.centre C.radius (C.ε / 8) (θ, y)) :
    z ∈ B.window ∧ middleFlip B z ∈ B.window ∧ z ≠ middlePole B ∧
      roundForm B.shape.oldLeft B.shape.oldRight z < 0 ∧
      0 < roundForm B.shape.oldLeft B.shape.oldRight (middleFlip B z) ∧
      0 < roundForm (cutLeft B) (cutRight B) (middleFlip B z) ∧
      (0 < y → z ∈ C.farMiddle) ∧ (y < 0 → z ∈ C.innerSide) ∧
      (0 < y → middleFlip B z ∈ C.farMiddle) ∧ (y < 0 → middleFlip B z ∈ C.outerSide) ∧
      (y = 0 → C.inner z = 0 ∧ C.outer (middleFlip B z) = 0) := by
  obtain ⟨h, o1, o2, o3, o4, o5⟩ := middle_order B
  obtain ⟨g1, g2, g3⟩ := cut_order B
  obtain ⟨⟨b0, b1, b2, b3, b4⟩, -⟩ := C.bounds
  obtain ⟨hR, hδ'⟩ := C.radius_pos
  have hε := C.ε_pos
  have hε' := C.ε_le
  set ρ := roundRadius C.radius (C.ε / 8) y with hρdef
  obtain ⟨hρ1, hρ2⟩ := abs_le.1 (abs_roundRadius_sub_le hR hδ' hy)
  have hrad : C.radius = (B.shape.oldRight - cutLeft B) / 2 - C.ε := by
    simp only [radius, left, right]; ring
  set t := (B.shape.oldRight - cutLeft B) / 2 - ρ with htdef
  have ht0 : 0 < t := by linarith
  have ht2 : t ≤ 2 * C.ε := by linarith
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := C.margin t ⟨ht0, ht2⟩
  have hcirc : roundForm (cutLeft B + t) (B.shape.oldRight - t) z = 0 := by
    rw [hz, roundForm_roundPoint, ← hρdef, htdef]
    simp only [centre, left, right]
    ring
  obtain ⟨hp1, hp2, hκ, -⟩ := flipPole_spec g1 g2 g3
  obtain ⟨hne, hO, -, hOμ, hCμ, hEμ⟩ := flip_circle_spec g1 g2 g3 ht0 m1 m2 hcirc
  have ho4 : 0 < roundForm (B.shape.oldLeft + 4 * B.δ) (B.shape.oldRight - 4 * B.δ) z :=
    lt_of_not_ge fun h' => (roundForm_neg_of_nested (by simp only [cutLeft]; linarith)
      (by linarith) (by linarith) h').ne hcirc
  have hk4 : 0 < roundForm (B.shape.keptLeft + 4 * B.δ) (B.shape.keptRight - 4 * B.δ) z :=
    lt_of_not_ge fun h' => (C.signs.2.2.2.2 h').1.not_gt hO
  have hk4μ : 0 < roundForm (B.shape.keptLeft + 4 * B.δ) (B.shape.keptRight - 4 * B.δ)
      (middleFlip B z) :=
    lt_of_not_ge fun h' => (C.signs.2.2.2.2 h').2.2.not_gt hCμ
  have houtμ : roundForm (B.shape.outLeft - 4 * B.δ) (B.shape.outRight + 4 * B.δ)
      (middleFlip B z) < 0 :=
    roundForm_neg_of_nested (by linarith) (by linarith) (by linarith)
      (roundForm_neg_of_nested m3 (by linarith) m6 hEμ.le).le
  obtain ⟨s1, s2, s3⟩ := roundForm_flipMap_iff hκ b2 b3 hne
  have hIv : C.inner z = 2 * ρ * (C.ε / 8 * y) := by
    rw [hz, hρdef]
    exact (roundForm_roundPoint_mem (p := 0) (q := 0) (z := (θ, y))
      (show C.left < C.right by linarith)).1
  have hρ0 : 0 < ρ := roundRadius_pos hR y
  refine ⟨mem_window (C.signs.2.2.1 (C.signs.2.1 hO.le).le).2.le ho4.le hk4.le,
    mem_window houtμ.le
      (le_of_not_gt fun h' => hOμ.not_gt (C.signs.1 (C.signs.2.2.2.1 h'.le).le)) hk4μ.le,
    hne, hO, hOμ, hCμ, fun hy0 => C.mem_farMiddle.2 ⟨C.signs.2.1 hO.le, ?_,
      lt_of_not_ge fun h' => (C.middle_signs h').2.2.1.not_gt hO⟩,
    fun hy0 => ⟨?_, ho4⟩,
    fun hy0 => C.mem_farMiddle.2 ⟨s1.2 ?_, lt_of_not_ge fun h' => hOμ.not_gt (C.signs.1 h'),
      lt_of_not_ge fun h' => hCμ.not_gt (C.middle_signs h').2.2.2⟩,
    fun hy0 => ⟨houtμ, s2.2 ?_⟩, fun hy0 => ⟨?_, s3.2 ?_⟩⟩
  · rw [hIv]; positivity
  · rw [hIv]; exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg hδ' hy0)
  · show 0 < C.inner z; rw [hIv]; positivity
  · show C.inner z < 0
    rw [hIv]; exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg hδ' hy0)
  · rw [hIv, hy0]; ring
  · show C.inner z = 0
    rw [hIv, hy0]; ring

/-- A zero of the form is a point of the coordinates of height zero. -/
theorem exists_angle {z : ℂ} (hz : C.inner z = 0) :
    ∃ θ, roundPoint C.centre C.radius (C.ε / 8) (θ, 0) = z := by
  obtain ⟨hR, hδ'⟩ := C.radius_pos
  have hn : ‖z - (C.centre : ℂ)‖ = C.radius := by
    rw [inner, roundForm_eq_norm, sub_eq_zero] at hz
    exact (pow_left_inj₀ (norm_nonneg _) hR.le two_ne_zero).1 hz
  obtain ⟨θ, y, hθ, hy⟩ := exists_roundPoint_eq (k := C.centre) hR hδ' (z := z) fun e => by
    rw [e, sub_self, norm_zero] at hn
    exact hR.not_ge hn.ge
  rw [hn, sub_self] at hy
  have hy0 : y = 0 := by simpa [hR.ne', hδ'.ne'] using hy.symm
  exact ⟨θ, hy0 ▸ hθ⟩

/-- A point of the image circle is the image of such a point. -/
theorem exists_outer_angle {z : ℂ} (hz : C.outer z = 0) :
    z ≠ middlePole B ∧
      ∃ θ, middleFlip B (roundPoint C.centre C.radius (C.ε / 8) (θ, 0)) = z := by
  obtain ⟨g1, g2, g3⟩ := cut_order B
  obtain ⟨hp1, hp2, hκ, -⟩ := flipPole_spec g1 g2 g3
  obtain ⟨⟨b0, b1, b2, b3, b4⟩, -⟩ := C.bounds
  have hzp : z ≠ middlePole B := fun e => by
    have hm : roundForm B.shape.oldLeft B.shape.oldRight z < 0 := by
      rw [e]
      simp only [roundForm_eq, Complex.ofReal_re, Complex.ofReal_im]
      nlinarith
    exact (C.signs.2.1 hm.le).ne hz
  obtain ⟨hμp, hμμ, -⟩ := flipMap_spec hκ.ne' hzp
  have h0 : C.inner (middleFlip B z) = 0 := (roundForm_flipMap_iff hκ b2 b3 hμp).2.2.1 (by
    show C.outer (middleFlip B (middleFlip B z)) = 0
    rw [show middleFlip B (middleFlip B z) = z from hμμ]
    exact hz)
  obtain ⟨θ, hθ⟩ := C.exists_angle h0
  exact ⟨hzp, θ, by rw [hθ]; exact hμμ⟩

/-- The regions are connected and hold the marks at the rims. -/
theorem connected_spec :
    IsPreconnected C.innerSide ∧ IsPreconnected C.outerSide ∧ IsPreconnected C.middle ∧
      IsPreconnected C.farMiddle ∧ (B.modelMark 2 : ℂ) ∈ C.innerSide ∧
      (B.modelMark 0 : ℂ) ∈ C.outerSide ∧ (B.modelMark 4 : ℂ) ∈ C.middle := by
  obtain ⟨h, o1, o2, o3, o4, o5⟩ := middle_order B
  obtain ⟨⟨b0, b1, b2, b3, b4⟩, ⟨b5, b6, b7, b8⟩, ⟨b9, b10, b11⟩, r0, r1, r2⟩ := C.bounds
  refine ⟨isPreconnected_roundAnnulus (by linarith) (by linarith) (by linarith),
    isPreconnected_roundAnnulus (by linarith) (by linarith) (by linarith),
    PantsShape.isPreconnected_openPants ⟨C.farLeft, C.left, C.right,
      B.shape.keptLeft + 4 * B.δ, B.shape.keptRight - 4 * B.δ, C.farRight, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩,
    PantsShape.isPreconnected_openPants ⟨C.farLeft, C.left, C.right,
      middleCentre B - (middleRadius B + B.δ / 8), middleCentre B + (middleRadius B + B.δ / 8),
      C.farRight, by linarith, by linarith, by linarith, by linarith, by linarith⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩ <;> simp [inner, SlideBase.modelMark, roundForm_eq] <;> nlinarith
  · refine ⟨?_, ?_⟩ <;> simp [outer, SlideBase.modelMark, roundForm_eq] <;> nlinarith
  · refine ⟨?_, ?_, ?_⟩ <;> simp [inner, outer, SlideBase.modelMark, roundForm_eq] <;> nlinarith

end LensCircle

end FloerTheory.AbsoluteGrading
