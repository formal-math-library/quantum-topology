import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Jordan.NestedIsotopy
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.GenusTwoCurves
import Canon.Lemmas.Surface.CurveSystem

/-!
# The pairs of pants of the standard surface of genus two

The standard closed surface of genus two, `z² = Φ (x, y)` with
`Φ = (1 - x² - y²) ((x + 1/2)² + y² - 1/36) ((x - 1/2)² + y² - 1/36)`, is the double of the unit
disc with two round holes.  Its three seams, the outer seam and the boundary circles of the two
holes, cut it into two sheets `z > 0` and `z < 0`, each a copy of the open disc with two holes, a
pair of pants.

The main result is `FurtherProofs.DInvariant.Surface.GenusTwo.ambientIsotopic_seam_of_disjoint`: a
simple closed curve on the surface that is not contractible and does not meet the seams is ambient
isotopic to one of them.

## Steps

* `FurtherProofs.DInvariant.Surface.GenusTwo.prof`,
  `FurtherProofs.DInvariant.Surface.GenusTwo.proj`,
  `FurtherProofs.DInvariant.Surface.GenusTwo.sheetPt`,
  `FurtherProofs.DInvariant.Surface.GenusTwo.upper`: the function `Φ`, the projection to the plane
  and the two sheets.
* `FurtherProofs.DInvariant.Surface.GenusTwo.radialRefl`: the radial reflection in a circle, which
  unfolds a collar of a seam in the lower sheet to the other side of the seam in the plane.
* `FurtherProofs.DInvariant.Surface.GenusTwo.chart`,
  `FurtherProofs.DInvariant.Surface.GenusTwo.chartInv`: the chart of the upper sheet together with
  a collar of one seam in the lower sheet, and `Surface.GenusTwo.ambientIsotopic_chartInv_image`: an
  isotopy of the plane with compact support in the image of the chart gives an ambient isotopy of
  the surface.
* The projection of a curve in the upper sheet is a Jordan curve in the disc with two holes. If no
  hole lies inside it, the curve bounds a disc; if one hole does, it is isotopic to the boundary
  circle of that hole; if both do, it is isotopic to the outer seam
  (`FurtherProofs.DInvariant.Jordan.isotopicIn_of_subset_inside`).
* A curve in the lower sheet is the mirror image of one in the upper sheet.

This file contains lemmas only; the definitions are auxiliary constructions for them.
-/

open Topology Set Metric

noncomputable section

namespace FurtherProofs.DInvariant.Surface.GenusTwo

open _root_.Surface

open FurtherProofs.DInvariant

/-! ### The profile and the sheets -/

/-- The function `Φ` of the plane with `z² = Φ (x, y)` on the standard surface of genus two. -/
def prof (w : ℂ) : ℝ :=
  (1 - w.re ^ 2 - w.im ^ 2) *
    (((w.re + 1 / 2) ^ 2 + w.im ^ 2 - 1 / 36) * ((w.re - 1 / 2) ^ 2 + w.im ^ 2 - 1 / 36))

/-- The profile is continuous. -/
theorem continuous_prof : Continuous prof := by
  unfold prof
  fun_prop

/-- The projection `(x, y, z) ↦ x + i y` of the surface to the plane. -/
def proj (q : standard 2) : ℂ :=
  ⟨(q : EuclideanSpace ℝ (Fin 3)) 0, (q : EuclideanSpace ℝ (Fin 3)) 1⟩

/-- The projection to the plane is continuous. -/
theorem continuous_proj : Continuous proj := by
  have h0 : Continuous fun q : standard 2 => (q : EuclideanSpace ℝ (Fin 3)) 0 := by fun_prop
  have h1 : Continuous fun q : standard 2 => (q : EuclideanSpace ℝ (Fin 3)) 1 := by fun_prop
  exact (Complex.equivRealProdCLM.symm.continuous.comp (h0.prodMk h1)).congr fun q => rfl

/-- The height of a point of the surface is continuous. -/
theorem continuous_height : Continuous fun q : standard 2 => (q : EuclideanSpace ℝ (Fin 3)) 2 := by
  fun_prop

/-- The equation of the surface: the square of the height is the profile of the projection. -/
theorem sq_height (q : standard 2) :
    (q : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = prof (proj q) :=
  (mem_iff _).1 q.2

/-- The point over `w` at the height `s √Φ(w)`. -/
def sheetPt (s : ℝ) (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[w.re, w.im, s * Real.sqrt (prof w)]

/-- The points of the two sheets depend continuously on the point of the plane. -/
theorem continuous_sheetPt (s : ℝ) : Continuous (sheetPt s) :=
  continuous_vec3 Complex.continuous_re Complex.continuous_im
    (continuous_const.mul (Real.continuous_sqrt.comp continuous_prof))

/-- Over a point where the profile is non-negative, the points at the heights `± √Φ` lie on the
surface. -/
theorem sheetPt_mem {s : ℝ} (hs : s ^ 2 = 1) {w : ℂ} (hw : 0 ≤ prof w) :
    sheetPt s w ∈ standard 2 := by
  rw [mem_iff]
  show (s * Real.sqrt (prof w)) ^ 2 = prof w
  rw [mul_pow, hs, one_mul, Real.sq_sqrt hw]

/-- A map into `ℝ³` as a map into the surface; where its value is not on the surface, a base
point is taken. -/
def toSurface (F : ℂ → EuclideanSpace ℝ (Fin 3)) (w : ℂ) : standard 2 :=
  haveI := Classical.propDecidable (F w ∈ standard 2)
  if h : F w ∈ standard 2 then ⟨F w, h⟩ else outerLoop 1

/-- The value of `toSurface`, where the map takes its value on the surface. -/
theorem coe_toSurface {F : ℂ → EuclideanSpace ℝ (Fin 3)} {w : ℂ} (h : F w ∈ standard 2) :
    (toSurface F w : EuclideanSpace ℝ (Fin 3)) = F w := by
  rw [toSurface, dif_pos h]

/-- A map that is continuous on a set and takes its values on the surface there is continuous
there as a map into the surface. -/
theorem continuousOn_toSurface {F : ℂ → EuclideanSpace ℝ (Fin 3)} {E : Set ℂ}
    (hF : ContinuousOn F E) (hmem : ∀ w ∈ E, F w ∈ standard 2) :
    ContinuousOn (toSurface F) E := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : E.domRestrict (toSurface F) = fun w : E => (⟨F w, hmem w w.2⟩ : standard 2) := by
    funext w
    exact Subtype.ext (coe_toSurface (hmem w w.2))
  rw [this]
  exact (continuousOn_iff_continuous_domRestrict.1 hF).subtype_mk _

/-- The upper sheet: the point of the surface over `w` at the height `√Φ(w)`. -/
def upper : ℂ → standard 2 := toSurface (sheetPt 1)

/-- The coordinates of a point of the upper sheet. -/
theorem coe_upper {w : ℂ} (hw : 0 ≤ prof w) :
    (upper w : EuclideanSpace ℝ (Fin 3)) = sheetPt 1 w :=
  coe_toSurface (sheetPt_mem (one_pow 2) hw)

/-- The upper sheet is continuous on the closed region where the profile is non-negative. -/
theorem continuousOn_upper : ContinuousOn upper {w | 0 ≤ prof w} :=
  continuousOn_toSurface (continuous_sheetPt 1).continuousOn
    fun _ hw => sheetPt_mem (one_pow 2) hw

/-- The projection of a point of the upper sheet. -/
theorem proj_upper {w : ℂ} (hw : 0 ≤ prof w) : proj (upper w) = w := by
  apply Complex.ext
  · show (upper w : EuclideanSpace ℝ (Fin 3)) 0 = w.re
    rw [coe_upper hw]
    rfl
  · show (upper w : EuclideanSpace ℝ (Fin 3)) 1 = w.im
    rw [coe_upper hw]
    rfl

/-- A point of the surface of non-negative height is the point of the upper sheet over its
projection. -/
theorem upper_proj {q : standard 2} (hq : 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 2) :
    upper (proj q) = q := by
  have hw : 0 ≤ prof (proj q) := by rw [← sq_height]; positivity
  refine Subtype.ext ?_
  rw [coe_upper hw]
  refine vec3_ext rfl rfl ?_
  show 1 * Real.sqrt (prof (proj q)) = (q : EuclideanSpace ℝ (Fin 3)) 2
  rw [← sq_height, Real.sqrt_sq hq, one_mul]

/-! ### The radial reflection in a circle -/

/-- The radial reflection in the circle of centre `c` and radius `r`: a point at the distance
`d` from `c` goes to the point of the same ray from `c` at the distance `2 r - d`. -/
def radialRefl (c : ℂ) (r : ℝ) (w : ℂ) : ℂ :=
  c + ((2 * r / ‖w - c‖ - 1 : ℝ) : ℂ) * (w - c)

/-- The open collar of width `d` of the circle of centre `c` and radius `r`. -/
def collar (c : ℂ) (r d : ℝ) : Set ℂ :=
  {w | r - d < ‖w - c‖ ∧ ‖w - c‖ < r + d}

/-- A collar is open. -/
theorem isOpen_collar (c : ℂ) (r d : ℝ) : IsOpen (collar c r d) := by
  have hn : Continuous fun w : ℂ => ‖w - c‖ := by fun_prop
  exact (isOpen_lt continuous_const hn).inter (isOpen_lt hn continuous_const)

/-- A collar of width at most the radius does not contain the centre. -/
theorem norm_pos_of_mem_collar {c : ℂ} {r d : ℝ} {w : ℂ} (hdr : d ≤ r) (hw : w ∈ collar c r d) :
    0 < ‖w - c‖ := by
  have := hw.1
  exact (sub_nonneg.2 hdr).trans_lt this

/-- The distance of a reflected point to the centre. -/
theorem norm_radialRefl_sub {c : ℂ} {r : ℝ} {w : ℂ} (h0 : 0 < ‖w - c‖) (h2 : ‖w - c‖ ≤ 2 * r) :
    ‖radialRefl c r w - c‖ = 2 * r - ‖w - c‖ := by
  have h1 : 0 ≤ 2 * r / ‖w - c‖ - 1 := by
    rw [sub_nonneg, le_div_iff₀ h0]
    linarith
  unfold radialRefl
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1, sub_mul,
    div_mul_cancel₀ _ h0.ne', one_mul]

/-- The radial reflection is an involution of the punctured disc of radius `2 r`. -/
theorem radialRefl_radialRefl {c : ℂ} {r : ℝ} {w : ℂ} (h0 : 0 < ‖w - c‖) (h2 : ‖w - c‖ < 2 * r) :
    radialRefl c r (radialRefl c r w) = w := by
  have hn := norm_radialRefl_sub h0 h2.le
  have hd : 0 < 2 * r - ‖w - c‖ := sub_pos.2 h2
  have hsub : radialRefl c r w - c = ((2 * r / ‖w - c‖ - 1 : ℝ) : ℂ) * (w - c) := by
    unfold radialRefl
    exact add_sub_cancel_left _ _
  have key : (2 * r / (2 * r - ‖w - c‖) - 1) * (2 * r / ‖w - c‖ - 1) = 1 := by
    have h0' := h0.ne'
    have hd' := hd.ne'
    field_simp
    exact sub_sub_cancel _ _
  calc radialRefl c r (radialRefl c r w)
      = c + ((2 * r / ‖radialRefl c r w - c‖ - 1 : ℝ) : ℂ) * (radialRefl c r w - c) := rfl
    _ = c + (((2 * r / (2 * r - ‖w - c‖) - 1) * (2 * r / ‖w - c‖ - 1) : ℝ) : ℂ) * (w - c) := by
      rw [hn, hsub]
      push_cast
      ring
    _ = w := by
      rw [key]
      push_cast
      ring

/-- The radial reflection fixes the points of the circle. -/
theorem radialRefl_of_norm_eq {c : ℂ} {r : ℝ} {w : ℂ} (hr : 0 < r) (h : ‖w - c‖ = r) :
    radialRefl c r w = w := by
  unfold radialRefl
  rw [h, mul_div_assoc, div_self hr.ne']
  norm_num

/-- The radial reflection is continuous away from the centre. -/
theorem continuousOn_radialRefl (c : ℂ) (r : ℝ) : ContinuousOn (radialRefl c r) {c}ᶜ := by
  unfold radialRefl
  refine continuousOn_const.add (ContinuousOn.mul ?_ (by fun_prop))
  refine Complex.continuous_ofReal.comp_continuousOn ?_
  refine (ContinuousOn.div continuousOn_const (by fun_prop) ?_).sub continuousOn_const
  intro w hw
  exact norm_ne_zero_iff.2 (sub_ne_zero.2 hw)

/-- The radial reflection maps a collar of width at most the radius into itself. -/
theorem radialRefl_mem_collar {c : ℂ} {r d : ℝ} {w : ℂ} (hdr : d ≤ r) (hw : w ∈ collar c r d) :
    radialRefl c r w ∈ collar c r d := by
  have h0 := norm_pos_of_mem_collar hdr hw
  have h1 := hw.1
  have h2 := hw.2
  have hn : ‖radialRefl c r w - c‖ = 2 * r - ‖w - c‖ := norm_radialRefl_sub h0 (by linarith)
  show r - d < ‖radialRefl c r w - c‖ ∧ ‖radialRefl c r w - c‖ < r + d
  rw [hn]
  constructor <;> linarith

/-- The radial reflection is continuous on a collar of width at most the radius. -/
theorem continuousOn_radialRefl_collar (c : ℂ) {r d : ℝ} (hdr : d ≤ r) :
    ContinuousOn (radialRefl c r) (collar c r d) :=
  (continuousOn_radialRefl c r).mono fun w hw hwc => by
    have := norm_pos_of_mem_collar hdr hw
    rw [mem_singleton_iff.1 hwc, sub_self, norm_zero] at this
    exact lt_irrefl _ this

/-! ### The chart at a seam -/

/-- The chart at the seam of centre `c` and radius `r`: a point of non-negative height goes to
its projection, a point of negative height to the radial reflection of its projection. -/
def chart (c : ℂ) (r : ℝ) (q : standard 2) : ℂ :=
  if 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 2 then proj q else radialRefl c r (proj q)

/-- The inverse of the chart at a seam, with values in `ℝ³`. -/
def chartInvRaw (c : ℂ) (r : ℝ) (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  if 0 ≤ prof w then sheetPt 1 w else sheetPt (-1) (radialRefl c r w)

/-- The inverse of the chart at a seam. -/
def chartInv (c : ℂ) (r : ℝ) : ℂ → standard 2 :=
  toSurface (chartInvRaw c r)

/-- Where the profile is non-negative, the inverse chart is the upper sheet. -/
theorem chartInv_of_nonneg (c : ℂ) (r : ℝ) {w : ℂ} (hw : 0 ≤ prof w) :
    chartInv c r w = upper w := by
  have h : chartInvRaw c r w = sheetPt 1 w := if_pos hw
  refine Subtype.ext ?_
  rw [chartInv, coe_toSurface (by rw [h]; exact sheetPt_mem (one_pow 2) hw), h, coe_upper hw]

/-- The circle of centre `c` and radius `r` is a *seam* with a collar of width `d`: in the
collar the profile vanishes only on the circle, and the radial reflection changes its sign. -/
structure IsSeam (c : ℂ) (r d : ℝ) : Prop where
  /-- The collar has positive width. -/
  pos : 0 < d
  /-- The width of the collar is at most the radius. -/
  le : d ≤ r
  /-- The reflection maps the part of the collar with positive profile to negative profile. -/
  neg_of_pos : ∀ w ∈ collar c r d, 0 < prof w → prof (radialRefl c r w) < 0
  /-- The reflection maps the part of the collar with negative profile to positive profile. -/
  pos_of_neg : ∀ w ∈ collar c r d, prof w < 0 → 0 < prof (radialRefl c r w)
  /-- In the collar the profile vanishes only on the circle. -/
  norm_of_zero : ∀ w ∈ collar c r d, prof w = 0 → ‖w - c‖ = r

namespace IsSeam

variable {c : ℂ} {r d : ℝ}

/-- The reflection fixes the zeros of the profile in the collar. -/
theorem radialRefl_eq (h : IsSeam c r d) {w : ℂ} (hw : w ∈ collar c r d) (h0 : prof w = 0) :
    radialRefl c r w = w :=
  radialRefl_of_norm_eq (h.pos.trans_le h.le) (h.norm_of_zero w hw h0)

/-- The reflection is an involution of the collar. -/
theorem radialRefl_radialRefl (h : IsSeam c r d) {w : ℂ} (hw : w ∈ collar c r d) :
    radialRefl c r (radialRefl c r w) = w :=
  GenusTwo.radialRefl_radialRefl (norm_pos_of_mem_collar h.le hw) (by
    have := hw.2
    have := h.le
    linarith)

/-- On the image of the chart, the inverse chart takes its values on the surface. -/
theorem chartInvRaw_mem (h : IsSeam c r d) {w : ℂ} (hw : w ∈ {w | 0 < prof w} ∪ collar c r d) :
    chartInvRaw c r w ∈ standard 2 := by
  unfold chartInvRaw
  split_ifs with h0
  · exact sheetPt_mem (one_pow 2) h0
  · have hwc : w ∈ collar c r d := hw.resolve_left fun h' => h0 (le_of_lt h')
    exact sheetPt_mem (by norm_num) (h.pos_of_neg w hwc (not_le.1 h0)).le

/-- The inverse chart is continuous on the image of the chart. -/
theorem continuousOn_chartInv (h : IsSeam c r d) :
    ContinuousOn (chartInv c r) ({w | 0 < prof w} ∪ collar c r d) := by
  refine continuousOn_toSurface ?_ fun w hw => h.chartInvRaw_mem hw
  refine ContinuousOn.union_of_isOpen ?_ ?_ (isOpen_lt continuous_const continuous_prof)
    (isOpen_collar c r d)
  · exact (continuous_sheetPt 1).continuousOn.congr fun w hw => if_pos (le_of_lt hw)
  · rw [continuousOn_iff_continuous_domRestrict]
    have hρ : Continuous fun w : collar c r d => radialRefl c r w :=
      continuousOn_iff_continuous_domRestrict.1 (continuousOn_radialRefl_collar c h.le)
    exact Continuous.if_le ((continuous_sheetPt 1).comp continuous_subtype_val)
      ((continuous_sheetPt (-1)).comp hρ) continuous_const
      (continuous_prof.comp continuous_subtype_val) fun w hw => by
        have h0 : prof w = 0 := hw.symm
        show sheetPt 1 w = sheetPt (-1) (radialRefl c r w)
        rw [h.radialRefl_eq w.2 h0]
        unfold sheetPt
        rw [h0, Real.sqrt_zero, mul_zero, mul_zero]

/-- The coordinates of a value of the inverse chart. -/
theorem coe_chartInv (h : IsSeam c r d) {w : ℂ} (hw : w ∈ {w | 0 < prof w} ∪ collar c r d) :
    (chartInv c r w : EuclideanSpace ℝ (Fin 3)) = chartInvRaw c r w :=
  coe_toSurface (h.chartInvRaw_mem hw)

end IsSeam

/-- The domain of the chart at a seam: the upper sheet and the part of the surface over the
collar of the seam. -/
def chartDomain (c : ℂ) (r d : ℝ) : Set (standard 2) :=
  {q | 0 < (q : EuclideanSpace ℝ (Fin 3)) 2} ∪ proj ⁻¹' collar c r d

/-- The domain of the chart at a seam is open. -/
theorem isOpen_chartDomain (c : ℂ) (r d : ℝ) : IsOpen (chartDomain c r d) :=
  (isOpen_lt continuous_const continuous_height).union
    ((isOpen_collar c r d).preimage continuous_proj)

/-- The projection of a point of the surface with the coordinates of a point of a sheet. -/
theorem proj_eq_of_coe {q : standard 2} {s : ℝ} {w : ℂ}
    (hq : (q : EuclideanSpace ℝ (Fin 3)) = sheetPt s w) : proj q = w := by
  apply Complex.ext
  · show (q : EuclideanSpace ℝ (Fin 3)) 0 = w.re
    rw [hq]
    rfl
  · show (q : EuclideanSpace ℝ (Fin 3)) 1 = w.im
    rw [hq]
    rfl

/-- The height of a point of the surface with the coordinates of a point of a sheet. -/
theorem height_eq_of_coe {q : standard 2} {s : ℝ} {w : ℂ}
    (hq : (q : EuclideanSpace ℝ (Fin 3)) = sheetPt s w) :
    (q : EuclideanSpace ℝ (Fin 3)) 2 = s * Real.sqrt (prof w) := by
  rw [hq]
  rfl

namespace IsSeam

variable {c : ℂ} {r d : ℝ}

/-- The chart at a seam is continuous on its domain. -/
theorem continuousOn_chart (h : IsSeam c r d) : ContinuousOn (chart c r) (chartDomain c r d) := by
  refine ContinuousOn.union_of_isOpen ?_ ?_ (isOpen_lt continuous_const continuous_height)
    ((isOpen_collar c r d).preimage continuous_proj)
  · exact continuous_proj.continuousOn.congr fun q hq => if_pos (le_of_lt hq)
  · rw [continuousOn_iff_continuous_domRestrict]
    have hρ : Continuous fun q : proj ⁻¹' collar c r d => radialRefl c r (proj q) :=
      (continuousOn_radialRefl_collar c h.le).comp_continuous
        (continuous_proj.comp continuous_subtype_val) fun q => q.2
    exact Continuous.if_le (continuous_proj.comp continuous_subtype_val) hρ continuous_const
      (continuous_height.comp continuous_subtype_val) fun q hq => by
        have h0 : prof (proj q) = 0 := by
          rw [← sq_height, ← hq]
          norm_num
        exact (h.radialRefl_eq q.2 h0).symm

/-- The chart at a seam maps its domain into the region with positive profile together with the
collar. -/
theorem chart_mem (h : IsSeam c r d) {q : standard 2} (hq : q ∈ chartDomain c r d) :
    chart c r q ∈ {w | 0 < prof w} ∪ collar c r d := by
  unfold chart
  split_ifs with h0
  · rcases hq with hq | hq
    · left
      show 0 < prof (proj q)
      rw [← sq_height]
      exact pow_pos hq 2
    · exact Or.inr hq
  · have hq' : proj q ∈ collar c r d := hq.resolve_left fun h' => h0 (le_of_lt h')
    exact Or.inr (radialRefl_mem_collar h.le hq')

/-- The inverse chart maps the region with positive profile and the collar into the domain of
the chart. -/
theorem chartInv_mem (h : IsSeam c r d) {w : ℂ} (hw : w ∈ {w | 0 < prof w} ∪ collar c r d) :
    chartInv c r w ∈ chartDomain c r d := by
  have hcoe := h.coe_chartInv hw
  unfold chartInvRaw at hcoe
  split_ifs at hcoe with h0
  · rcases hw with hw | hw
    · left
      show 0 < (chartInv c r w : EuclideanSpace ℝ (Fin 3)) 2
      rw [height_eq_of_coe hcoe, one_mul]
      exact Real.sqrt_pos.2 hw
    · right
      show proj (chartInv c r w) ∈ collar c r d
      rw [proj_eq_of_coe hcoe]
      exact hw
  · have hwc : w ∈ collar c r d := hw.resolve_left fun h' => h0 (le_of_lt h')
    right
    show proj (chartInv c r w) ∈ collar c r d
    rw [proj_eq_of_coe hcoe]
    exact radialRefl_mem_collar h.le hwc

/-- The chart is a left inverse of the inverse chart. -/
theorem chart_chartInv (h : IsSeam c r d) {w : ℂ} (hw : w ∈ {w | 0 < prof w} ∪ collar c r d) :
    chart c r (chartInv c r w) = w := by
  have hcoe := h.coe_chartInv hw
  unfold chartInvRaw at hcoe
  split_ifs at hcoe with h0
  · have hh : 0 ≤ (chartInv c r w : EuclideanSpace ℝ (Fin 3)) 2 := by
      rw [height_eq_of_coe hcoe, one_mul]
      exact Real.sqrt_nonneg _
    rw [chart, if_pos hh, proj_eq_of_coe hcoe]
  · have hwc : w ∈ collar c r d := hw.resolve_left fun h' => h0 (le_of_lt h')
    have hpos := h.pos_of_neg w hwc (not_le.1 h0)
    have hh : ¬ 0 ≤ (chartInv c r w : EuclideanSpace ℝ (Fin 3)) 2 := by
      rw [height_eq_of_coe hcoe, not_le]
      have := Real.sqrt_pos.2 hpos
      exact mul_neg_of_neg_of_pos (by norm_num) this
    rw [chart, if_neg hh, proj_eq_of_coe hcoe, h.radialRefl_radialRefl hwc]

/-- The inverse chart is a left inverse of the chart. -/
theorem chartInv_chart (h : IsSeam c r d) {q : standard 2} (hq : q ∈ chartDomain c r d) :
    chartInv c r (chart c r q) = q := by
  by_cases h0 : 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 2
  · have hw : 0 ≤ prof (proj q) := by
      rw [← sq_height]
      positivity
    rw [chart, if_pos h0, chartInv_of_nonneg c r hw, upper_proj h0]
  · have hq' : proj q ∈ collar c r d := hq.resolve_left fun h' => h0 (le_of_lt h')
    have hpos : 0 < prof (proj q) := by
      rw [← sq_height]
      exact sq_pos_of_neg (not_le.1 h0)
    have hneg := h.neg_of_pos _ hq' hpos
    have hmem : radialRefl c r (proj q) ∈ {w | 0 < prof w} ∪ collar c r d :=
      Or.inr (radialRefl_mem_collar h.le hq')
    have hcoe := h.coe_chartInv hmem
    rw [chartInvRaw, if_neg (not_le.2 hneg), h.radialRefl_radialRefl hq'] at hcoe
    rw [chart, if_neg h0]
    refine Subtype.ext ?_
    rw [hcoe]
    refine vec3_ext rfl rfl ?_
    show -1 * Real.sqrt (prof (proj q)) = (q : EuclideanSpace ℝ (Fin 3)) 2
    rw [← sq_height, Real.sqrt_sq_eq_abs, abs_of_neg (not_le.1 h0)]
    ring

/-- **Transport of a planar isotopy to the surface.** An isotopy of the plane with compact
support in the image of the chart at a seam, carrying `S` onto `T`, gives an ambient isotopy of
the surface that carries the preimage of `S` under the chart onto that of `T`. -/
theorem ambientIsotopic_chartInv_image (h : IsSeam c r d) {S T : Set ℂ}
    (hS : S ⊆ {w | 0 < prof w} ∪ collar c r d)
    (hST : Jordan.IsotopicIn ({w | 0 < prof w} ∪ collar c r d) S T) :
    Knot.AmbientIsotopic (chartInv c r '' S) (chartInv c r '' T) := by
  obtain ⟨K, hK, h0, h1, A, hA, hAE, hfix⟩ := hST
  obtain ⟨H, hHc, hH0, hHimg⟩ := Jordan.exists_isotopy_conjugate (isOpen_chartDomain c r d)
    h.continuousOn_chartInv h.continuousOn_chart (fun w hw => h.chartInv_mem hw)
    (fun q hq => h.chart_mem hq) (fun w hw => h.chart_chartInv hw)
    (fun q hq => h.chartInv_chart hq) hK h0 hA hAE hfix
  exact ⟨H, hHc, hH0, by rw [hHimg 1 S hS, h1]⟩

end IsSeam

/-! ### The three seams -/

/-- The square of the distance to a point of the real axis. -/
theorem norm_sub_ofReal_sq (w : ℂ) (a : ℝ) : ‖w - (a : ℂ)‖ ^ 2 = (w.re - a) ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  ring

/-- The square of the norm of a complex number. -/
theorem norm_sq_eq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- A product with a positive left factor is negative exactly when its right factor is. -/
theorem mul_neg_iff_left {a b : ℝ} (ha : 0 < a) : a * b < 0 ↔ b < 0 :=
  ⟨fun h => by
    by_contra hb
    exact absurd (mul_nonneg ha.le (not_lt.1 hb)) (not_le.2 h),
    fun h => mul_neg_of_pos_of_neg ha h⟩

/-- A product with a positive right factor is negative exactly when its left factor is. -/
theorem mul_neg_iff_right {a b : ℝ} (ha : 0 < a) : b * a < 0 ↔ b < 0 := by
  rw [mul_comm]
  exact mul_neg_iff_left ha

/-- A circle whose collar is cut by the profile into an outer part, where the profile is
positive, and an inner part, where it is negative, is a seam. -/
theorem isSeam_of_pos_iff_lt {c : ℂ} {r d : ℝ} (hd : 0 < d) (hdr : d ≤ r)
    (hpos : ∀ w ∈ collar c r d, (0 < prof w ↔ r < ‖w - c‖))
    (hneg : ∀ w ∈ collar c r d, (prof w < 0 ↔ ‖w - c‖ < r)) : IsSeam c r d := by
  have hn : ∀ w ∈ collar c r d, ‖radialRefl c r w - c‖ = 2 * r - ‖w - c‖ := fun w hw =>
    norm_radialRefl_sub (norm_pos_of_mem_collar hdr hw) (by
      have := hw.2
      linarith)
  refine ⟨hd, hdr, fun w hw h => ?_, fun w hw h => ?_, fun w hw h => ?_⟩
  · rw [hneg _ (radialRefl_mem_collar hdr hw), hn w hw]
    have := (hpos w hw).1 h
    linarith
  · rw [hpos _ (radialRefl_mem_collar hdr hw), hn w hw]
    have := (hneg w hw).1 h
    linarith
  · have h1 : ¬ r < ‖w - c‖ := fun h' => absurd ((hpos w hw).2 h') (by rw [h]; exact lt_irrefl _)
    have h2 : ¬ ‖w - c‖ < r := fun h' => absurd ((hneg w hw).2 h') (by rw [h]; exact lt_irrefl _)
    exact le_antisymm (not_lt.1 h1) (not_lt.1 h2)

/-- A circle whose collar is cut by the profile into an inner part, where the profile is
positive, and an outer part, where it is negative, is a seam. -/
theorem isSeam_of_pos_iff_gt {c : ℂ} {r d : ℝ} (hd : 0 < d) (hdr : d ≤ r)
    (hpos : ∀ w ∈ collar c r d, (0 < prof w ↔ ‖w - c‖ < r))
    (hneg : ∀ w ∈ collar c r d, (prof w < 0 ↔ r < ‖w - c‖)) : IsSeam c r d := by
  have hn : ∀ w ∈ collar c r d, ‖radialRefl c r w - c‖ = 2 * r - ‖w - c‖ := fun w hw =>
    norm_radialRefl_sub (norm_pos_of_mem_collar hdr hw) (by
      have := hw.2
      linarith)
  refine ⟨hd, hdr, fun w hw h => ?_, fun w hw h => ?_, fun w hw h => ?_⟩
  · rw [hneg _ (radialRefl_mem_collar hdr hw), hn w hw]
    have := (hpos w hw).1 h
    linarith
  · rw [hpos _ (radialRefl_mem_collar hdr hw), hn w hw]
    have := (hneg w hw).1 h
    linarith
  · have h1 : ¬ r < ‖w - c‖ := fun h' => absurd ((hneg w hw).2 h') (by rw [h]; exact lt_irrefl _)
    have h2 : ¬ ‖w - c‖ < r := fun h' => absurd ((hpos w hw).2 h') (by rw [h]; exact lt_irrefl _)
    exact le_antisymm (not_lt.1 h1) (not_lt.1 h2)

/-- The profile, written with the centre `a = ± 1/2` of one hole first. -/
theorem prof_eq_of_sq {a : ℝ} (ha : a ^ 2 = 1 / 4) (w : ℂ) :
    prof w = (1 - w.re ^ 2 - w.im ^ 2) * ((w.re + a) ^ 2 + w.im ^ 2 - 1 / 36) *
      ((w.re - a) ^ 2 + w.im ^ 2 - 1 / 36) := by
  have h : (a - 1 / 2) * (a + 1 / 2) = 0 := by nlinarith
  rcases mul_eq_zero.1 h with h | h
  · obtain rfl : a = 1 / 2 := by linarith
    unfold prof
    ring
  · obtain rfl : a = -1 / 2 := by linarith
    unfold prof
    ring

/-- The boundary circle of a hole, of centre `a = ± 1/2` and radius `1/6`, is a seam with a
collar of width `1/6`. -/
theorem isSeam_hole {a : ℝ} (ha : a ^ 2 = 1 / 4) : IsSeam (a : ℂ) (1 / 6) (1 / 6) := by
  have key : ∀ w ∈ collar (a : ℂ) (1 / 6) (1 / 6),
      0 < (1 - w.re ^ 2 - w.im ^ 2) * ((w.re + a) ^ 2 + w.im ^ 2 - 1 / 36) ∧
        prof w = (1 - w.re ^ 2 - w.im ^ 2) * ((w.re + a) ^ 2 + w.im ^ 2 - 1 / 36) *
          (‖w - (a : ℂ)‖ ^ 2 - 1 / 36) := by
    intro w hw
    have h2 : ‖w - (a : ℂ)‖ < 1 / 6 + 1 / 6 := hw.2
    have hs := norm_sub_ofReal_sq w a
    have hs2 : ‖w - (a : ℂ)‖ ^ 2 < 1 / 9 := by nlinarith [norm_nonneg (w - (a : ℂ))]
    refine ⟨mul_pos ?_ ?_, by rw [prof_eq_of_sq ha, hs]⟩
    · nlinarith [sq_nonneg (w.re - a - a), sq_nonneg w.im]
    · nlinarith [sq_nonneg w.re, sq_nonneg w.im]
  refine isSeam_of_pos_iff_lt (by norm_num) le_rfl (fun w hw => ?_) (fun w hw => ?_)
  · obtain ⟨hp, he⟩ := key w hw
    rw [he, mul_pos_iff_of_pos_left hp]
    constructor <;> intro h <;> nlinarith [norm_nonneg (w - (a : ℂ))]
  · obtain ⟨hp, he⟩ := key w hw
    rw [he, mul_neg_iff_left hp]
    constructor <;> intro h <;> nlinarith [norm_nonneg (w - (a : ℂ))]

/-- The unit circle is a seam with a collar of width `1/6`. -/
theorem isSeam_outer : IsSeam 0 1 (1 / 6) := by
  have key : ∀ w ∈ collar (0 : ℂ) 1 (1 / 6),
      0 < ((w.re + 1 / 2) ^ 2 + w.im ^ 2 - 1 / 36) * ((w.re - 1 / 2) ^ 2 + w.im ^ 2 - 1 / 36) ∧
        prof w = (1 - ‖w - 0‖ ^ 2) * (((w.re + 1 / 2) ^ 2 + w.im ^ 2 - 1 / 36) *
          ((w.re - 1 / 2) ^ 2 + w.im ^ 2 - 1 / 36)) := by
    intro w hw
    have h1 : (1 : ℝ) - 1 / 6 < ‖w - 0‖ := hw.1
    rw [sub_zero] at h1 ⊢
    have hs := norm_sq_eq w
    have hx := abs_le.1 (Complex.abs_re_le_norm w)
    have hq : 0 < (‖w‖ - 1 / 3) * (‖w‖ - 2 / 3) := mul_pos
        (sub_pos.2 (lt_of_le_of_lt (by norm_num) h1))
        (sub_pos.2 (lt_of_le_of_lt (by norm_num) h1))
    refine ⟨mul_pos ?_ ?_, by unfold prof; rw [hs]; ring⟩
    · nlinarith [hx.1]
    · nlinarith [hx.2]
  refine isSeam_of_pos_iff_gt (by norm_num) (by norm_num) (fun w hw => ?_) (fun w hw => ?_)
  · obtain ⟨hp, he⟩ := key w hw
    rw [he, mul_pos_iff_of_pos_right hp]
    constructor <;> intro h <;> nlinarith [norm_nonneg (w - 0)]
  · obtain ⟨hp, he⟩ := key w hw
    rw [he, mul_neg_iff_right hp]
    constructor <;> intro h <;> nlinarith [norm_nonneg (w - 0)]

/-! ### The disc with two holes and the seams -/

/-- The profile is positive exactly on the open unit disc with the two closed holes removed. -/
theorem prof_pos_iff (w : ℂ) : 0 < prof w ↔ w.re ^ 2 + w.im ^ 2 < 1 ∧
    1 / 36 < (w.re + 1 / 2) ^ 2 + w.im ^ 2 ∧ 1 / 36 < (w.re - 1 / 2) ^ 2 + w.im ^ 2 := by
  constructor
  · intro h
    have hsum : 0 < ((w.re + 1 / 2) ^ 2 + w.im ^ 2 - 1 / 36) +
        ((w.re - 1 / 2) ^ 2 + w.im ^ 2 - 1 / 36) := by
      nlinarith [sq_nonneg w.re, sq_nonneg w.im]
    by_cases hA : 0 < 1 - w.re ^ 2 - w.im ^ 2
    · have hB : 0 < ((w.re + 1 / 2) ^ 2 + w.im ^ 2 - 1 / 36) *
          ((w.re - 1 / 2) ^ 2 + w.im ^ 2 - 1 / 36) := (mul_pos_iff_of_pos_left hA).1 h
      rcases mul_pos_iff.1 hB with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact ⟨lt_sub_iff_add_lt'.1 (sub_pos.1 hA), by linarith, by linarith⟩
      · linarith
    · exfalso
      have hA' : 1 - w.re ^ 2 - w.im ^ 2 ≤ 0 := not_lt.1 hA
      have h0 : 0 < (w.re + 1 / 2) ^ 2 + w.im ^ 2 - 1 / 36 := by
        by_contra hcon
        have hx : (w.re + 1 / 2) ^ 2 ≤ (1 / 6) ^ 2 := by nlinarith [sq_nonneg w.im]
        have := abs_le_of_sq_le_sq' hx (by norm_num)
        nlinarith [this.1, this.2]
      have h1 : 0 < (w.re - 1 / 2) ^ 2 + w.im ^ 2 - 1 / 36 := by
        by_contra hcon
        have hx : (w.re - 1 / 2) ^ 2 ≤ (1 / 6) ^ 2 := by nlinarith [sq_nonneg w.im]
        have := abs_le_of_sq_le_sq' hx (by norm_num)
        nlinarith [this.1, this.2]
      exact absurd (mul_nonpos_of_nonpos_of_nonneg hA' (mul_pos h0 h1).le) (not_le.2 h)
  · rintro ⟨hA, h0, h1⟩
    exact mul_pos (sub_pos.2 (lt_sub_iff_add_lt'.2 hA)) (mul_pos (sub_pos.2 h0) (sub_pos.2 h1))

/-- Membership in the closed hole of centre `a` on the real axis. -/
theorem mem_closedBall_ofReal_iff (w : ℂ) (a : ℝ) :
    w ∈ closedBall (a : ℂ) (1 / 6) ↔ (w.re - a) ^ 2 + w.im ^ 2 ≤ 1 / 36 := by
  rw [mem_closedBall_iff_norm, ← norm_sub_ofReal_sq,
    ← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 6)]
  norm_num

/-- One of two indices. -/
theorem eq_zero_or_eq_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- A point where the profile is positive lies in neither closed hole. -/
theorem notMem_closedBall_of_prof_pos {w : ℂ} (hw : 0 < prof w) (i : Fin 2) :
    w ∉ closedBall ((holeCentre 2 i : ℝ) : ℂ) (1 / 6) := by
  rw [mem_closedBall_ofReal_iff]
  obtain ⟨-, h0, h1⟩ := (prof_pos_iff w).1 hw
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [holeCentre_zero]
    have : w.re - -1 / 2 = w.re + 1 / 2 := by ring
    rw [this]
    linarith
  · rw [holeCentre_one]
    linarith

/-- A point of the open unit disc outside the two closed holes has positive profile. -/
theorem prof_pos_of_notMem {w : ℂ} (h1 : ‖w‖ < 1)
    (h : ∀ i : Fin 2, w ∉ closedBall ((holeCentre 2 i : ℝ) : ℂ) (1 / 6)) : 0 < prof w := by
  rw [prof_pos_iff]
  have ha := h 0
  have hb := h 1
  rw [mem_closedBall_ofReal_iff, holeCentre_zero] at ha
  rw [mem_closedBall_ofReal_iff, holeCentre_one] at hb
  have : w.re - -1 / 2 = w.re + 1 / 2 := by ring
  rw [this] at ha
  refine ⟨?_, not_le.1 ha, not_le.1 hb⟩
  rw [← norm_sq_eq]
  nlinarith [norm_nonneg w]

/-- The profile vanishes on the boundary circle of a hole. -/
theorem prof_eq_zero_of_mem_sphere_hole (i : Fin 2) {w : ℂ}
    (hw : w ∈ sphere ((holeCentre 2 i : ℝ) : ℂ) (1 / 6)) : prof w = 0 := by
  have h := norm_sub_ofReal_sq w (holeCentre 2 i)
  rw [mem_sphere_iff_norm.1 hw] at h
  rw [prof_eq_of_sq (holeCentre_sq i), ← h]
  norm_num

/-- The profile vanishes on the unit circle. -/
theorem prof_eq_zero_of_mem_sphere_outer {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) : prof w = 0 := by
  have h := norm_sq_eq w
  rw [mem_sphere_zero_iff_norm.1 hw] at h
  unfold prof
  have : 1 - w.re ^ 2 - w.im ^ 2 = 0 := by linarith
  rw [this, zero_mul]

/-- The image under the upper sheet of a set on which the profile is non-negative. -/
theorem upper_image {S : Set ℂ} (hS : ∀ w ∈ S, 0 ≤ prof w) :
    upper '' S = {q : standard 2 | 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 2 ∧ proj q ∈ S} := by
  ext q
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨?_, by rw [proj_upper (hS w hw)]; exact hw⟩
    rw [height_eq_of_coe (coe_upper (hS w hw)), one_mul]
    exact Real.sqrt_nonneg _
  · rintro ⟨h0, hq⟩
    exact ⟨proj q, hq, upper_proj h0⟩

/-- The boundary circle of a hole is the image under the upper sheet of the circle of radius
`1/6` about the centre of the hole. -/
theorem upper_image_sphere_hole (i : Fin 2) :
    upper '' sphere ((holeCentre 2 i : ℝ) : ℂ) (1 / 6) = range (holeLoop 2 i) := by
  rw [upper_image fun w hw => (prof_eq_zero_of_mem_sphere_hole i hw).ge]
  ext q
  constructor
  · rintro ⟨-, hq⟩
    have hn := norm_sub_ofReal_sq (proj q) (holeCentre 2 i)
    rw [mem_sphere_iff_norm.1 hq] at hn
    have hn' : ((q : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre 2 i) ^ 2 +
        (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 = 1 / 36 := by
      have h' : ((proj q).re - holeCentre 2 i) ^ 2 + (proj q).im ^ 2 = 1 / 36 := by
        rw [← hn]
        norm_num
      exact h'
    have h2 : (q : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
      have := sq_height q
      rw [prof_eq_zero_of_mem_sphere_hole i hq] at this
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    refine ⟨circleMk (6 * ((q : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre 2 i))
      (6 * (q : EuclideanSpace ℝ (Fin 3)) 1) (by nlinarith), Subtype.ext (vec3_ext ?_ ?_ ?_)⟩
    · rw [holeLoop_coord_zero]
      show holeCentre 2 i + 1 / 6 * (6 * ((q : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre 2 i)) = _
      ring
    · rw [holeLoop_coord_one]
      show 1 / 6 * (6 * (q : EuclideanSpace ℝ (Fin 3)) 1) = _
      ring
    · exact h2.symm
  · rintro ⟨z, rfl⟩
    refine ⟨le_refl (0 : ℝ), ?_⟩
    rw [mem_sphere_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_sub_ofReal_sq]
    show ((holeLoop 2 i z : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre 2 i) ^ 2 +
      (holeLoop 2 i z : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 = (1 / 6) ^ 2
    rw [holeLoop_coord_zero, holeLoop_coord_one]
    nlinarith [re_sq_add_im_sq z]

/-- The outer seam is the image under the upper sheet of the unit circle. -/
theorem upper_image_sphere_outer : upper '' sphere (0 : ℂ) 1 = range outerLoop := by
  rw [upper_image fun w hw => (prof_eq_zero_of_mem_sphere_outer hw).ge]
  ext q
  constructor
  · rintro ⟨-, hq⟩
    have hn := norm_sq_eq (proj q)
    rw [mem_sphere_zero_iff_norm.1 hq] at hn
    have hn' : (q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 = 1 := by
      have h' : (proj q).re ^ 2 + (proj q).im ^ 2 = 1 := by
        rw [← hn]
        norm_num
      exact h'
    have h2 : (q : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
      have := sq_height q
      rw [prof_eq_zero_of_mem_sphere_outer hq] at this
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    exact ⟨circleMk _ _ hn', Subtype.ext (vec3_ext rfl rfl h2.symm)⟩
  · rintro ⟨z, rfl⟩
    refine ⟨le_refl (0 : ℝ), ?_⟩
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq, one_pow]
    exact re_sq_add_im_sq z

/-- A point of the surface at height zero lies on a seam. -/
theorem mem_seam_of_height_eq_zero {q : standard 2}
    (h : (q : EuclideanSpace ℝ (Fin 3)) 2 = 0) :
    q ∈ range outerLoop ∨ ∃ i : Fin 2, q ∈ range (holeLoop 2 i) := by
  have hp : prof (proj q) = 0 := by
    rw [← sq_height, h]
    norm_num
  have hq : q = upper (proj q) := (upper_proj h.ge).symm
  unfold prof at hp
  rcases mul_eq_zero.1 hp with hA | hB
  · left
    rw [← upper_image_sphere_outer, hq]
    refine mem_image_of_mem _ ?_
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq]
    linarith
  · right
    rcases mul_eq_zero.1 hB with hB | hB
    · refine ⟨0, ?_⟩
      rw [← upper_image_sphere_hole, hq]
      refine mem_image_of_mem _ ?_
      rw [mem_sphere_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_sub_ofReal_sq,
        holeCentre_zero]
      have : (proj q).re - -1 / 2 = (proj q).re + 1 / 2 := by ring
      rw [this]
      linarith
    · refine ⟨1, ?_⟩
      rw [← upper_image_sphere_hole, hq]
      refine mem_image_of_mem _ ?_
      rw [mem_sphere_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_sub_ofReal_sq,
        holeCentre_one]
      linarith

/-! ### Curves in the upper sheet -/

/-- The circle of centre `c` is the translate of the circle about the origin. -/
theorem image_addRight_sphere (c : ℂ) (r : ℝ) :
    Homeomorph.addRight c '' sphere (0 : ℂ) r = sphere c r := by
  ext w
  simp only [mem_image, mem_sphere_iff_norm, sub_zero, Homeomorph.coe_addRight]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa using hz
  · intro hw
    exact ⟨w - c, hw, by simp⟩

/-- A round circle of the plane is a Jordan curve. -/
theorem isJordanCurve_sphere_center (c : ℂ) {r : ℝ} (hr : 0 < r) :
    Jordan.IsJordanCurve (sphere c r) := by
  rw [← image_addRight_sphere]
  exact (Jordan.isJordanCurve_sphere hr).image _

/-- The inside of a round circle is the open disc. -/
theorem inside_sphere_center (c : ℂ) {r : ℝ} (hr : 0 < r) :
    Jordan.inside (sphere c r) = ball c r := by
  rw [← image_addRight_sphere, Jordan.inside_image, Jordan.inside_sphere hr]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff] at hz
    rw [mem_ball_iff_norm]
    simpa using hz
  · intro hw
    rw [mem_ball_iff_norm] at hw
    exact ⟨w - c, mem_ball_zero_iff.2 hw, by simp⟩

/-- The closed domain of a Jordan curve in the open unit disc lies in the open unit disc. -/
theorem norm_lt_one_of_mem_cell {J : Set ℂ} (hJ : Jordan.IsJordanCurve J)
    (h : ∀ w ∈ J, ‖w‖ < 1) {w : ℂ} (hw : w ∈ Jordan.cell J) : ‖w‖ < 1 := by
  obtain ⟨z₀, hz₀, hmax⟩ := hJ.isCompact.exists_isMaxOn hJ.nonempty continuous_norm.continuousOn
  rcases hw with hw | hw
  · exact (Surface.norm_lt_of_mem_inside hJ (fun u hu => hmax hu) hw).trans (h z₀ hz₀)
  · exact h w hw

/-- **Curves in the upper sheet.** A simple closed curve in the upper sheet of the standard
surface of genus two that is not contractible in the surface is ambient isotopic to the outer
seam or to the boundary circle of a hole. -/
theorem ambientIsotopic_seam_of_height_pos {γ : Circle → standard 2} (hγ : IsEmbedding γ)
    (hpos : ∀ ζ, 0 < (γ ζ : EuclideanSpace ℝ (Fin 3)) 2)
    (hess : ¬ IsContractibleCurve (range γ)) :
    Knot.AmbientIsotopic (range γ) (range outerLoop) ∨
      ∃ i : Fin 2, Knot.AmbientIsotopic (range γ) (range (holeLoop 2 i)) := by
  -- the projection of the curve is a Jordan curve in the disc with two holes
  have hδc : Continuous fun ζ => proj (γ ζ) := continuous_proj.comp hγ.continuous
  have hup : ∀ ζ, upper (proj (γ ζ)) = γ ζ := fun ζ => upper_proj (hpos ζ).le
  have hδi : Function.Injective fun ζ => proj (γ ζ) := by
    intro ζ ζ' h
    apply hγ.injective
    rw [← hup ζ, ← hup ζ']
    exact congrArg upper h
  set J : Set ℂ := range fun ζ => proj (γ ζ) with hJdef
  have hJ : Jordan.IsJordanCurve J := ⟨_, hδc, hδi, rfl⟩
  have hJP : ∀ w ∈ J, 0 < prof w := by
    rintro _ ⟨ζ, rfl⟩
    rw [← sq_height]
    exact pow_pos (hpos ζ) 2
  have hrange : upper '' J = range γ := by
    rw [hJdef, ← range_comp]
    exact congrArg range (funext hup)
  have hJ1 : ∀ w ∈ J, ‖w‖ < 1 := by
    intro w hw
    have := (prof_pos_iff w).1 (hJP w hw)
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [one_pow, norm_sq_eq]; exact this.1)
  have hcell1 : ∀ w ∈ Jordan.cell J, ‖w‖ < 1 := fun w hw => norm_lt_one_of_mem_cell hJ hJ1 hw
  have hE : ∀ (c : ℂ) (r d : ℝ), IsOpen ({w | 0 < prof w} ∪ collar c r d) := fun c r d =>
    (isOpen_lt continuous_const continuous_prof).union (isOpen_collar c r d)
  have hconn : ∀ i : Fin 2, IsPreconnected (closedBall ((holeCentre 2 i : ℝ) : ℂ) (1 / 6)) :=
    fun i => (convex_closedBall _ _).isPreconnected
  have hdisj : ∀ i : Fin 2, Disjoint (closedBall ((holeCentre 2 i : ℝ) : ℂ) (1 / 6)) J :=
    fun i => Set.disjoint_left.2 fun w hw hwJ => notMem_closedBall_of_prof_pos (hJP w hwJ) i hw
  -- one hole inside the curve: the curve is isotopic to its boundary circle
  have key : ∀ i j : Fin 2, i ≠ j →
      closedBall ((holeCentre 2 i : ℝ) : ℂ) (1 / 6) ⊆ Jordan.inside J →
      closedBall ((holeCentre 2 j : ℝ) : ℂ) (1 / 6) ⊆ Jordan.outside J →
      Knot.AmbientIsotopic (range γ) (range (holeLoop 2 i)) := by
    intro i j hij hi hj
    have hthird : ∀ a b c : Fin 2, a ≠ b → b ≠ c → a = c := by decide
    have hsub : Jordan.cell J \ Jordan.inside (sphere ((holeCentre 2 i : ℝ) : ℂ) (1 / 6)) ⊆
        {w | 0 < prof w} ∪ collar ((holeCentre 2 i : ℝ) : ℂ) (1 / 6) (1 / 6) := by
      rw [inside_sphere_center _ (by norm_num)]
      rintro w ⟨hwc, hwb⟩
      by_cases hwi : w ∈ closedBall ((holeCentre 2 i : ℝ) : ℂ) (1 / 6)
      · right
        have h1 : ‖w - ((holeCentre 2 i : ℝ) : ℂ)‖ ≤ 1 / 6 := mem_closedBall_iff_norm.1 hwi
        have h2 : 1 / 6 ≤ ‖w - ((holeCentre 2 i : ℝ) : ℂ)‖ := by
          rw [mem_ball_iff_norm, not_lt] at hwb
          exact hwb
        show (1 : ℝ) / 6 - 1 / 6 < ‖w - ((holeCentre 2 i : ℝ) : ℂ)‖ ∧
          ‖w - ((holeCentre 2 i : ℝ) : ℂ)‖ < 1 / 6 + 1 / 6
        constructor <;> linarith
      · left
        refine prof_pos_of_notMem (hcell1 w hwc) fun k => ?_
        rcases eq_or_ne k i with rfl | hki
        · exact hwi
        · obtain rfl : k = j := hthird k i j hki hij
          exact fun hwk => (Jordan.disjoint_cell_outside J).le_bot ⟨hwc, hj hwk⟩
    have hiso := Jordan.isotopicIn_of_subset_inside
      (isJordanCurve_sphere_center ((holeCentre 2 i : ℝ) : ℂ) (by norm_num : (0 : ℝ) < 1 / 6)) hJ
      (sphere_subset_closedBall.trans hi) (hE _ _ _) hsub
    have h := (isSeam_hole (holeCentre_sq i)).ambientIsotopic_chartInv_image
      (fun w hw => Or.inl (hJP w hw)) hiso
    have e1 : chartInv ((holeCentre 2 i : ℝ) : ℂ) (1 / 6) '' J = range γ := by
      rw [← hrange]
      exact image_congr fun w hw => chartInv_of_nonneg _ _ (hJP w hw).le
    have e2 : chartInv ((holeCentre 2 i : ℝ) : ℂ) (1 / 6) ''
        sphere ((holeCentre 2 i : ℝ) : ℂ) (1 / 6) = range (holeLoop 2 i) := by
      rw [← upper_image_sphere_hole]
      exact image_congr fun w hw =>
        chartInv_of_nonneg _ _ (prof_eq_zero_of_mem_sphere_hole i hw).ge
    rwa [e1, e2] at h
  -- both holes inside the curve: the curve is isotopic to the outer seam
  have outer : (∀ i : Fin 2, closedBall ((holeCentre 2 i : ℝ) : ℂ) (1 / 6) ⊆ Jordan.inside J) →
      Knot.AmbientIsotopic (range γ) (range outerLoop) := by
    intro hin
    have hsub : Jordan.cell (sphere (0 : ℂ) 1) \ Jordan.inside J ⊆
        {w | 0 < prof w} ∪ collar 0 1 (1 / 6) := by
      rw [Jordan.cell, Jordan.inside_sphere one_pos, ball_union_sphere]
      rintro w ⟨hwc, hwJ⟩
      rcases (mem_closedBall_zero_iff.1 hwc).lt_or_eq with h | h
      · exact Or.inl (prof_pos_of_notMem h fun k hwk => hwJ (hin k hwk))
      · right
        show (1 : ℝ) - 1 / 6 < ‖w - 0‖ ∧ ‖w - 0‖ < 1 + 1 / 6
        rw [sub_zero, h]
        constructor <;> norm_num
    have hiso := Jordan.isotopicIn_of_subset_inside hJ (Jordan.isJordanCurve_sphere one_pos)
      (by
        rw [Jordan.inside_sphere one_pos]
        exact fun w hw => mem_ball_zero_iff.2 (hJ1 w hw)) (hE _ _ _) hsub
    have h := isSeam_outer.ambientIsotopic_chartInv_image (fun w hw => Or.inr (by
      show (1 : ℝ) - 1 / 6 < ‖w - 0‖ ∧ ‖w - 0‖ < 1 + 1 / 6
      rw [sub_zero, mem_sphere_zero_iff_norm.1 hw]
      constructor <;> norm_num)) hiso
    have e1 : chartInv 0 1 '' J = range γ := by
      rw [← hrange]
      exact image_congr fun w hw => chartInv_of_nonneg _ _ (hJP w hw).le
    have e2 : chartInv 0 1 '' sphere (0 : ℂ) 1 = range outerLoop := by
      rw [← upper_image_sphere_outer]
      exact image_congr fun w hw => chartInv_of_nonneg _ _ (prof_eq_zero_of_mem_sphere_outer hw).ge
    rw [e1, e2] at h
    exact h.symm
  -- no hole inside the curve: the curve bounds a disc
  have none : (∀ i : Fin 2, closedBall ((holeCentre 2 i : ℝ) : ℂ) (1 / 6) ⊆ Jordan.outside J) →
      False := by
    intro hout
    have hcellP : ∀ w ∈ Jordan.cell J, 0 < prof w := fun w hw =>
      prof_pos_of_notMem (hcell1 w hw) fun k hwk =>
        (Jordan.disjoint_cell_outside J).le_bot ⟨hw, hout k hwk⟩
    obtain ⟨f, hf, himg, hrng⟩ := Jordan.exists_isEmbedding_closedBall hδc hδi
    have hfP : ∀ z, 0 < prof (f z) := fun z => hcellP _ (hrng ▸ mem_range_self z)
    have hgc : Continuous fun z => upper (f z) :=
      continuousOn_upper.comp_continuous hf.continuous fun z => (hfP z).le
    have hgi : Function.Injective fun z => upper (f z) := by
      intro z z' h
      apply hf.injective
      rw [← proj_upper (hfP z).le, ← proj_upper (hfP z').le]
      exact congrArg proj h
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    refine hess (BoundsDisk.isContractibleCurve
      ⟨fun z => upper (f z), (hgc.isClosedEmbedding hgi).isEmbedding, ?_⟩)
    rw [← hrange, hJdef, ← himg, image_image]
  rcases Jordan.subset_inside_or_subset_outside (hconn 0) (hdisj 0) with h0 | h0 <;>
    rcases Jordan.subset_inside_or_subset_outside (hconn 1) (hdisj 1) with h1 | h1
  · exact Or.inl (outer fun i => by rcases eq_zero_or_eq_one i with rfl | rfl <;> assumption)
  · exact Or.inr ⟨0, key 0 1 (by decide) h0 h1⟩
  · exact Or.inr ⟨1, key 1 0 (by decide) h1 h0⟩
  · exact (none fun i => by rcases eq_zero_or_eq_one i with rfl | rfl <;> assumption).elim

/-! ### The mirror symmetry and curves in the lower sheet -/

/-- The mirror image of a point of the surface in the plane `z = 0` lies on the surface. -/
theorem flip_mem (q : standard 2) :
    (!₂[(q : EuclideanSpace ℝ (Fin 3)) 0, (q : EuclideanSpace ℝ (Fin 3)) 1,
      -(q : EuclideanSpace ℝ (Fin 3)) 2] : EuclideanSpace ℝ (Fin 3)) ∈ standard 2 := by
  have hm := (mem_iff _).1 q.2
  rw [mem_iff]
  show (-(q : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 = (1 - (q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 -
    (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) * ((((q : EuclideanSpace ℝ (Fin 3)) 0 + 1 / 2) ^ 2 +
      (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 - 1 / 36) *
      (((q : EuclideanSpace ℝ (Fin 3)) 0 - 1 / 2) ^ 2 + (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 -
        1 / 36))
  rw [neg_sq]
  exact hm

/-- The reflection `(x, y, z) ↦ (x, y, -z)` of the standard surface of genus two, which
exchanges its two sheets. -/
def flip : standard 2 ≃ₜ standard 2 where
  toFun q := ⟨_, flip_mem q⟩
  invFun q := ⟨_, flip_mem q⟩
  left_inv q := Subtype.ext (vec3_ext rfl rfl (neg_neg _))
  right_inv q := Subtype.ext (vec3_ext rfl rfl (neg_neg _))
  continuous_toFun := (continuous_vec3 (by fun_prop) (by fun_prop) (by fun_prop)).subtype_mk _
  continuous_invFun := (continuous_vec3 (by fun_prop) (by fun_prop) (by fun_prop)).subtype_mk _

/-- The reflection in the plane `z = 0` is an involution. -/
theorem flip_flip (q : standard 2) : flip (flip q) = q :=
  Subtype.ext (vec3_ext rfl rfl (neg_neg _))

/-- The reflection in the plane `z = 0` fixes every subset of that plane. -/
theorem flip_image_of_height_eq_zero {S : Set (standard 2)}
    (h : ∀ q ∈ S, (q : EuclideanSpace ℝ (Fin 3)) 2 = 0) : flip '' S = S := by
  refine (image_congr fun q hq => ?_).trans (image_id _)
  refine Subtype.ext (vec3_ext rfl rfl ?_)
  show -(q : EuclideanSpace ℝ (Fin 3)) 2 = (q : EuclideanSpace ℝ (Fin 3)) 2
  rw [h q hq, neg_zero]

/-- The reflection in the plane `z = 0` maps the outer seam onto itself. -/
theorem flip_image_range_outerLoop : flip '' range outerLoop = range outerLoop :=
  flip_image_of_height_eq_zero (by rintro _ ⟨z, rfl⟩; rfl)

/-- The reflection in the plane `z = 0` maps the boundary circle of each hole onto itself. -/
theorem flip_image_range_holeLoop (i : Fin 2) :
    flip '' range (holeLoop 2 i) = range (holeLoop 2 i) :=
  flip_image_of_height_eq_zero (by rintro _ ⟨z, rfl⟩; rfl)

/-- **The three seams of the surface of genus two.** A simple closed curve on the standard
surface of genus two that is not contractible and meets neither the outer seam nor the boundary
circles of the holes is ambient isotopic to one of these three curves. -/
theorem ambientIsotopic_seam_of_disjoint {c : Set (standard 2)} (hc : IsSimpleClosedCurve c)
    (hess : ¬ IsContractibleCurve c) (hout : Disjoint c (range outerLoop))
    (hhole : ∀ i : Fin 2, Disjoint c (range (holeLoop 2 i))) :
    Knot.AmbientIsotopic c (range outerLoop) ∨
      ∃ i : Fin 2, Knot.AmbientIsotopic c (range (holeLoop 2 i)) := by
  obtain ⟨γ, hγ, rfl⟩ := hc
  -- the curve does not meet the plane `z = 0`, so it lies in one sheet
  have hne : ∀ ζ, (γ ζ : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0 := by
    intro ζ h
    rcases mem_seam_of_height_eq_zero h with h' | ⟨i, h'⟩
    · exact hout.le_bot ⟨mem_range_self ζ, h'⟩
    · exact (hhole i).le_bot ⟨mem_range_self ζ, h'⟩
  have hcont : Continuous fun ζ => (γ ζ : EuclideanSpace ℝ (Fin 3)) 2 :=
    continuous_height.comp hγ.continuous
  by_cases h1 : 0 < (γ 1 : EuclideanSpace ℝ (Fin 3)) 2
  · have hpos : ∀ ζ, 0 < (γ ζ : EuclideanSpace ℝ (Fin 3)) 2 := by
      intro ζ
      by_contra hcon
      obtain ⟨ξ, hξ⟩ := intermediate_value_univ ζ 1 hcont ⟨not_lt.1 hcon, h1.le⟩
      exact hne ξ hξ
    exact ambientIsotopic_seam_of_height_pos hγ hpos hess
  · -- the curve lies in the lower sheet: reflect it
    have hneg : ∀ ζ, (γ ζ : EuclideanSpace ℝ (Fin 3)) 2 < 0 := by
      intro ζ
      by_contra hcon
      obtain ⟨ξ, hξ⟩ := intermediate_value_univ 1 ζ hcont ⟨not_lt.1 h1, not_lt.1 hcon⟩
      exact hne ξ hξ
    have hγ' : IsEmbedding fun ζ => flip (γ ζ) := flip.isEmbedding.comp hγ
    have hpos' : ∀ ζ, 0 < (flip (γ ζ) : EuclideanSpace ℝ (Fin 3)) 2 := fun ζ => by
      show 0 < -(γ ζ : EuclideanSpace ℝ (Fin 3)) 2
      exact neg_pos.2 (hneg ζ)
    have hrange : (range fun ζ => flip (γ ζ)) = flip '' range γ := range_comp flip γ
    have hess' : ¬ IsContractibleCurve (range fun ζ => flip (γ ζ)) := by
      rw [hrange, CurveSystem.isContractibleCurve_image_homeomorph_iff]
      exact hess
    have hback : flip '' (flip '' range γ) = range γ := by
      rw [image_image]
      exact (image_congr fun q _ => flip_flip q).trans (image_id _)
    rcases ambientIsotopic_seam_of_height_pos hγ' hpos' hess' with h | ⟨i, h⟩
    · left
      have h' := h.image flip
      rwa [hrange, hback, flip_image_range_outerLoop] at h'
    · right
      have h' := h.image flip
      rw [hrange, hback, flip_image_range_holeLoop] at h'
      exact ⟨i, h'⟩

end FurtherProofs.DInvariant.Surface.GenusTwo
