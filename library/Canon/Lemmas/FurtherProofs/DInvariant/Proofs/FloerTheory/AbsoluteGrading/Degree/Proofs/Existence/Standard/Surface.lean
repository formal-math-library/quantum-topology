import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Existence.Standard.Discs
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Tactic.Replace

/-!
# The surface of the standard layout

The sphere less the open discs of the standard layout, with the rims glued in pairs, is a compact
connected Riemann surface.  A point is a plane point or the point at infinity.  The charts are the
coordinate of the open plane, its inverse about infinity and, across each glued rim, the coordinate
of an annulus round the left rim.

## Main definitions

* `FloerTheory.AbsoluteGrading.LineModel.Point n`: the surface, with `infinity`, `point n w` and the
  coordinate `coord`.
* `FloerTheory.AbsoluteGrading.LineModel.chart k`: the charts.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel.continuous_iff`,
  `contMDiffAt_of_param`: how to recognise maps out of the surface. -/

noncomputable section

open Set Metric Filter

open scoped Topology Manifold ContDiff

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel

open FurtherProofs.DInvariant

/-- The points: plane points and infinity. -/
@[ext]
structure Point (n : ℕ) where
  /-- The coordinate, none at infinity. -/
  val : Option ℂ
  /-- It is that of a plane point. -/
  isPlanePoint : ∀ w ∈ val, IsPlanePoint n w

variable {n : ℕ} {i j : Fin n} {v w : ℂ}

/-- The point at infinity. -/
def infinity : Point n := ⟨none, by simp⟩

open Classical in
/-- The point with the coordinate `w`, infinity if it is not that of a plane point. -/
def point (n : ℕ) (w : ℂ) : Point n :=
  if h : IsPlanePoint n w then ⟨some w, by simpa using h⟩ else infinity

/-- The coordinate, zero at infinity. -/
def coord (p : Point n) : ℂ := p.val.getD 0

/-- The coordinate of a point. -/
theorem coord_point (h : IsPlanePoint n w) : coord (point n w) = w := by
  simp [point, coord, h]

/-- Plane points are not at infinity. -/
theorem point_ne_infinity (h : IsPlanePoint n w) : point n w ≠ infinity := by
  simp [point, infinity, h, Point.ext_iff]

/-- Every point is at infinity or a plane point. -/
theorem exists_eq (p : Point n) : p = infinity ∨ ∃ w, IsPlanePoint n w ∧ p = point n w := by
  rcases p with ⟨_ | w, hw⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨w, hw w rfl, by simp [point, hw w rfl]⟩

/-- Plane points are determined by their coordinates. -/
theorem point_injective (hv : IsPlanePoint n v) (hw : IsPlanePoint n w)
    (h : point n v = point n w) : v = w := by
  rw [← coord_point hv, h, coord_point hw]

/-- The annulus round a left rim, read across the rim. -/
def rimPoint (i : Fin n) (v : ℂ) : Point n :=
  if 1 ≤ ‖v + mid n i‖ then point n v else point n (glue n i v)

/-- A neighbourhood of infinity in the inverse coordinate. -/
def infPoint (u : ℂ) : Point n := if u = 0 then infinity else point n u⁻¹

/-- The centre of the inverse coordinate is infinity. -/
theorem infPoint_zero : infPoint (n := n) 0 = infinity := if_pos rfl

/-- The inverse coordinate. -/
theorem infPoint_of_ne {u : ℂ} (h : u ≠ 0) : infPoint (n := n) u = point n u⁻¹ := if_neg h

/-- Outside the disc an annulus is read as it is. -/
theorem rimPoint_of_le (h : 1 ≤ ‖v + mid n i‖) : rimPoint i v = point n v := if_pos h

/-- Inside it is glued. -/
theorem rimPoint_of_lt (h : ‖v + mid n i‖ < 1) : rimPoint i v = point n (glue n i v) :=
  if_neg h.not_ge

/-- The coordinate of a point of an annulus is near one of the two centres. -/
theorem coord_rimPoint (hv : v ∈ collar n i) :
    IsPlanePoint n (coord (rimPoint i v)) ∧ rimPoint i v = point n (coord (rimPoint i v)) ∧
      (‖coord (rimPoint i v) + mid n i‖ < 2 ∧ coord (rimPoint i v) = v ∧ 1 ≤ ‖v + mid n i‖ ∨
        ‖coord (rimPoint i v) - mid n i‖ < 2 ∧ coord (rimPoint i v) = glue n i v ∧
          ‖v + mid n i‖ < 1) := by
  by_cases h : 1 ≤ ‖v + mid n i‖
  · rw [rimPoint_of_le h, coord_point (isPlanePoint_of_collar hv h)]
    exact ⟨isPlanePoint_of_collar hv h, rfl, Or.inl ⟨hv.2, rfl, h⟩⟩
  · rw [rimPoint_of_lt (not_le.1 h),
      coord_point (isPlanePoint_of_mem_openPlane (glue_mem_openPlane hv (not_le.1 h)))]
    exact ⟨isPlanePoint_of_mem_openPlane (glue_mem_openPlane hv (not_le.1 h)), rfl,
      Or.inr ⟨(glue_mem hv).2, rfl, not_le.1 h⟩⟩

/-- The domain of the inverse coordinate. -/
def infDom (n : ℕ) : Set ℂ := ball 0 (4 * (n : ℝ) + 3)⁻¹

/-- Far points are in the open plane. -/
theorem mem_openPlane_of_far (h : 4 * (n : ℝ) + 2 ≤ ‖w‖) : w ∈ openPlane n := fun i => by
  have hm := mid_le i
  have h4 := four_le_mid i
  have hc : ‖(mid n i : ℂ)‖ = mid n i := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_trans (by norm_num) h4)]
  have h1 := norm_sub_le (w + mid n i) (mid n i : ℂ)
  have h2 := norm_add_le (w - mid n i) (mid n i : ℂ)
  rw [add_sub_cancel_right, hc] at h1
  rw [sub_add_cancel, hc] at h2
  constructor <;> linarith

/-- Near zero the inverse is far. -/
theorem lt_norm_inv {u : ℂ} (h : u ∈ infDom n) (h0 : u ≠ 0) : 4 * (n : ℝ) + 3 < ‖u⁻¹‖ := by
  rw [infDom, mem_ball_zero_iff] at h
  rw [norm_inv, lt_inv_comm₀ (by positivity) (norm_pos_iff.2 h0)]
  exact h

/-- Near zero the inverse is in the open plane. -/
theorem inv_mem_openPlane {u : ℂ} (h : u ∈ infDom n) (h0 : u ≠ 0) : u⁻¹ ∈ openPlane n :=
  mem_openPlane_of_far (by linarith [lt_norm_inv h h0])

/-- The annuli are not far. -/
theorem norm_coord_rimPoint_le (hv : v ∈ collar n i) :
    ‖coord (rimPoint i v)‖ ≤ 4 * (n : ℝ) + 2 := by
  have hm := mid_le i
  have hc : ‖(mid n i : ℂ)‖ = mid n i := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_trans (by norm_num) (four_le_mid i))]
  obtain ⟨-, -, ⟨h, -⟩ | ⟨h, -⟩⟩ := coord_rimPoint hv
  · have := norm_sub_le (coord (rimPoint i v) + mid n i) (mid n i : ℂ)
    rw [add_sub_cancel_right, hc] at this
    linarith
  · have := norm_add_le (coord (rimPoint i v) - mid n i) (mid n i : ℂ)
    rw [sub_add_cancel, hc] at this
    linarith

/-- The names of the charts. -/
inductive Patch (n : ℕ) : Type
  /-- About infinity. -/
  | puncture : Patch n
  /-- The open plane. -/
  | plane : Patch n
  /-- Across a glued rim. -/
  | rim (i : Fin n) : Patch n

/-- The parametrisations. -/
def param : Patch n → ℂ → Point n
  | .puncture => infPoint
  | .plane => point n
  | .rim i => rimPoint i

/-- Their domains. -/
def dom : Patch n → Set ℂ
  | .puncture => infDom n
  | .plane => openPlane n
  | .rim i => collar n i

/-- The domains are open. -/
theorem isOpen_dom : ∀ k : Patch n, IsOpen (dom k)
  | .puncture => isOpen_ball
  | .plane => isOpen_openPlane
  | .rim i => isOpen_collar i

/-- The parametrisations are injective. -/
theorem injOn_param : ∀ k : Patch n, InjOn (param k) (dom k)
  | .puncture => fun u hu u' hu' (e : infPoint u = infPoint u') => by
    rcases eq_or_ne u 0 with rfl | h <;> rcases eq_or_ne u' 0 with rfl | h'
    · rfl
    · rw [infPoint_zero, infPoint_of_ne h'] at e
      exact absurd e.symm (point_ne_infinity (isPlanePoint_of_mem_openPlane
        (inv_mem_openPlane hu' h')))
    · rw [infPoint_zero, infPoint_of_ne h] at e
      exact absurd e (point_ne_infinity (isPlanePoint_of_mem_openPlane (inv_mem_openPlane hu h)))
    · rw [infPoint_of_ne h, infPoint_of_ne h'] at e
      exact inv_injective (point_injective (isPlanePoint_of_mem_openPlane (inv_mem_openPlane hu h))
        (isPlanePoint_of_mem_openPlane (inv_mem_openPlane hu' h')) e)
  | .plane => fun _ hv _ hw e =>
    point_injective (isPlanePoint_of_mem_openPlane hv) (isPlanePoint_of_mem_openPlane hw) e
  | .rim i => fun v hv v' hv' (e : rimPoint i v = rimPoint i v') => by
    replace e := congrArg coord e
    obtain ⟨-, -, h⟩ := coord_rimPoint hv
    obtain ⟨-, -, h'⟩ := coord_rimPoint hv'
    rcases h with ⟨hd, hc, -⟩ | ⟨hd, hc, -⟩ <;> rcases h' with ⟨hd', hc', -⟩ | ⟨hd', hc', -⟩
    · rw [← hc, e, hc']
    · rw [e] at hd
      linarith [(two_lt_of_add hd).2 i]
    · rw [e] at hd
      linarith [(two_lt_of_sub hd).2 i]
    · rw [← unglue_glue i v, ← hc, e, hc', unglue_glue]

/-- The annuli of different rims are apart. -/
theorem rim_eq_of_coord (hv : v ∈ collar n i) (hw : w ∈ collar n j)
    (h : rimPoint i v = rimPoint j w) : i = j := by
  by_contra hij
  replace h := congrArg coord h
  obtain ⟨-, -, h1⟩ := coord_rimPoint hv
  obtain ⟨-, -, h2⟩ := coord_rimPoint hw
  rcases h1 with ⟨hd, -⟩ | ⟨hd, -⟩ <;> rcases h2 with ⟨hd', -⟩ | ⟨hd', -⟩ <;> rw [← h] at hd'
  · exact ((two_lt_of_add hd).1 j (Ne.symm hij)).not_ge hd'.le
  · linarith [(two_lt_of_add hd).2 j]
  · exact ((two_lt_of_sub hd).2 j).not_ge hd'.le
  · exact ((two_lt_of_sub hd).1 j (Ne.symm hij)).not_ge hd'.le

/-- The annuli are apart from the neighbourhood of infinity. -/
theorem infPoint_ne_rimPoint {u : ℂ} (hu : u ∈ infDom n) (hv : v ∈ collar n i) :
    infPoint u ≠ rimPoint i v := fun e => by
  obtain ⟨hp, he, -⟩ := coord_rimPoint hv
  rcases eq_or_ne u 0 with rfl | h
  · rw [infPoint_zero, he] at e
    exact point_ne_infinity hp e.symm
  · have h' := congrArg coord e
    rw [infPoint_of_ne h, coord_point (isPlanePoint_of_mem_openPlane (inv_mem_openPlane hu h))]
      at h'
    linarith [norm_coord_rimPoint_le hv, lt_norm_inv hu h, congrArg norm h']

/-- Two parametrisations of one point differ near it by an analytic map. -/
theorem exists_transition {k l : Patch n} {z w : ℂ} (hz : z ∈ dom k) (hw : w ∈ dom l)
    (h : param k z = param l w) :
    ∃ A : ℂ → ℂ, ContDiffAt ℂ ω A z ∧ ∀ᶠ u in 𝓝 z, A u ∈ dom l ∧ param l (A u) = param k u := by
  have self : k = l → ∃ A : ℂ → ℂ, ContDiffAt ℂ ω A z ∧
      ∀ᶠ u in 𝓝 z, A u ∈ dom l ∧ param l (A u) = param k u := fun e => by
    subst e
    exact ⟨id, contDiffAt_id,
      eventually_of_mem ((isOpen_dom k).mem_nhds hz) fun u hu => ⟨hu, rfl⟩⟩
  match k, l, hz, hw, h with
  | .puncture, .puncture, _, _, _ => exact self rfl
  | .plane, .plane, _, _, _ => exact self rfl
  | .rim i, .rim j, hz, hw, h => exact self (congrArg _ (rim_eq_of_coord hz hw h))
  | .puncture, .rim j, hz, hw, h => exact absurd h (infPoint_ne_rimPoint hz hw)
  | .rim i, .puncture, hz, hw, h => exact absurd h.symm (infPoint_ne_rimPoint hw hz)
  | .puncture, .plane, hz, hw, h =>
    have h0 : z ≠ 0 := fun e => by
      rw [show param .puncture z = infPoint z from rfl, e, infPoint_zero] at h
      exact point_ne_infinity (isPlanePoint_of_mem_openPlane hw) h.symm
    refine ⟨fun u => u⁻¹, contDiffAt_id.inv h0, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hz, isOpen_ne.mem_nhds h0] with u hu hu0
    exact ⟨inv_mem_openPlane hu hu0, (infPoint_of_ne hu0).symm⟩
  | .plane, .puncture, hz, hw, h =>
    have hw0 : w ≠ 0 := fun e => by
      rw [show param .puncture w = infPoint w from rfl, e, infPoint_zero] at h
      exact point_ne_infinity (isPlanePoint_of_mem_openPlane hz) h
    have hzw : z = w⁻¹ := point_injective (isPlanePoint_of_mem_openPlane hz)
      (isPlanePoint_of_mem_openPlane (inv_mem_openPlane hw hw0)) (h.trans (infPoint_of_ne hw0))
    have h0 : z ≠ 0 := hzw ▸ inv_ne_zero hw0
    have hc : ContDiffAt ℂ ω (fun u => u⁻¹) z := contDiffAt_id.inv h0
    refine ⟨fun u => u⁻¹, hc, ?_⟩
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds (show (fun u => u⁻¹) z ∈ infDom n by simpa [hzw, dom] using hw)),
      isOpen_ne.mem_nhds h0] with u hu hu0
    exact ⟨hu, by rw [param, infPoint_of_ne (inv_ne_zero hu0), inv_inv]; rfl⟩
  | .rim i, .plane, hz, hw, h =>
    obtain ⟨-, -, hcase⟩ := coord_rimPoint hz
    rw [show param (.rim i) z = rimPoint i z from rfl] at h
    rw [h, show param .plane w = point n w from rfl,
      coord_point (isPlanePoint_of_mem_openPlane hw)] at hcase
    rcases hcase with ⟨-, rfl, -⟩ | ⟨-, rfl, h1⟩
    · have h1 := (hw i).1
      refine ⟨id, contDiffAt_id, ?_⟩
      filter_upwards [(isOpen_collar i).mem_nhds hz,
        isOpen_openPlane.mem_nhds hw] with u hu hu'
      exact ⟨hu', (rimPoint_of_le (hu' i).1.le).symm⟩
    · refine ⟨glue n i, contDiffAt_glue (add_mid_ne_zero hz), ?_⟩
      filter_upwards [(isOpen_collar i).mem_nhds hz,
        (isOpen_lt (f := fun u : ℂ => ‖u + mid n i‖) (g := fun _ => (1 : ℝ)) (by fun_prop)
          (by fun_prop)).mem_nhds h1] with u hu hu1
      exact ⟨glue_mem_openPlane hu hu1, (rimPoint_of_lt hu1).symm⟩
  | .plane, .rim i, hz, hw, h =>
    obtain ⟨-, -, hcase⟩ := coord_rimPoint hw
    rw [show param (.rim i) w = rimPoint i w from rfl] at h
    rw [← h, show param .plane z = point n z from rfl,
      coord_point (isPlanePoint_of_mem_openPlane hz)] at hcase
    rcases hcase with ⟨-, rfl, -⟩ | ⟨-, rfl, h1⟩
    · refine ⟨id, contDiffAt_id, ?_⟩
      filter_upwards [(isOpen_collar i).mem_nhds hw,
        isOpen_openPlane.mem_nhds hz] with u hu hu'
      exact ⟨hu, rimPoint_of_le (hu' i).1.le⟩
    · have hne : glue n i w - mid n i ≠ 0 := fun e => by
        have := (glue_mem hw).1
        rw [e, norm_zero] at this
        exact this.not_ge (by norm_num)
      have hc : ContDiffAt ℂ ω (unglue n i) (glue n i w) := contDiffAt_unglue hne
      refine ⟨unglue n i, hc, ?_⟩
      have hin : unglue n i (glue n i w) ∈
          collar n i ∩ {v : ℂ | ‖v + mid n i‖ < 1} := by
        rw [unglue_glue]
        exact ⟨hw, h1⟩
      filter_upwards [hc.continuousAt.preimage_mem_nhds (((isOpen_collar i).inter
        (isOpen_lt (f := fun u : ℂ => ‖u + mid n i‖) (g := fun _ => (1 : ℝ)) (by fun_prop)
          (by fun_prop))).mem_nhds hin)] with u hu
      exact ⟨hu.1, (rimPoint_of_lt hu.2).trans (congrArg (point n) (glue_unglue i u))⟩

open Classical in
/-- The chart used at a point. -/
def patchAt (p : Point n) : Patch n :=
  if p = infinity then .puncture
  else if h : ∃ i, ‖coord p + mid n i‖ = 1 then .rim h.choose else .plane

/-- The chart at infinity. -/
theorem patchAt_infinity : patchAt (infinity (n := n)) = .puncture := if_pos rfl

/-- The chart at a point of the open plane. -/
theorem patchAt_open (h : w ∈ openPlane n) : patchAt (point n w) = .plane := by
  rw [patchAt, if_neg (point_ne_infinity (isPlanePoint_of_mem_openPlane h)), dif_neg]
  rintro ⟨i, hi⟩
  rw [coord_point (isPlanePoint_of_mem_openPlane h)] at hi
  exact (h i).1.ne' hi

/-- A point of a left rim lies in its annulus. -/
theorem mem_collar_of_eq_one (h : ‖w + mid n i‖ = 1) : w ∈ collar n i :=
  ⟨by rw [h]; norm_num, by rw [h]; norm_num⟩

/-- The chart at a point of a rim. -/
theorem patchAt_rim (h : ‖w + mid n i‖ = 1) : patchAt (point n w) = .rim i := by
  have hp := isPlanePoint_of_collar (mem_collar_of_eq_one h) h.ge
  have hex : ∃ j, ‖coord (point n w) + mid n j‖ = 1 := ⟨i, by rw [coord_point hp]; exact h⟩
  rw [patchAt, if_neg (point_ne_infinity hp), dif_pos hex]
  refine congrArg _ (by_contra fun hne => ?_)
  have h2 := (two_lt_of_add (v := w) (i := i) (by rw [h]; norm_num)).1 _ hne
  have h3 := hex.choose_spec
  generalize hex.choose = j at hne h2 h3
  rw [coord_point hp] at h3
  exact h2.not_ge (h3.trans_le one_le_two)

/-- A plane point is on a left rim or in the open plane. -/
theorem rim_or_open (h : IsPlanePoint n w) : (∃ i, ‖w + mid n i‖ = 1) ∨ w ∈ openPlane n :=
  or_iff_not_imp_left.2 fun hne i =>
    ⟨lt_of_le_of_ne (h i).1 fun e => hne ⟨i, e.symm⟩, (h i).2⟩

/-- A point lies in the domain of its chart. -/
theorem mem_param_patchAt (p : Point n) : p ∈ param (patchAt p) '' dom (patchAt p) := by
  rcases exists_eq p with rfl | ⟨w, hw, rfl⟩
  · rw [patchAt_infinity]
    exact ⟨0, mem_ball_self (by positivity), infPoint_zero⟩
  rcases rim_or_open hw with ⟨i, hi⟩ | ho
  · rw [patchAt_rim hi]
    exact ⟨w, mem_collar_of_eq_one hi, rimPoint_of_le hi.ge⟩
  · rw [patchAt_open ho]
    exact ⟨w, ho, rfl⟩

/-- The inverse of a parametrisation, without topology. -/
def partialChart (k : Patch n) : PartialEquiv (Point n) ℂ :=
  ((injOn_param k).toPartialEquiv (param k) (dom k)).symm

/-- It undoes the parametrisation. -/
theorem partialChart_param {k : Patch n} {z : ℂ} (hz : z ∈ dom k) :
    partialChart k (param k z) = z :=
  ((injOn_param k).toPartialEquiv (param k) (dom k)).left_inv hz

/-- The changes of coordinates are analytic. -/
theorem exists_analytic_transition {k l : Patch n} {z : ℂ}
    (hz : z ∈ ((partialChart k).symm.trans (partialChart l)).source) :
    ∃ A : ℂ → ℂ, ContDiffAt ℂ ω A z ∧
      ∀ᶠ u in 𝓝 z, u ∈ ((partialChart k).symm.trans (partialChart l)).source ∧
        (partialChart k).symm.trans (partialChart l) u = A u := by
  obtain ⟨hz1, w, hw, e⟩ := hz
  obtain ⟨A, hA, hev⟩ := exists_transition hz1 hw e.symm
  refine ⟨A, hA, ?_⟩
  filter_upwards [hev, (isOpen_dom k).mem_nhds hz1] with u hu hu1
  refine ⟨⟨hu1, A u, hu.1, hu.2⟩, ?_⟩
  change partialChart l (param k u) = A u
  rw [← hu.2, partialChart_param hu.1]

/-- The atlas, without topology. -/
def core (n : ℕ) : ChartedSpaceCore ℂ (Point n) where
  atlas := range partialChart
  chartAt p := partialChart (patchAt p)
  mem_chart_source p := mem_param_patchAt p
  chart_mem_atlas p := mem_range_self _
  open_source := by
    rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    obtain ⟨A, -, hev⟩ := exists_analytic_transition hz
    exact hev.mono fun u hu => hu.1
  continuousOn_toFun := by
    rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩ z hz
    obtain ⟨A, hA, hev⟩ := exists_analytic_transition hz
    exact (hA.continuousAt.congr (hev.mono fun u hu => hu.2.symm)).continuousWithinAt

instance : TopologicalSpace (Point n) := (core n).toTopologicalSpace

instance : ChartedSpace ℂ (Point n) := (core n).toChartedSpace

instance : Nonempty (Point n) := ⟨infinity⟩

/-- The charts. -/
def chart (k : Patch n) : OpenPartialHomeomorph (Point n) ℂ :=
  (core n).openPartialHomeomorph (partialChart k) (mem_range_self k)

/-- The preferred chart. -/
theorem chartAt_eq (p : Point n) : chartAt ℂ p = chart (patchAt p) := rfl

/-- A chart is inverse to its parametrisation. -/
theorem chart_param {k : Patch n} {z : ℂ} (hz : z ∈ dom k) : chart k (param k z) = z :=
  partialChart_param hz

/-- A point parametrised is in the chart. -/
theorem param_mem_source {k : Patch n} {z : ℂ} (hz : z ∈ dom k) :
    param k z ∈ (chart k).source :=
  ⟨z, hz, rfl⟩

/-- The charts belong to the atlas. -/
theorem chart_mem (k : Patch n) : chart k ∈ atlas ℂ (Point n) := by
  change chart k ∈ ⋃ (c : PartialEquiv (Point n) ℂ) (hc : c ∈ (core n).atlas),
    {(core n).openPartialHomeomorph c hc}
  simp only [mem_iUnion, mem_singleton_iff]
  exact ⟨_, mem_range_self k, rfl⟩

instance : IsManifold 𝓘(ℂ) ω (Point n) := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  change e ∈ ⋃ (c : PartialEquiv (Point n) ℂ) (hc : c ∈ (core n).atlas),
    {(core n).openPartialHomeomorph c hc} at he
  change e' ∈ ⋃ (c : PartialEquiv (Point n) ℂ) (hc : c ∈ (core n).atlas),
    {(core n).openPartialHomeomorph c hc} at he'
  simp only [mem_iUnion, mem_singleton_iff] at he he'
  obtain ⟨_, ⟨k, rfl⟩, rfl⟩ := he
  obtain ⟨_, ⟨l, rfl⟩, rfl⟩ := he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, preimage_id, range_id,
    inter_univ, Function.comp_id, Function.id_comp]
  intro z hz
  obtain ⟨A, hA, hev⟩ := exists_analytic_transition hz
  exact (hA.congr_of_eventuallyEq (hev.mono fun u hu => hu.2)).contDiffWithinAt

/-- The parametrisations are continuous. -/
theorem continuousOn_param (k : Patch n) : ContinuousOn (param k) (dom k) :=
  (chart k).continuousOn_symm

/-- The parametrisation inverts the chart. -/
theorem param_chart {k : Patch n} {p : Point n} (hp : p ∈ (chart k).source) :
    param k (chart k p) = p :=
  (chart k).left_inv hp

/-- A map is continuous if it is so in the parametrisations. -/
theorem continuous_iff {Y : Type*} [TopologicalSpace Y] {f : Point n → Y} :
    Continuous f ↔ ∀ k, ContinuousOn (f ∘ param k) (dom k) := by
  refine ⟨fun hf k => hf.comp_continuousOn (continuousOn_param k), fun h => ?_⟩
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨z, hz, hzp⟩ := mem_param_patchAt p
  generalize patchAt p = k at hz hzp
  subst hzp
  have hs := param_mem_source hz
  refine ContinuousAt.congr (f := (f ∘ param k) ∘ chart k) ?_ ?_
  · refine ContinuousAt.comp ?_ ((chart k).continuousAt hs)
    rw [chart_param hz]
    exact (h k).continuousAt ((isOpen_dom k).mem_nhds hz)
  · filter_upwards [(chart k).open_source.mem_nhds hs] with q hq
    exact congrArg f (param_chart hq)

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel
