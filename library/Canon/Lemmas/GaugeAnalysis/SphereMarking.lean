/-
A marked connection on the circle times the sphere, marked by a circle over a pole.
-/
import Canon.Lemmas.TopologicalTheories.Excision.SphereCircleMarking
import Canon.Lemmas.GaugeAnalysis.MarkedExamples.Monodromy
import Canon.Lemmas.GaugeAnalysis.SphereMarking.Bundle

/-!
# A marked connection on the circle times the sphere

The bundle is of odd degree on each sphere.  Off the circle over the south pole the section of
the north pole has no zero, and its phase against the section of a chart squares down the changes
of frames.  The two branches of the square root of this phase give a lift there, whose sign
changes once around the circle.

## Main definitions

* `GaugeAnalysis.SphereMarking.rootLift`: the lift off the circle.
* `GaugeAnalysis.SphereMarking.markedConnection`: the marked connection.

## Main results

* `GaugeAnalysis.SphereMarking.exists_markedConnection_not_critical`: the marked connections of the
  circle over a pole exist, and the one constructed is not critical.
-/

noncomputable section

namespace GaugeAnalysis.SphereMarking

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel
open FarTopology.Excision

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'

/-- The spinor of the north pole. -/
def northSpinor : ℂ × ℂ := spinorAt (SphereCircle.north : Space)

/-- The product of the section of the north pole with that of a chart. -/
def northProduct (i : SphereCircle.Y) (x : Coord 3) : ℂ :=
  lineForm (spherePart i x) northSpinor (spinor i)

/-- The phase of this product. -/
def reference (i : SphereCircle.Y) (x : Coord 3) : Circle := phase (northProduct i x)

/-- Off the curve the section of the north pole has a positive size. -/
theorem northSize_pos {i : SphereCircle.Y} {x : Coord 3}
    (h : SphereCircle.chart i x ∉ SphereCircle.curve) :
    0 < (lineForm (spherePart i x) northSpinor northSpinor).re :=
  lineForm_spinorAt_pos (spherePart_sq i x) (sphere_sq _) fun e => h (Subtype.ext e)

/-- So off the curve the product is not zero. -/
theorem northProduct_ne_zero {i : SphereCircle.Y} {x : Coord 3}
    (h : SphereCircle.chart i x ∉ SphereCircle.curve) : northProduct i x ≠ 0 := by
  rw [← Complex.normSq_pos, northProduct, normSq_lineForm (spherePart_sq i x)]
  exact mul_pos (northSize_pos h) (size_pos i x)

/-- The phases of the section of the north pole are changed by the changes of frames. -/
theorem reference_eq {i j : SphereCircle.Y} {x y : Coord 3}
    (h : SphereCircle.chart i x = SphereCircle.chart j y)
    (hx : SphereCircle.chart i x ∉ SphereCircle.curve) :
    reference i x = reference j y * change i j x := by
  have hy : SphereCircle.chart j y ∉ SphereCircle.curve := h ▸ hx
  have hn : lineForm (spherePart i x) northSpinor (spinor i) ≠ 0 := northProduct_ne_zero hx
  rw [reference, reference, change, ← phase_mul (northProduct_ne_zero hy) (product_ne_zero h),
    northProduct, northProduct, product, ← spherePart_eq h, lineForm_mul (spherePart_sq i x),
    lineForm_self _ (spinor j), phase_mul hn (by exact_mod_cast (size_pos_of_eq h).ne'),
    phase_ofReal (size_pos_of_eq h), mul_one]

/-- The product is continuous. -/
theorem continuous_northProduct (i : SphereCircle.Y) : Continuous (northProduct i) :=
  ((continuous_const (y := spinorInner northSpinor (spinor i))).add
    ((innerPauli northSpinor (spinor i)).continuous.comp
      (contDiff_spherePart i).continuous)).div_const 2

/-- The points of a chart off the curve. -/
def offCurve (i : SphereCircle.Y) : Set (Coord 3) :=
  {x | SphereCircle.chart i x ∉ SphereCircle.curve}

/-- They form an open set. -/
theorem isOpen_offCurve (i : SphereCircle.Y) : IsOpen (offCurve i) :=
  SphereCircle.isClosed_curve.isOpen_compl.preimage (SphereCircle.contMDiff_chart i).continuous

/-- On it the phase is continuous. -/
theorem continuousOn_reference (i : SphereCircle.Y) :
    ContinuousOn (reference i) (offCurve i) := by
  rw [(show Topology.IsInducing (fun z : Circle => (z : ℂ)) from ⟨rfl⟩).continuousOn_iff]
  refine ContinuousOn.congr (f := fun x => northProduct i x / (‖northProduct i x‖ : ℂ)) ?_
    fun x hx => coe_phase (northProduct_ne_zero hx)
  exact (continuous_northProduct i).continuousOn.div
    (Complex.continuous_ofReal.comp (continuous_northProduct i).norm).continuousOn
      fun x hx => by simpa using northProduct_ne_zero hx

/-- The piece of a chart off the curve over a slit circle. -/
def slitPiece (i : SphereCircle.Y) (b : Bool) : SphereCircle.sphereAtlas.Index × Set (Coord 3) :=
  (i, offCurve i ∩ reference i ⁻¹' slitCircle b)

open Classical in
/-- The branch of the square root on a piece. -/
def branch (p : SphereCircle.sphereAtlas.Index × Set (Coord 3)) : Bool :=
  decide (p.2 ⊆ reference p.1 ⁻¹' slitCircle true)

/-- The square root of the phase on a piece. -/
def pieceRoot (p : SphereCircle.sphereAtlas.Index × Set (Coord 3)) (x : Coord 3) : Circle :=
  root (branch p) (reference p.1 x)

/-- On a piece the phase lies in the slit circle of its branch. -/
theorem reference_mem_slitCircle {p : SphereCircle.sphereAtlas.Index × Set (Coord 3)}
    (hp : p ∈ range fun q : SphereCircle.Y × Bool => slitPiece q.1 q.2) {x : Coord 3}
    (hx : x ∈ p.2) : reference p.1 x ∈ slitCircle (branch p) := by
  classical
  obtain ⟨⟨i, b⟩, rfl⟩ := hp
  by_cases h : (slitPiece i b).2 ⊆ reference i ⁻¹' slitCircle true
  · rw [show branch (slitPiece i b) = true from decide_eq_true h]
    exact h hx
  · rw [show branch (slitPiece i b) = false from decide_eq_false h]
    cases b
    · exact hx.2
    · exact absurd inter_subset_right h

/-- The square root squares to the change of frames. -/
theorem pieceRoot_mul {p q : SphereCircle.sphereAtlas.Index × Set (Coord 3)} {x y : Coord 3}
    (h : SphereCircle.chart p.1 x = SphereCircle.chart q.1 y)
    (hx : SphereCircle.chart p.1 x ∉ SphereCircle.curve) :
    (pieceRoot q y)⁻¹ * pieceRoot p x * ((pieceRoot q y)⁻¹ * pieceRoot p x) =
      change p.1 q.1 x := by
  rw [mul_mul_mul_comm, ← mul_inv, pieceRoot, pieceRoot, root_mul_self, root_mul_self,
    reference_eq h hx, inv_mul_cancel_left]

/-- **The lift off the curve** by the two branches of the square root of the phase. -/
def rootLift :
    SpinLift lineBundle ((univ : Set SphereCircle.Y) \ (∅ ∪ SphereCircle.curve)) where
  pieces := range fun q : SphereCircle.Y × Bool => slitPiece q.1 q.2
  isOpen_piece := by
    rintro p ⟨⟨i, b⟩, rfl⟩
    refine ⟨(continuousOn_reference i).isOpen_inter_preimage (isOpen_offCurve i)
      (isOpen_slitCircle b), fun x hx => ⟨⟨mem_univ x, isFree_empty x⟩, mem_univ _, ?_⟩⟩
    rintro (h | h)
    · exact h
    · exact hx.1 h
  exists_piece m hm := by
    obtain ⟨b, hb⟩ := exists_mem_slitCircle (reference m (SphereCircle.coord m m))
    have e : SphereCircle.chart m (SphereCircle.coord m m) = m :=
      SphereCircle.chart_coord (mem_chart_source _ m)
    exact ⟨slitPiece m b, ⟨(m, b), rfl⟩, _, ⟨fun h => hm.2 (Or.inr (by rwa [e] at h)), hb⟩, e⟩
  lift p q x y := axisSpin ((pieceRoot q y)⁻¹ * pieceRoot p x)
  liftsRotation p hp q hq x hx y hy e := by
    obtain ⟨⟨i, b⟩, rfl⟩ := hp
    have h := liftsRotation_axisSpin ((pieceRoot q y)⁻¹ * pieceRoot (slitPiece i b) x)
    rwa [pieceRoot_mul e hx.1] at h
  lift_comp p _ q _ o _ x _ y _ z _ _ _ := by
    rw [← axisSpin_mul, mul_assoc, mul_inv_cancel_left]
  continuousOn_lift p hp q hq U ψ hl := by
    refine continuous_axisSpin.comp_continuousOn (ContinuousOn.mul (ContinuousOn.inv ?_) ?_)
    · refine (continuousOn_root (branch q)).comp ?_ fun r hr => reference_mem_slitCircle hq hr.2
      show ContinuousOn (reference q.1 ∘ ψ) _
      refine ContinuousOn.comp (t := q.2) ?_ (hl.2.2.2.1.continuousOn.mono fun r hr => hr.1.1)
        fun r hr => hr.2
      obtain ⟨⟨j, c⟩, rfl⟩ := hq
      exact (continuousOn_reference j).mono inter_subset_left
    · refine (continuousOn_root (branch p)).comp ?_ fun r hr =>
        reference_mem_slitCircle hp hr.1.2
      obtain ⟨⟨i, b⟩, rfl⟩ := hp
      exact (continuousOn_reference i).mono fun r hr => hr.1.2.1

/-- A point of the sphere near the south pole. -/
def ringPoint {ε : ℝ} (hε : ε ^ 2 ≤ 1) (φ : ℝ) : SphereCircle.Sphere :=
  ⟨pt (-√(1 - ε ^ 2)) (ε * Real.cos φ) (ε * Real.sin φ), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp only [Fin.sum_univ_three, pt_zero, pt_one, pt_two, Real.norm_eq_abs, sq_abs]
    rw [neg_sq, Real.sq_sqrt (by linarith), mul_pow, mul_pow]
    linear_combination ε ^ 2 * Real.sin_sq_add_cos_sq φ⟩

/-- Its coordinates. -/
theorem coe_ringPoint {ε : ℝ} (hε : ε ^ 2 ≤ 1) (φ : ℝ) : (ringPoint hε φ : Space) =
    pt (-√(1 - ε ^ 2)) (ε * Real.cos φ) (ε * Real.sin φ) :=
  rfl

/-- It is close to the south pole. -/
theorem dist_ringPoint {ε : ℝ} (hε : ε ^ 2 ≤ 1) (h0 : 0 ≤ ε) (φ : ℝ) :
    dist (ringPoint hε φ) (-SphereCircle.north) ≤ 2 * ε := by
  have hs : 1 - ε ^ 2 ≤ √(1 - ε ^ 2) := by
    have h1 : √(1 - ε ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by linarith [sq_nonneg ε])
    nlinarith [Real.sq_sqrt (sub_nonneg.2 hε), Real.sqrt_nonneg (1 - ε ^ 2)]
  rw [Subtype.dist_eq, dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_le_left (by linarith)]
  simp only [Fin.sum_univ_three, PiLp.sub_apply, coe_ringPoint, pt_zero, pt_one, pt_two,
    Real.norm_eq_abs, sq_abs]
  simp [SphereCircle.north]
  nlinarith [Real.sq_sqrt (sub_nonneg.2 hε), Real.sin_sq_add_cos_sq φ, sq_nonneg ε]

/-- In the chart of a point of the curve the phase turns once around the curve. -/
theorem reference_ring {ε : ℝ} (hε : ε ^ 2 ≤ 1) (h0 : 0 < ε) {m : SphereCircle.Y}
    (hm : m ∈ SphereCircle.curve) {x : Coord 3} {φ : ℝ}
    (hx : spherePart m x = (ringPoint hε φ : Space)) : reference m x = Circle.exp (-φ) := by
  have hn : northSpinor = (2, 0) := by
    simp [northSpinor, spinorAt, SphereCircle.north]
    norm_num
  have hs : spinor m = (0, 1) := by
    simp [spinor, pole, show (SphereCircle.parts m).2 = -SphereCircle.north from hm, spinorAt,
      SphereCircle.north]
  have hu : northProduct m x = (ε : ℂ) * (Circle.exp (-φ) : ℂ) := by
    rw [northProduct, hx, hn, hs, coe_ringPoint, Circle.coe_exp, Complex.ext_iff]
    simp [lineForm, spinorInner, pauli, map_ofNat, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      -Complex.ofReal_neg]
  have hne : northProduct m x ≠ 0 := by
    rw [hu]
    exact mul_ne_zero (by exact_mod_cast h0.ne') (Circle.coe_ne_zero _)
  refine Circle.ext ?_
  rw [reference, coe_phase hne, hu, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos h0, mul_div_cancel_left₀ _ (by exact_mod_cast h0.ne')]

/-- A point of the circle with real part at least zero is off `-1`. -/
theorem mem_slitCircle_of_re {z : Circle} {b : Bool}
    (h : 0 ≤ (if b then (z : ℂ) else -(z : ℂ)).re) : z ∈ slitCircle b := by
  show (if b then (z : ℂ) else -(z : ℂ)) ∈ Complex.slitPlane
  rw [Complex.mem_slitPlane_iff]
  refine h.lt_or_eq.imp id fun e him => ?_
  have h1 := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h1
  cases b <;> simp at e him <;> nlinarith

/-- The two branches of the root at the point `-i` differ. -/
theorem root_neg_pi_div_two :
    (root false (Circle.exp (-(Real.pi / 2))))⁻¹ * root true (Circle.exp (-(Real.pi / 2))) =
      Circle.exp (-Real.pi) := by
  have e : (Circle.exp (-(Real.pi / 2)) : ℂ) = -Complex.I := by
    rw [Circle.coe_exp, Complex.ext_iff]
    simp [Complex.exp_re, Complex.exp_im]
  simp only [root, Bool.false_eq_true, if_false, if_true, e, neg_neg, Complex.arg_I,
    Complex.arg_neg_I]
  rw [← Circle.exp_add, ← Circle.exp_neg, ← Circle.exp_add]
  congr 1
  ring

/-- The two branches of the root at the point `i` agree. -/
theorem root_pi_div_two :
    (root false (Circle.exp (Real.pi / 2)))⁻¹ * root true (Circle.exp (Real.pi / 2)) = 1 := by
  have e : (Circle.exp (Real.pi / 2) : ℂ) = Complex.I := by
    rw [Circle.coe_exp, Complex.ext_iff]
    simp
  simp only [root, Bool.false_eq_true, if_false, if_true, e, Complex.arg_I, Complex.arg_neg_I]
  rw [← Circle.exp_add, ← Circle.exp_neg, ← Circle.exp_add, ← Circle.exp_zero]
  congr 1
  ring

/-- **The lift changes its sign around the curve.** -/
theorem isMarking_rootLift :
    rootLift.IsMarking (univ : Set SphereCircle.Y) SphereCircle.curve := by
  classical
  refine GaugeAnalysis.MarkedExamples.isMarking_of_jump _ (fun m hm => ?_) fun m hm => ?_
  · obtain ⟨φ, -, hφ, h⟩ := SphereCircle.isLinkLocus_curve.2.1 m ⟨hm.1.1, notMem_empty m⟩
    have h0 := (h m hφ).1 hm.1.1
    exact GaugeAnalysis.Marking.isCodimTwoAt_of_coordinates φ hφ (i := 1) (j := 2) (by decide)
      (eventually_of_mem (φ.open_source.mem_nhds hφ) fun z hz => by rw [h z hz, h0.1, h0.2])
      (by simp)
  have hmc : m ∈ SphereCircle.curve := hm.1.1
  have hsrc : m ∈ (SphereCircle.stdChart m).source := mem_chart_source _ m
  refine ⟨m, SphereCircle.coord m m, mem_univ _, SphereCircle.chart_coord hsrc,
    fun O hO hxO => ?_⟩
  set c : Circle := (SphereCircle.parts m).1
  have hpm : SphereCircle.point (c, -SphereCircle.north) = m := by
    rw [← show (SphereCircle.parts m).2 = -SphereCircle.north from hmc]
    exact SphereCircle.point_parts m
  have hpc : Continuous fun p : SphereCircle.Sphere => SphereCircle.point (c, p) :=
    Knot.UnknotSurgery.toCarrier.continuous.comp (continuous_const.prodMk continuous_id)
  have hN : IsOpen ((SphereCircle.stdChart m).source ∩ SphereCircle.coord m ⁻¹' O) :=
    (SphereCircle.contMDiffOn_coord m).continuousOn.isOpen_inter_preimage
      (SphereCircle.stdChart m).open_source hO
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hN.preimage hpc) (-SphereCircle.north) (by
    rw [mem_preimage, hpm]
    exact ⟨hsrc, hxO⟩)
  set ε := min (δ / 3) (1 / 2) with hεdef
  have h0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε : ε ^ 2 ≤ 1 := by
    have : ε ≤ 1 / 2 := min_le_right _ _
    nlinarith
  have hq : ∀ φ, SphereCircle.point (c, ringPoint hε φ) ∈
      (SphereCircle.stdChart m).source ∩ SphereCircle.coord m ⁻¹' O := fun φ =>
    hball (Metric.mem_ball.2 ((dist_ringPoint hε h0.le φ).trans_lt (by
      have : ε ≤ δ / 3 := min_le_left _ _
      linarith)))
  let ring : ℝ → Coord 3 := fun φ =>
    SphereCircle.coord m (SphereCircle.point (c, ringPoint hε φ))
  have hchart : ∀ φ, SphereCircle.chart m (ring φ) = SphereCircle.point (c, ringPoint hε φ) :=
    fun φ => SphereCircle.chart_coord (hq φ).1
  have hsphere : ∀ φ, spherePart m (ring φ) = (ringPoint hε φ : Space) := fun φ => by
    rw [spherePart, hchart, SphereCircle.parts_point]
  have href : ∀ φ, reference m (ring φ) = Circle.exp (-φ) := fun φ =>
    reference_ring hε h0 hmc (hsphere φ)
  have hoff : ∀ φ, ring φ ∈ offCurve m := fun φ h => by
    have h2 : (SphereCircle.parts (SphereCircle.chart m (ring φ))).2 = -SphereCircle.north := h
    rw [hchart, SphereCircle.parts_point] at h2
    have h3 := congrArg (fun p : SphereCircle.Sphere => (p : Space) 0) h2
    simp [coe_ringPoint, SphereCircle.north] at h3
    nlinarith [Real.sq_sqrt (sub_nonneg.2 hε), sq_pos_of_pos h0]
  have hring : Continuous ring := by
    refine (SphereCircle.contMDiffOn_coord m).continuousOn.comp_continuous
      (hpc.comp ?_) fun φ => (hq φ).1
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun k => by fin_cases k <;> fun_prop) |>.subtype_mk _
  have harc : ∀ (b : Bool) (s : Set ℝ),
      (∀ φ ∈ s, 0 ≤ (if b then (1 : ℝ) else -1) * Real.cos φ) →
      ring '' s ⊆ O ∩ (slitPiece m b).2 := by
    rintro b s hs _ ⟨φ, hφ, rfl⟩
    refine ⟨(hq φ).2, hoff φ, ?_⟩
    rw [mem_preimage, href]
    refine mem_slitCircle_of_re ?_
    have := hs φ hφ
    rw [Circle.coe_exp]
    cases b <;> simpa [Complex.exp_ofReal_mul_I_re, -Complex.ofReal_neg] using this
  have htrue := harc true (Icc (-(Real.pi / 2)) (Real.pi / 2)) fun φ hφ => by
    simpa using Real.cos_nonneg_of_mem_Icc hφ
  have hfalse := harc false (Icc (Real.pi / 2) (Real.pi + Real.pi / 2)) fun φ hφ => by
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hφ.1 hφ.2
    simpa using this
  have hπ := Real.pi_pos
  have hper : ring (Real.pi + Real.pi / 2) = ring (-(Real.pi / 2)) := by
    have e : ringPoint hε (Real.pi + Real.pi / 2) = ringPoint hε (-(Real.pi / 2)) := by
      refine Subtype.ext ?_
      rw [coe_ringPoint, coe_ringPoint,
        show Real.pi + Real.pi / 2 = -(Real.pi / 2) + 2 * Real.pi by ring, Real.cos_add_two_pi,
        Real.sin_add_two_pi]
    exact congrArg (fun p => SphereCircle.coord m (SphereCircle.point (c, p))) e
  have hbt : branch (slitPiece m true) = true := decide_eq_true inter_subset_right
  have hbf : branch (slitPiece m false) = false := by
    refine decide_eq_false fun h => ?_
    have h1 : reference m (ring Real.pi) ∈ slitCircle true :=
      h (hfalse ⟨Real.pi, ⟨by linarith, by linarith⟩, rfl⟩).2
    rw [href] at h1
    have h2 : (Circle.exp (-Real.pi) : ℂ) ∈ Complex.slitPlane := h1
    rw [Complex.mem_slitPlane_iff, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im] at h2
    norm_num at h2
  have hlift : ∀ φ, rootLift.lift (slitPiece m true) (slitPiece m false) (ring φ) (ring φ) =
      axisSpin ((root false (Circle.exp (-φ)))⁻¹ * root true (Circle.exp (-φ))) := fun φ => by
    show axisSpin ((pieceRoot (slitPiece m false) (ring φ))⁻¹ *
      pieceRoot (slitPiece m true) (ring φ)) = _
    rw [pieceRoot, pieceRoot, hbt, hbf, show (slitPiece m true).1 = m from rfl,
      show (slitPiece m false).1 = m from rfl, href]
  refine ⟨slitPiece m true, ⟨(m, true), rfl⟩, slitPiece m false, ⟨(m, false), rfl⟩, rfl, rfl,
    ring '' Icc (-(Real.pi / 2)) (Real.pi / 2),
    ring '' Icc (Real.pi / 2) (Real.pi + Real.pi / 2),
    isPreconnected_Icc.image _ hring.continuousOn, isPreconnected_Icc.image _ hring.continuousOn,
    htrue, hfalse,
    ring (Real.pi / 2), ⟨mem_image_of_mem _ ⟨by linarith, le_rfl⟩,
      mem_image_of_mem _ ⟨le_rfl, by linarith⟩⟩,
    ring (-(Real.pi / 2)), ⟨mem_image_of_mem _ ⟨le_rfl, by linarith⟩,
      hper ▸ mem_image_of_mem _ ⟨by linarith, le_rfl⟩⟩, ?_⟩
  rw [hlift, hlift, neg_neg, root_neg_pi_div_two, root_pi_div_two]
  intro h
  have h' := congrArg (fun v : ℍ[ℝ] => v.re) h
  simp [axisSpin, Circle.coe_exp] at h'
  norm_num at h'

/-- **A marked connection on the circle times the sphere**, marked by the circle over the south
pole. -/
def markedConnection :
    MarkedConnection SphereCircle.sphereAtlas (univ : Set SphereCircle.Y) SphereCircle.curve where
  bundle := lineBundle
  form := lineConnection
  isConnection := isConnection_lineConnection
  spin := rootLift
  isMarking := isMarking_rootLift

/-- **Marked connections exist**, and without a perturbation the one constructed is not
critical. -/
theorem exists_markedConnection_not_critical :
    ∃ c : MarkedConnection SphereCircle.sphereAtlas (univ : Set SphereCircle.Y) SphereCircle.curve,
      c.form ∉ criticalForms SphereCircle.sphereMetric
        ([] : Perturbation SphereCircle.sphereAtlas univ SphereCircle.curve) c.spin :=
  ⟨markedConnection, SphereCircle.not_mem_criticalSet _⟩

end GaugeAnalysis.SphereMarking

end
