/-
The open book of the great circle in the three-sphere.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The open book of the great circle in the three-sphere

The three-sphere is the unit sphere of `ℝ⁴ = ℂ²`, with complex coordinates `z₁ = x₀ + i x₁` and
`z₂ = x₂ + i x₃`.  The great circle `z₂ = 0` (the curve `t ↦ (cos t, sin t, 0, 0)`) is the axis
of an open book: off the axis the direction `z₂ / |z₂|` is a map to the circle, and the points
where it takes the value `θ`, together with the axis, form a closed half of a great two-sphere,
the page at `θ`.  They are the explicit witnesses for statements about surfaces
bounded by the great circle and about fibrations of its complement over the circle:

* `Knot.OpenBook.axis`, `Knot.OpenBook.page`: the axis and the pages, as subsets of the sphere;
* `Knot.OpenBook.proj`: the angular coordinate on the complement of the axis;
* `Knot.OpenBook.homeomorph`, `Knot.OpenBook.trivialization`: the complement of the axis is the
  product of the circle and the open unit disc, and the angular coordinate is the projection to
  the circle, so it is a trivial fibre bundle;
* `Knot.OpenBook.image_fibre`, `Knot.OpenBook.closure_image_fibre`: a fibre is a page minus the
  axis, and its closure in the sphere is the page;
* `Knot.OpenBook.pageHomeomorph`: a page is a closed disc whose boundary circle is the axis;
* `Knot.OpenBook.isCompact_page`, `Knot.OpenBook.isConnected_page`.
-/

noncomputable section

namespace Knot.OpenBook

/-- The first complex coordinate `x₀ + i x₁` of a point of `ℝ⁴`. -/
def z₁ (x : EuclideanSpace ℝ (Fin 4)) : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I

/-- The second complex coordinate `x₂ + i x₃` of a point of `ℝ⁴`. -/
def z₂ (x : EuclideanSpace ℝ (Fin 4)) : ℂ := (x 2 : ℂ) + (x 3 : ℂ) * Complex.I

/-- The point of `ℝ⁴` with complex coordinates `(a, b)`. -/
def pt (a b : ℂ) : EuclideanSpace ℝ (Fin 4) := !₂[a.re, a.im, b.re, b.im]

/-- The real part of the first complex coordinate is the coordinate `x₀`. -/
@[simp] theorem z₁_re (x : EuclideanSpace ℝ (Fin 4)) : (z₁ x).re = x 0 := by simp [z₁]
/-- The imaginary part of the first complex coordinate is the coordinate `x₁`. -/
@[simp] theorem z₁_im (x : EuclideanSpace ℝ (Fin 4)) : (z₁ x).im = x 1 := by simp [z₁]
/-- The real part of the second complex coordinate is the coordinate `x₂`. -/
@[simp] theorem z₂_re (x : EuclideanSpace ℝ (Fin 4)) : (z₂ x).re = x 2 := by simp [z₂]
/-- The imaginary part of the second complex coordinate is the coordinate `x₃`. -/
@[simp] theorem z₂_im (x : EuclideanSpace ℝ (Fin 4)) : (z₂ x).im = x 3 := by simp [z₂]

/-- The first complex coordinate of the point with complex coordinates `(a, b)` is `a`. -/
@[simp] theorem z₁_pt (a b : ℂ) : z₁ (pt a b) = a := by
  apply Complex.ext <;> simp [pt]

/-- The second complex coordinate of the point with complex coordinates `(a, b)` is `b`. -/
@[simp] theorem z₂_pt (a b : ℂ) : z₂ (pt a b) = b := by
  apply Complex.ext <;> simp [pt]

/-- A point of `ℝ⁴` is recovered from its two complex coordinates. -/
@[simp] theorem pt_z₁_z₂ (x : EuclideanSpace ℝ (Fin 4)) : pt (z₁ x) (z₂ x) = x := by
  ext i
  fin_cases i <;> simp [pt]

/-- The first complex coordinate is continuous. -/
theorem continuous_z₁ : Continuous z₁ := by
  unfold z₁
  fun_prop

/-- The second complex coordinate is continuous. -/
theorem continuous_z₂ : Continuous z₂ := by
  unfold z₂
  fun_prop

/-- The point with complex coordinates `(a, b)` depends continuously on `(a, b)`. -/
theorem continuous_pt : Continuous fun p : ℂ × ℂ => pt p.1 p.2 := by
  unfold pt
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The squared norm of a point of `ℝ⁴` is the sum of the squared moduli of its two complex
coordinates. -/
theorem norm_sq_eq (x : EuclideanSpace ℝ (Fin 4)) : ‖x‖ ^ 2 = ‖z₁ x‖ ^ 2 + ‖z₂ x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [z₁_re, z₁_im, z₂_re, z₂_im]
  ring

/-- The squared norm of the point with complex coordinates `(a, b)` is `|a|² + |b|²`. -/
theorem norm_pt_sq (a b : ℂ) : ‖pt a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [norm_sq_eq, z₁_pt, z₂_pt]

/-- The point with complex coordinates `(a, b)` lies on the unit sphere when `|a|² + |b|² = 1`. -/
theorem pt_mem_sphere {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    pt a b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h1 : ‖pt a b‖ ^ 2 = 1 := by rw [norm_pt_sq, h]
  nlinarith [norm_nonneg (pt a b)]

/-- On the unit sphere the squared moduli of the two complex coordinates add up to one. -/
theorem sq_add_sq_of_mem_sphere (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖z₁ (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 + ‖z₂ (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
  rw [← norm_sq_eq, mem_sphere_zero_iff_norm.1 x.2]
  norm_num

/-- The axis of the open book: the great circle `z₂ = 0` of the three-sphere. -/
def axis : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | z₂ (x : EuclideanSpace ℝ (Fin 4)) = 0}

/-- The axis is a closed subset of the three-sphere. -/
theorem isClosed_axis : IsClosed axis :=
  isClosed_eq (continuous_z₂.comp continuous_subtype_val) continuous_const

/-- The page of the open book at the angle `θ`: the closed half of a great two-sphere consisting of
the points whose second complex coordinate is a non-negative multiple of `θ`. -/
def page (θ : Circle) : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | ∃ r : ℝ, 0 ≤ r ∧ z₂ (x : EuclideanSpace ℝ (Fin 4)) = r • (θ : ℂ)}

/-- Every page contains the axis. -/
theorem axis_subset_page (θ : Circle) : axis ⊆ page θ := fun x hx =>
  ⟨0, le_rfl, by rw [zero_smul]; exact hx⟩

/-- The angular coordinate of the open book: the direction `z₂ / |z₂|` of the second complex
coordinate, defined off the axis. -/
def proj (x : ↥(axisᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) : Circle where
  val := z₂ (x : EuclideanSpace ℝ (Fin 4)) / ‖z₂ (x : EuclideanSpace ℝ (Fin 4))‖
  property := mem_sphere_zero_iff_norm.2 <| by
    have h : z₂ (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := x.2
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]

/-- The angular coordinate as a complex number. -/
theorem coe_proj (x : ↥(axisᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    (proj x : ℂ) = z₂ (x : EuclideanSpace ℝ (Fin 4)) / ‖z₂ (x : EuclideanSpace ℝ (Fin 4))‖ := rfl

/-- The angular coordinate is continuous on the complement of the axis. -/
theorem continuous_proj : Continuous proj := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun x : ↥(axisᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =>
      z₂ (x : EuclideanSpace ℝ (Fin 4)) :=
    continuous_z₂.comp (continuous_subtype_val.comp continuous_subtype_val)
  refine h1.div (Complex.continuous_ofReal.comp h1.norm) fun x => ?_
  have h : z₂ (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := x.2
  exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)

/-- The height `√(1 - |w|²)` of the unit sphere over the point `w` of the closed unit disc. -/
def rad (w : ℂ) : ℝ := Real.sqrt (1 - ‖w‖ ^ 2)

/-- The height function `w ↦ √(1 - |w|²)` is continuous. -/
theorem continuous_rad : Continuous rad := by
  unfold rad
  fun_prop

/-- The height is non-negative. -/
theorem rad_nonneg (w : ℂ) : 0 ≤ rad w := Real.sqrt_nonneg _

/-- On the closed unit disc the square of the height is `1 - |w|²`. -/
theorem rad_sq {w : ℂ} (hw : ‖w‖ ≤ 1) : rad w ^ 2 = 1 - ‖w‖ ^ 2 := by
  have h : (0 : ℝ) ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  exact Real.sq_sqrt h

/-- The height is positive on the open unit disc. -/
theorem rad_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < rad w := by
  have h : (0 : ℝ) < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  exact Real.sqrt_pos.2 h

/-- The height vanishes on the unit circle. -/
theorem rad_eq_zero {w : ℂ} (hw : ‖w‖ = 1) : rad w = 0 := by
  simp [rad, hw]

/-- The modulus of the multiple `√(1 - |w|²) θ` of a unit complex number is the height. -/
theorem norm_rad_smul (w : ℂ) (θ : Circle) : ‖rad w • (θ : ℂ)‖ = rad w := by
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (rad_nonneg w)]

/-- On the three-sphere the height over the first complex coordinate is the modulus of the
second. -/
theorem rad_z₁ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    rad (z₁ (x : EuclideanSpace ℝ (Fin 4))) = ‖z₂ (x : EuclideanSpace ℝ (Fin 4))‖ := by
  have h := sq_add_sq_of_mem_sphere x
  have h2 : 1 - ‖z₁ (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = ‖z₂ (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 := by
    linarith
  rw [rad, h2, Real.sqrt_sq (norm_nonneg _)]

/-- On the three-sphere the first complex coordinate lies in the closed unit disc. -/
theorem norm_z₁_le (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖z₁ (x : EuclideanSpace ℝ (Fin 4))‖ ≤ 1 := by
  have h := sq_add_sq_of_mem_sphere x
  nlinarith [norm_nonneg (z₁ (x : EuclideanSpace ℝ (Fin 4))),
    norm_nonneg (z₂ (x : EuclideanSpace ℝ (Fin 4)))]

/-- Off the axis the first complex coordinate lies in the open unit disc. -/
theorem norm_z₁_lt {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∉ axis) :
    ‖z₁ (x : EuclideanSpace ℝ (Fin 4))‖ < 1 := by
  have h := sq_add_sq_of_mem_sphere x
  have h2 : 0 < ‖z₂ (x : EuclideanSpace ℝ (Fin 4))‖ := norm_pos_iff.2 hx
  nlinarith [norm_nonneg (z₁ (x : EuclideanSpace ℝ (Fin 4)))]

/-- A point of the three-sphere lies on the axis exactly when its first complex coordinate has
modulus one. -/
theorem mem_axis_iff_norm_z₁ {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    x ∈ axis ↔ ‖z₁ (x : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
  constructor
  · intro hx
    have h := sq_add_sq_of_mem_sphere x
    have hx' : z₂ (x : EuclideanSpace ℝ (Fin 4)) = 0 := hx
    rw [hx', norm_zero] at h
    nlinarith [norm_nonneg (z₁ (x : EuclideanSpace ℝ (Fin 4)))]
  · intro h
    by_contra hx
    exact absurd h (norm_z₁_lt hx).ne

/-- The point of the three-sphere with first complex coordinate `w`, `|w| ≤ 1`, and second
complex coordinate the non-negative multiple `√(1 - |w|²) θ` of `θ`. -/
def lift (θ : Circle) (w : Metric.closedBall (0 : ℂ) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨pt w (rad w • (θ : ℂ)), pt_mem_sphere (by
    have hw : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
    rw [norm_rad_smul, rad_sq hw]; ring)⟩

/-- The first complex coordinate of `lift θ w` is `w`. -/
@[simp] theorem z₁_lift (θ : Circle) (w : Metric.closedBall (0 : ℂ) 1) :
    z₁ (lift θ w : EuclideanSpace ℝ (Fin 4)) = w := z₁_pt _ _

/-- The second complex coordinate of `lift θ w` is `√(1 - |w|²) θ`. -/
@[simp] theorem z₂_lift (θ : Circle) (w : Metric.closedBall (0 : ℂ) 1) :
    z₂ (lift θ w : EuclideanSpace ℝ (Fin 4)) = rad w • (θ : ℂ) := z₂_pt _ _

/-- The point `lift θ w` depends continuously on `(θ, w)`. -/
theorem continuous_lift :
    Continuous fun p : Circle × Metric.closedBall (0 : ℂ) 1 => lift p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pt.comp (Continuous.prodMk ?_ ?_)
  · exact continuous_subtype_val.comp continuous_snd
  · exact (continuous_rad.comp (continuous_subtype_val.comp continuous_snd)).smul
      (continuous_subtype_val.comp continuous_fst)

/-- The point `lift θ w` lies on the page at `θ`. -/
theorem lift_mem_page (θ : Circle) (w : Metric.closedBall (0 : ℂ) 1) : lift θ w ∈ page θ :=
  ⟨rad w, rad_nonneg _, z₂_lift θ w⟩

/-- The point `lift θ w` lies on the axis exactly when `|w| = 1`. -/
theorem lift_mem_axis_iff (θ : Circle) (w : Metric.closedBall (0 : ℂ) 1) :
    lift θ w ∈ axis ↔ ‖(w : ℂ)‖ = 1 := by
  rw [mem_axis_iff_norm_z₁, z₁_lift]

/-- A point of the page at `θ` is the lift of its first complex coordinate. -/
theorem lift_z₁ {θ : Circle} {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ page θ) :
    lift θ ⟨z₁ (x : EuclideanSpace ℝ (Fin 4)), mem_closedBall_zero_iff.2 (norm_z₁_le x)⟩ = x := by
  obtain ⟨r, hr, hxr⟩ := hx
  apply Subtype.ext
  have h1 : rad (z₁ (x : EuclideanSpace ℝ (Fin 4))) = r := by
    rw [rad_z₁, hxr, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr]
  change pt (z₁ (x : EuclideanSpace ℝ (Fin 4))) (rad (z₁ (x : EuclideanSpace ℝ (Fin 4))) • (θ : ℂ)) = x
  rw [h1, ← hxr, pt_z₁_z₂]

/-- The page at the angle `θ` is homeomorphic to the closed unit disc, by the first complex
coordinate. -/
def pageHomeomorph (θ : Circle) : ↥(page θ) ≃ₜ Metric.closedBall (0 : ℂ) 1 where
  toFun x := ⟨z₁ ((x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)),
    mem_closedBall_zero_iff.2 (norm_z₁_le x)⟩
  invFun w := ⟨lift θ w, lift_mem_page θ w⟩
  left_inv x := Subtype.ext (lift_z₁ x.2)
  right_inv w := Subtype.ext (z₁_lift θ w)
  continuous_toFun := Continuous.subtype_mk
    (continuous_z₁.comp (continuous_subtype_val.comp continuous_subtype_val)) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_lift.comp (Continuous.prodMk continuous_const continuous_id)) _

/-- The homeomorphism of a page with the closed unit disc carries the axis, and nothing else, to
the unit circle. -/
theorem pageHomeomorph_mem_sphere_iff (θ : Circle) (x : ↥(page θ)) :
    ((pageHomeomorph θ x : Metric.closedBall (0 : ℂ) 1) : ℂ) ∈ Metric.sphere (0 : ℂ) 1 ↔
      (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ axis := by
  rw [mem_axis_iff_norm_z₁, mem_sphere_zero_iff_norm]
  rfl


/-- For `|w| < 1` the point `lift θ w` is off the axis. -/
theorem lift_not_mem_axis (θ : Circle) {w : Metric.closedBall (0 : ℂ) 1} (hw : ‖(w : ℂ)‖ < 1) :
    lift θ w ∉ axis := by
  rw [lift_mem_axis_iff]
  exact hw.ne

/-- For `|w| < 1` the angular coordinate of `lift θ w` is `θ`. -/
theorem proj_lift (θ : Circle) {w : Metric.closedBall (0 : ℂ) 1} (hw : ‖(w : ℂ)‖ < 1) :
    proj ⟨lift θ w, lift_not_mem_axis θ hw⟩ = θ := by
  apply Subtype.ext
  rw [coe_proj]
  change z₂ (lift θ w : EuclideanSpace ℝ (Fin 4)) / ‖z₂ (lift θ w : EuclideanSpace ℝ (Fin 4))‖ = θ
  rw [z₂_lift, norm_rad_smul, Complex.real_smul, mul_comm, mul_div_assoc,
    div_self (Complex.ofReal_ne_zero.2 (rad_pos hw).ne'), mul_one]

/-- A point off the axis lies on the page at its own angular coordinate. -/
theorem mem_page_proj (x : ↥(axisᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ page (proj x) := by
  refine ⟨‖z₂ ((x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))‖,
    norm_nonneg _, ?_⟩
  have h : z₂ ((x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) ≠ 0 :=
    x.2
  rw [coe_proj, Complex.real_smul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h))]

/-- A point off the axis has angular coordinate `θ` exactly when it lies on the page at `θ`. -/
theorem proj_eq_iff (x : ↥(axisᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (θ : Circle) : proj x = θ ↔ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ page θ := by
  constructor
  · rintro rfl
    exact mem_page_proj x
  · intro hx
    have h1 := lift_z₁ hx
    have h2 : ‖((⟨z₁ ((x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)), mem_closedBall_zero_iff.2 (norm_z₁_le x)⟩ :
        Metric.closedBall (0 : ℂ) 1) : ℂ)‖ < 1 := norm_z₁_lt x.2
    have h3 := proj_lift θ h2
    rw [← h3]
    congr 1
    exact Subtype.ext h1.symm

/-- The fibre of the angular coordinate over `θ` is the page at `θ` with the axis removed. -/
theorem image_fibre (θ : Circle) :
    (Subtype.val : ↥(axisᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) → _) ''
      (proj ⁻¹' {θ}) = page θ \ axis := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(proj_eq_iff y θ).1 hy, y.2⟩
  · rintro ⟨hx, hx'⟩
    exact ⟨⟨x, hx'⟩, (proj_eq_iff ⟨x, hx'⟩ θ).2 hx, rfl⟩

/-- The complement of the axis is homeomorphic to the product of the circle and the open unit
disc, by the angular coordinate and the first complex coordinate. -/
def homeomorph : ↥(axisᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ≃ₜ
    Circle × Metric.ball (0 : ℂ) 1 where
  toFun x := (proj x, ⟨z₁ ((x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    EuclideanSpace ℝ (Fin 4)), mem_ball_zero_iff.2 (norm_z₁_lt x.2)⟩)
  invFun p := ⟨lift p.1 ⟨p.2, Metric.ball_subset_closedBall p.2.2⟩,
    lift_not_mem_axis p.1 (mem_ball_zero_iff.1 p.2.2)⟩
  left_inv x := by
    apply Subtype.ext
    exact lift_z₁ (mem_page_proj x)
  right_inv p := by
    refine Prod.ext ?_ (Subtype.ext (z₁_lift _ _))
    exact proj_lift p.1 (mem_ball_zero_iff.1 p.2.2)
  continuous_toFun := continuous_proj.prodMk (Continuous.subtype_mk
    (continuous_z₁.comp (continuous_subtype_val.comp continuous_subtype_val)) _)
  continuous_invFun := Continuous.subtype_mk (continuous_lift.comp
    (continuous_fst.prodMk (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _)))
    _

/-- The first component of the product chart is the angular coordinate. -/
@[simp] theorem homeomorph_fst
    (x : ↥(axisᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    (homeomorph x).1 = proj x := rfl

/-- The angular coordinate is a trivial fibre bundle over the circle with fibre the open unit
disc: a trivialization defined over the whole circle. -/
def trivialization : Bundle.Trivialization (Metric.ball (0 : ℂ) 1) proj where
  toOpenPartialHomeomorph := homeomorph.toOpenPartialHomeomorph
  baseSet := Set.univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := by simp
  proj_toFun _ _ := rfl

/-- The trivialization of the angular coordinate is defined over the whole circle. -/
@[simp] theorem trivialization_baseSet : trivialization.baseSet = Set.univ := rfl


/-- The page at `θ` is the image of the closed unit disc under `lift θ`. -/
theorem page_eq_range (θ : Circle) : page θ = Set.range (lift θ) := by
  ext x
  constructor
  · intro hx
    exact ⟨_, lift_z₁ hx⟩
  · rintro ⟨w, rfl⟩
    exact lift_mem_page θ w

/-- Every page is compact. -/
theorem isCompact_page (θ : Circle) : IsCompact (page θ) := by
  rw [page_eq_range]
  exact isCompact_range (continuous_lift.comp (Continuous.prodMk continuous_const continuous_id))

/-- Every page is closed in the three-sphere. -/
theorem isClosed_page (θ : Circle) : IsClosed (page θ) := (isCompact_page θ).isClosed

/-- The open unit disc is dense in the closed unit disc. -/
theorem dense_open_disc :
    Dense {w : Metric.closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ < 1} := by
  intro w
  rw [closure_subtype]
  have h : (Subtype.val : Metric.closedBall (0 : ℂ) 1 → ℂ) '' {w | ‖(w : ℂ)‖ < 1} =
      Metric.ball (0 : ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact mem_ball_zero_iff.2 hw
    · intro hz
      exact ⟨⟨z, Metric.ball_subset_closedBall hz⟩, mem_ball_zero_iff.1 hz, rfl⟩
  rw [h, closure_ball (0 : ℂ) one_ne_zero]
  exact w.2

/-- The image of the open unit disc under `lift θ` is the page at `θ` with the axis removed. -/
theorem image_lift_open_disc (θ : Circle) :
    lift θ '' {w : Metric.closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ < 1} = page θ \ axis := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨lift_mem_page θ w, lift_not_mem_axis θ hw⟩
  · rintro ⟨hx, hx'⟩
    exact ⟨_, norm_z₁_lt hx', lift_z₁ hx⟩

/-- The closure of a page minus the axis is the whole page. -/
theorem closure_page_diff_axis (θ : Circle) : closure (page θ \ axis) = page θ := by
  apply Set.Subset.antisymm
  · exact closure_minimal Set.sdiff_subset (isClosed_page θ)
  · rw [← image_lift_open_disc, page_eq_range, ← Set.image_univ, ← dense_open_disc.closure_eq]
    exact image_closure_subset_closure_image
      (continuous_lift.comp (Continuous.prodMk continuous_const continuous_id))

/-- The closure in the three-sphere of the fibre of the angular coordinate over `θ` is the page
at `θ`. -/
theorem closure_image_fibre (θ : Circle) :
    closure ((Subtype.val : ↥(axisᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) → _) ''
      (proj ⁻¹' {θ})) = page θ := by
  rw [image_fibre, closure_page_diff_axis]

/-- Every page is connected. -/
theorem isConnected_page (θ : Circle) : IsConnected (page θ) := by
  rw [page_eq_range, ← Set.image_univ]
  have h0 : IsConnected (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).isConnected ⟨0, by simp⟩
  have : ConnectedSpace (Metric.closedBall (0 : ℂ) 1) := isConnected_iff_connectedSpace.1 h0
  exact isConnected_univ.image _
    (continuous_lift.comp (Continuous.prodMk continuous_const continuous_id)).continuousOn

/-- The axis is the set of points of the three-sphere whose last two coordinates vanish. -/
theorem mem_axis_iff {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    x ∈ axis ↔ (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 := by
  change z₂ (x : EuclideanSpace ℝ (Fin 4)) = 0 ↔ _
  rw [Complex.ext_iff]
  simp

/-- The axis is the great circle `t ↦ (cos t, sin t, 0, 0)`. -/
theorem mem_axis_iff_exists {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    x ∈ axis ↔ ∃ t : ℝ, (x : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0] := by
  constructor
  · intro hx
    have h1 : ‖z₁ (x : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_axis_iff_norm_z₁.1 hx
    have h2 : z₂ (x : EuclideanSpace ℝ (Fin 4)) = 0 := hx
    refine ⟨Complex.arg (z₁ (x : EuclideanSpace ℝ (Fin 4))), ?_⟩
    have h3 := Complex.norm_mul_exp_arg_mul_I (z₁ (x : EuclideanSpace ℝ (Fin 4)))
    rw [h1, Complex.ofReal_one, one_mul] at h3
    have h4 : (x : EuclideanSpace ℝ (Fin 4)) =
        pt (Complex.exp (Complex.arg (z₁ (x : EuclideanSpace ℝ (Fin 4))) * Complex.I)) 0 := by
      rw [h3, ← h2, pt_z₁_z₂]
    refine h4.trans ?_
    generalize Complex.arg (z₁ (x : EuclideanSpace ℝ (Fin 4))) = t
    simp [pt, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · rintro ⟨t, ht⟩
    rw [mem_axis_iff, ht]
    simp

end Knot.OpenBook
