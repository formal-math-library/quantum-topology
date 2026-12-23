/-
The complex coordinates of the three-sphere and its two solid tori.
-/
import Canon.Lemmas.InstantonFloer.HopfSingular.Data
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The complex coordinates of the three-sphere

The unit sphere of `ℝ⁴ = ℂ²` has the two complex coordinates `z₀ = x₀ + i x₁` and `z₁ = x₂ + i x₃`,
without common zeros.  Their zeros are two great circles, the Hopf link.  Off the zeros of one of
them the sphere is the solid torus of the directions of this coordinate and the quotients of the
other by its absolute value.

* `InstantonFloer.HopfSingular.hopfLink`: the two great circles.
* `InstantonFloer.HopfSingular.sphereCoordinates`: the two coordinates, with the Hopf link as the
  set of their zeros.
* `InstantonFloer.HopfSingular.solidTorus`, `isOpenEmbedding_solidTorus`: the solid tori.
* `InstantonFloer.HopfSingular.hasCharts_sphereCoordinates`: the coordinates of the solid tori are
  charts as in the local form of singular bundle data.
-/

open Metric Set Topology

noncomputable section

namespace InstantonFloer.HopfSingular

/-- The complex coordinate `x₀ + i x₁` or `x₂ + i x₃` of a point of `ℝ⁴`. -/
def coord (i : Bool) (x : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  if i then ⟨x 2, x 3⟩ else ⟨x 0, x 1⟩

/-- The coordinates are continuous. -/
theorem continuous_coord (i : Bool) : Continuous (coord i) := by
  have h : ∀ a b : Fin 4, Continuous fun x : EuclideanSpace ℝ (Fin 4) => (⟨x a, x b⟩ : ℂ) :=
    fun a b => by
      simp only [Complex.mk_eq_add_mul_I]
      fun_prop
  cases i
  · exact h 0 1
  · exact h 2 3

/-- The squares of the absolute values of the coordinates of a point of the sphere have the sum
one. -/
theorem norm_coord_sq_add (i : Bool) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖coord i x‖ ^ 2 + ‖coord (!i) x‖ ^ 2 = 1 := by
  have hx : ‖x.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 x.2, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four] at hx
  cases i <;> simp only [coord, Complex.sq_norm, Complex.normSq_mk, Bool.not_true, Bool.not_false,
    if_true, Bool.false_eq_true, if_false] <;> linarith

/-- The Hopf link in the three-sphere: the great circles of the last two and of the first two
coordinates. -/
def hopfLink : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | x.1 2 = 0 ∧ x.1 3 = 0} ∪ {x | x.1 0 = 0 ∧ x.1 1 = 0}

/-- **The complex coordinates of the three-sphere.** -/
def sphereCoordinates : Coordinates hopfLink where
  z i x := coord i x
  continuous_z i := (continuous_coord i).comp continuous_subtype_val
  ne_zero i x h h' := by
    have := norm_coord_sq_add i x
    rw [h, h'] at this
    norm_num at this
  mem_iff x := by
    rw [Bool.exists_bool, or_comm]
    simp [hopfLink, coord, Complex.ext_iff]

/-- The point of `ℝ⁴` with given complex coordinates. -/
def ofCoord (f : Bool → ℂ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[(f false).re, (f false).im, (f true).re, (f true).im]

/-- The coordinates of the point with given coordinates. -/
theorem coord_ofCoord (f : Bool → ℂ) (i : Bool) : coord i (ofCoord f) = f i := by
  cases i <;> rfl

/-- A point is determined by its coordinates. -/
theorem ofCoord_coord (x : EuclideanSpace ℝ (Fin 4)) : (ofCoord fun i => coord i x) = x := by
  ext i
  fin_cases i <;> rfl

/-- The point with given coordinates depends continuously on them. -/
theorem continuous_ofCoord {T : Type*} [TopologicalSpace T] {f : T → Bool → ℂ}
    (hf : ∀ i, Continuous fun t => f t i) : Continuous fun t => ofCoord (f t) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Complex.continuous_re.comp (hf false)
  · exact Complex.continuous_im.comp (hf false)
  · exact Complex.continuous_re.comp (hf true)
  · exact Complex.continuous_im.comp (hf true)

/-- A point lies on the sphere when the squares of the absolute values of its coordinates have the
sum one. -/
theorem ofCoord_mem_sphere {f : Bool → ℂ} (h : ‖f false‖ ^ 2 + ‖f true‖ ^ 2 = 1) :
    ofCoord f ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h
  change (f false).re ^ 2 + (f false).im ^ 2 + (f true).re ^ 2 + (f true).im ^ 2 = 1
  linarith

/-! ### The solid tori -/

/-- The coordinates of the point of the solid torus round the zeros of the coordinate `i`. -/
def torusCoord (i : Bool) (p : Circle × ℂ) (j : Bool) : ℂ :=
  ((√(1 + ‖p.2‖ ^ 2))⁻¹ : ℝ) * if j = i then p.2 else p.1

/-- The square root in the coordinates is positive. -/
theorem sqrt_one_add_pos (d : ℂ) : 0 < √(1 + ‖d‖ ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

/-- The point of the solid torus round the zeros of the coordinate `i`: the other coordinate has the
direction `v`, and the quotient of the coordinate `i` by the absolute value of the other is
`d`. -/
def solidTorus (i : Bool) (p : Circle × ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨ofCoord (torusCoord i p), ofCoord_mem_sphere (by
    have h := sqrt_one_add_pos p.2
    have h2 : √(1 + ‖p.2‖ ^ 2) ^ 2 = 1 + ‖p.2‖ ^ 2 := Real.sq_sqrt (by positivity)
    have h3 : ∀ z : ℂ, ‖((√(1 + ‖p.2‖ ^ 2))⁻¹ : ℝ) * z‖ ^ 2 = ‖z‖ ^ 2 / (1 + ‖p.2‖ ^ 2) := by
      intro z
      rw [norm_mul, Complex.norm_real, norm_inv, Real.norm_eq_abs, abs_of_pos h, mul_pow, inv_pow,
        h2, inv_mul_eq_div]
    have h4 : 1 + ‖p.2‖ ^ 2 ≠ 0 := by positivity
    cases i
    · change ‖_ * p.2‖ ^ 2 + ‖_ * (p.1 : ℂ)‖ ^ 2 = 1
      rw [h3, h3, Circle.norm_coe, one_pow, ← add_div, add_comm, div_self h4]
    · change ‖_ * (p.1 : ℂ)‖ ^ 2 + ‖_ * p.2‖ ^ 2 = 1
      rw [h3, h3, Circle.norm_coe, one_pow, ← add_div, div_self h4])⟩

/-- The coordinate `i` on the solid torus round its zeros. -/
theorem coord_solidTorus (i : Bool) (p : Circle × ℂ) :
    coord i (solidTorus i p : EuclideanSpace ℝ (Fin 4)) = ((√(1 + ‖p.2‖ ^ 2))⁻¹ : ℝ) * p.2 := by
  change coord i (ofCoord (torusCoord i p)) = _
  rw [coord_ofCoord, torusCoord, if_pos rfl]

/-- The other coordinate on the solid torus. -/
theorem coord_not_solidTorus (i : Bool) (p : Circle × ℂ) :
    coord (!i) (solidTorus i p : EuclideanSpace ℝ (Fin 4)) =
      ((√(1 + ‖p.2‖ ^ 2))⁻¹ : ℝ) * p.1 := by
  change coord (!i) (ofCoord (torusCoord i p)) = _
  rw [coord_ofCoord, torusCoord, if_neg (by simp)]

/-- The solid torus as a part of the sphere, with its two coordinates. -/
def solidTorusHomeo (i : Bool) :
    OpenPartialHomeomorph (Circle × ℂ) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  toFun := solidTorus i
  invFun x := (phase (coord (!i) x), coord i x / ‖coord (!i) (x : EuclideanSpace ℝ (Fin 4))‖)
  source := univ
  target := {x | coord (!i) (x : EuclideanSpace ℝ (Fin 4)) ≠ 0}
  map_source' p _ := by
    change coord (!i) (solidTorus i p : EuclideanSpace ℝ (Fin 4)) ≠ 0
    rw [coord_not_solidTorus]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (inv_ne_zero (sqrt_one_add_pos _).ne'))
      p.1.coe_ne_zero
  map_target' _ _ := trivial
  left_inv' p _ := by
    have h := inv_pos.2 (sqrt_one_add_pos p.2)
    refine Prod.ext ?_ ?_
    · rw [coord_not_solidTorus, phase_ofReal_mul h, phase_coe]
    · rw [coord_not_solidTorus, coord_solidTorus, norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos h,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 h.ne')]
  right_inv' x hx := by
    have hx' : coord (!i) (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := hx
    have hn := norm_pos_iff.2 hx'
    have h1 := norm_coord_sq_add i x
    have h2 : √(1 + ‖coord i (x : EuclideanSpace ℝ (Fin 4)) /
        ‖coord (!i) (x : EuclideanSpace ℝ (Fin 4))‖‖ ^ 2) =
          ‖coord (!i) (x : EuclideanSpace ℝ (Fin 4))‖⁻¹ := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), norm_div,
        Complex.norm_real, norm_norm, div_pow]
      field_simp
      linarith
    refine Subtype.ext ?_
    conv_rhs => rw [← ofCoord_coord x.1]
    refine congrArg ofCoord (funext fun j => ?_)
    rw [torusCoord, h2, inv_inv]
    by_cases hj : j = i
    · rw [if_pos hj, hj, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hn.ne')]
    · obtain rfl : j = !i := by cases i <;> cases j <;> simp_all
      rw [if_neg hj, norm_mul_phase]
  open_source := isOpen_univ
  open_target := isOpen_ne_fun ((continuous_coord (!i)).comp continuous_subtype_val)
    continuous_const
  continuousOn_toFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk (continuous_ofCoord fun j => ?_) _)
    refine (Complex.continuous_ofReal.comp ((Real.continuous_sqrt.comp
      (continuous_const.add (continuous_snd.norm.pow 2))).inv₀
        fun p => (sqrt_one_add_pos p.2).ne')).mul ?_
    by_cases hj : j = i
    · simpa only [if_pos hj] using continuous_snd
    · simp only [if_neg hj]
      exact continuous_subtype_val.comp continuous_fst
  continuousOn_invFun := by
    have h := (continuous_coord (!i)).comp
      (continuous_subtype_val (p := (· ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    refine (continuousOn_phase.comp h.continuousOn fun _ h => h).prodMk
      (((continuous_coord i).comp continuous_subtype_val).continuousOn.div
        (Complex.continuous_ofReal.comp h.norm).continuousOn fun x hx => ?_)
    exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)

/-- **The solid tori are open in the sphere.** -/
theorem isOpenEmbedding_solidTorus (i : Bool) : IsOpenEmbedding (solidTorus i) :=
  (solidTorusHomeo i).isOpenEmbedding rfl

/-- The points of the solid torus round the zeros of the coordinate `i`. -/
theorem solidTorus_phase {i : Bool} {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : coord i (x : EuclideanSpace ℝ (Fin 4)) = 0) :
    solidTorus i (phase (coord (!i) x), 0) = x := by
  have h : coord (!i) (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := sphereCoordinates.ne_zero i x hx
  have h1 := (solidTorusHomeo i).right_inv (x := x) h
  rwa [show (solidTorusHomeo i).symm x = (phase (coord (!i) x), 0) from
    Prod.ext rfl (by change coord i x / _ = _; rw [hx, zero_div])] at h1

/-! ### Charts -/

/-- The open half of the circle round `1`. -/
def halfCircle (t : ℝ) : Circle :=
  Circle.exp (Real.arctan t)

/-- The argument of a point of the half circle. -/
theorem arg_halfCircle (t : ℝ) : (halfCircle t : ℂ).arg = Real.arctan t :=
  Circle.arg_exp (by linarith [Real.neg_pi_div_two_lt_arctan t, Real.pi_pos])
    (by linarith [Real.arctan_lt_pi_div_two t, Real.pi_pos])

/-- The half circle is open in the circle. -/
theorem isOpenEmbedding_halfCircle : IsOpenEmbedding halfCircle := by
  have h : IsOpenEmbedding Real.arctan := by
    rw [← Real.coe_tanPartialHomeomorph_symm]
    exact Real.tanPartialHomeomorph.symm.isOpenEmbedding rfl
  refine (isLocalHomeomorph_circleExp.comp h.isLocalHomeomorph).isOpenEmbedding_of_injective
    fun s t hst => Real.arctan_injective ?_
  rw [← arg_halfCircle, ← arg_halfCircle]
  exact congrArg (fun v : Circle => (v : ℂ).arg) hst

/-- The half circle does not contain `-1`. -/
theorem halfCircle_ne_neg_one (t : ℝ) : halfCircle t ≠ -1 := fun h => by
  have h1 := arg_halfCircle t
  rw [h, Circle.coe_neg, Circle.coe_one, Complex.arg_neg_one] at h1
  linarith [Real.arctan_lt_pi_div_two t, Real.pi_pos]

/-- **Charts of the three-sphere round the Hopf link.** -/
theorem hasCharts_sphereCoordinates : sphereCoordinates.HasCharts := by
  intro i x hx
  have hx' : coord i (x : EuclideanSpace ℝ (Fin 4)) = 0 := hx
  set v := phase (coord (!i) x)
  have hv : IsOpenEmbedding fun t : ℝ => v * halfCircle t :=
    (Homeomorph.mulLeft v).isOpenEmbedding.comp isOpenEmbedding_halfCircle
  have hd : IsOpenEmbedding (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℂ ℂ) :=
    OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl
  have hd' : ∀ ζ : ℂ, (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℂ ℂ) ζ =
      ((√(1 + ‖ζ‖ ^ 2))⁻¹ : ℝ) * ζ := fun ζ => by
    rw [OpenPartialHomeomorph.univUnitBall_apply, Complex.real_smul]
  have hd1 : ∀ ζ : ℂ, ‖(OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℂ ℂ) ζ‖ < 1 :=
    fun ζ => mem_ball_zero_iff.1 (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ ζ))
  refine ⟨fun q => solidTorus i (v * halfCircle q.1, OpenPartialHomeomorph.univUnitBall q.2),
    (isOpenEmbedding_solidTorus i).comp (hv.prodMap hd), ?_, fun q => ?_⟩
  · change solidTorus i (v * halfCircle 0, OpenPartialHomeomorph.univUnitBall (0 : ℂ)) = x
    rw [halfCircle, Real.arctan_zero, Circle.exp_zero, mul_one,
      OpenPartialHomeomorph.univUnitBall_apply_zero, solidTorus_phase hx']
  · set d := (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℂ ℂ) q.2 with hdq
    have hp := inv_pos.2 (sqrt_one_add_pos d)
    have h1 : sphereCoordinates.z i (solidTorus i (v * halfCircle q.1, d)) =
        ((√(1 + ‖d‖ ^ 2))⁻¹ : ℝ) * d := coord_solidTorus i _
    have h2 : sphereCoordinates.z (!i) (solidTorus i (v * halfCircle q.1, d)) =
        ((√(1 + ‖d‖ ^ 2))⁻¹ : ℝ) * (v * halfCircle q.1 : Circle) := coord_not_solidTorus i _
    refine ⟨⟨(√(1 + ‖d‖ ^ 2))⁻¹ * (√(1 + ‖q.2‖ ^ 2))⁻¹,
      mul_pos hp (inv_pos.2 (sqrt_one_add_pos _)), ?_⟩, ?_, ?_⟩
    · rw [h1, hdq, hd', Complex.ofReal_mul, mul_assoc]
    · rw [h1, h2, norm_mul, norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hp]
      exact mul_lt_mul_of_pos_left (hd1 q.2) hp
    · rw [h2, phase_ofReal_mul hp, phase_coe]
      intro h
      refine halfCircle_ne_neg_one q.1 (mul_left_cancel (a := v) ?_)
      rw [h, mul_neg_one]
      rfl

end InstantonFloer.HopfSingular
