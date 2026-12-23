/-
A bigon whose two corners have different angles: the image of the bigon between the real axis
and the punctured unit circle under a shear of the plane.
-/
import Canon.Lemmas.HeegaardFloer.CapCount
import Canon.Lemmas.HeegaardFloer.ComplexTransport

/-!
# The sheared bigon

The shear `T (x + i y) = x + i (y + x² / 2)` is a diffeomorphism of the plane, with inverse
`x + i y ↦ x + i (y - x² / 2)`.  It carries the real axis to the parabola `y = x² / 2`, the unit
circle without `-i` to a curve through `-1 + i/2` and `1 + i/2`, and the half disc above the
axis to a bigon whose two corners have the angles `3π / 4` and `π / 4`
(`HeegaardFloer.ShearedBigon.isCornerAngle_cornerLeft_iff`,
`HeegaardFloer.ShearedBigon.isCornerAngle_cornerRight_iff`).

* The Maslov index of a Whitney disk from `x` to `y` between the two sheared curves is half the
  difference of the abscissas of `y` and `x`
  (`HeegaardFloer.ShearedBigon.hasMaslovIndex_sheared_iff`).  It is computed in the sheared
  picture: from the left corner to the right one the tangent line of the parabola turns by `π`,
  that of the sheared circle by `2π`, and the corner term `2 (Θ_y - Θ_x)` is `-π`.
* The shear carries the complex structure of the plane to the almost complex structure
  `HeegaardFloer.ShearedBigon.shearedStructure`
  (`HeegaardFloer.ShearedBigon.intertwines_shearDiffeo`), the classes of Whitney disks of the
  bigon to those of the sheared bigon (`HeegaardFloer.ShearedBigon.shearClassEquiv`) and the
  holomorphic disks to the holomorphic disks, so that the counts of disks of Maslov index one
  agree (`HeegaardFloer.ShearedBigon.diskCount_shear`, by
  `HeegaardFloer.PlaneModel.diskCount_comp`).
* Without basepoints, the hat homology of the sheared bigon is that of the bigon
  (`HeegaardFloer.ShearedBigon.nonempty_hatFloerHomology_sheared_equiv`).
-/

open scoped Manifold ContDiff Real

open Complex Metric

namespace HeegaardFloer

namespace ShearedBigon

/-! ### The shear -/

/-- The shear `x + i y ↦ x + i (y + c x² / 2)` of the plane. -/
noncomputable def shearBy (c : ℝ) (w : ℂ) : ℂ :=
  w + (c * w.re ^ 2 / 2) • I

/-- The shear keeps the real part. -/
@[simp]
theorem shearBy_re (c : ℝ) (w : ℂ) : (shearBy c w).re = w.re := by
  simp only [shearBy, add_re, smul_re, I_re, smul_zero, add_zero]

/-- The shear adds `c x² / 2` to the imaginary part. -/
@[simp]
theorem shearBy_im (c : ℝ) (w : ℂ) : (shearBy c w).im = w.im + c * w.re ^ 2 / 2 := by
  simp only [shearBy, add_im, smul_im, I_im, smul_eq_mul, mul_one]

/-- The shear is smooth. -/
theorem contDiff_shearBy (c : ℝ) : ContDiff ℝ ∞ (shearBy c) := by
  unfold shearBy
  exact contDiff_id.add
    (((contDiff_const.mul (reCLM.contDiff.pow 2)).div_const 2).smul contDiff_const)

/-- The derivative of the shear at `p`: the linear map `v ↦ v + c (Re p) (Re v) i`. -/
noncomputable def shearDeriv (c : ℝ) (p : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.id ℝ ℂ + ((c * p.re) • reCLM).smulRight I

/-- The derivative of the shear at `p` sends `v` to `v + c (Re p) (Re v) i`. -/
@[simp]
theorem shearDeriv_apply (c : ℝ) (p v : ℂ) :
    shearDeriv c p v = v + (c * p.re * v.re) • I := by
  simp [shearDeriv]

/-- The shear has the derivative `shearDeriv c p` at `p`. -/
theorem hasFDerivAt_shearBy (c : ℝ) (p : ℂ) : HasFDerivAt (shearBy c) (shearDeriv c p) p := by
  have h0 : HasFDerivAt (fun w : ℂ => w.re) reCLM p := reCLM.hasFDerivAt
  have h1 := (h0.mul h0).const_mul (c / 2 : ℝ)
  have h2 := (hasFDerivAt_id p).add (h1.smul_const I)
  refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
  · ext v
    simp [shearDeriv]
    ring
  · simp only [shearBy, Pi.mul_apply]
    congr 2
    ring

/-- The shear carries tangent vectors of a subset to tangent vectors of a subset that contains
its image, by its derivative. -/
theorem isTangentVector_shearBy (c : ℝ) {A A' : Set ℂ} (hA : ∀ w ∈ A, shearBy c w ∈ A') {p τ : ℂ}
    (h : IsTangentVector A p τ) : IsTangentVector A' (shearBy c p) (shearDeriv c p τ) := by
  rw [PlaneModel.isTangentVector_plane_iff] at h ⊢
  obtain ⟨γ, h0, hγ, hc, hd⟩ := h
  refine ⟨fun t => shearBy c (γ t), congrArg (shearBy c) h0, fun t => hA _ (hγ t), ?_, ?_⟩
  · exact ((contDiff_shearBy c).continuous.continuousAt).comp hc
  · have := (hasFDerivAt_shearBy c (γ 0)).comp_hasDerivAt 0 hd
    rwa [h0] at this

/-- The shear with coefficient `-1` undoes the shear with coefficient `1`. -/
@[simp]
theorem shearBy_neg_one_shearBy_one (w : ℂ) : shearBy (-1) (shearBy 1 w) = w := by
  apply Complex.ext <;> simp
  ring

/-- The shear with coefficient `1` undoes the shear with coefficient `-1`. -/
@[simp]
theorem shearBy_one_shearBy_neg_one (w : ℂ) : shearBy 1 (shearBy (-1) w) = w := by
  apply Complex.ext <;> simp
  ring

/-- The shear fixes the point `-i`. -/
@[simp]
theorem shearBy_neg_I (c : ℝ) : shearBy c (-I) = -I := by
  apply Complex.ext <;> simp

/-- The derivative of the shear is linear over the real numbers. -/
theorem shearDeriv_real_mul (c : ℝ) (p : ℂ) (r : ℝ) (z : ℂ) :
    shearDeriv c p ((r : ℂ) * z) = (r : ℂ) * shearDeriv c p z := by
  apply Complex.ext <;> simp
  ring

/-- The derivatives of the two shears at matching points undo each other. -/
theorem shearDeriv_one_shearDeriv_neg_one {p w : ℂ} (h : p.re = w.re) (z : ℂ) :
    shearDeriv 1 p (shearDeriv (-1) w z) = z := by
  apply Complex.ext <;> simp [h]

/-- The derivatives of the two shears at matching points undo each other, in the other
order. -/
theorem shearDeriv_neg_one_shearDeriv_one {p w : ℂ} (h : p.re = w.re) (z : ℂ) :
    shearDeriv (-1) w (shearDeriv 1 p z) = z := by
  apply Complex.ext <;> simp [h]

/-! ### The sheared curves -/

/-- The parabola `y = x² / 2`, the image of the real axis under the shear. -/
abbrev parabola : Set ℂ := {w : ℂ | w.im = w.re ^ 2 / 2}

/-- The image of the unit circle without the point `-i` under the shear. -/
abbrev shearedCircle : Set ℂ := {w : ℂ | w.re ^ 2 + (w.im - w.re ^ 2 / 2) ^ 2 = 1 ∧ w ≠ -I}

/-- A point lies on the parabola exactly when the inverse shear sends it to the real axis. -/
theorem mem_parabola_iff (w : ℂ) : w ∈ parabola ↔ shearBy (-1) w ∈ {w : ℂ | w.im = 0} := by
  simp only [Set.mem_ofPred_eq, shearBy_im]
  constructor <;> intro h <;> linarith

/-- A point lies on the sheared circle exactly when the inverse shear sends it to the unit
circle without `-i`. -/
theorem mem_shearedCircle_iff (w : ℂ) :
    w ∈ shearedCircle ↔ shearBy (-1) w ∈ {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} := by
  have h1 : ‖shearBy (-1) w‖ = 1 ↔ w.re ^ 2 + (w.im - w.re ^ 2 / 2) ^ 2 = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, normSq_apply, shearBy_re,
      shearBy_im]
    constructor <;> intro h <;> nlinarith
  have h2 : shearBy (-1) w = -I ↔ w = -I := by
    constructor
    · intro h
      have := congrArg (shearBy 1) h
      rwa [shearBy_one_shearBy_neg_one, shearBy_neg_I] at this
    · rintro rfl
      exact shearBy_neg_I _
  simp only [Set.mem_ofPred_eq, h1, Ne, h2]

/-- The tangent vectors of the image of a subset under the shear are the images of its tangent
vectors under the derivative of the shear. -/
theorem isTangentVector_iff_shearBy {A A' : Set ℂ} (hA : ∀ w, w ∈ A' ↔ shearBy (-1) w ∈ A)
    (w τ : ℂ) :
    IsTangentVector A' w τ ↔ IsTangentVector A (shearBy (-1) w) (shearDeriv (-1) w τ) := by
  constructor
  · exact isTangentVector_shearBy (-1) fun z hz => (hA z).1 hz
  · intro h
    have h1 := isTangentVector_shearBy 1 (A' := A')
      (fun z hz => (hA _).2 (by rwa [shearBy_neg_one_shearBy_one])) h
    rwa [shearBy_one_shearBy_neg_one,
      shearDeriv_one_shearDeriv_neg_one (shearBy_re _ _)] at h1

/-- The tangent vectors of the parabola at the point of abscissa `x` are the real multiples of
`1 + x i`. -/
theorem isTangentVector_parabola_iff {w : ℂ} (hw : w ∈ parabola) (τ : ℂ) :
    IsTangentVector parabola w τ ↔ ∃ r : ℝ, τ = r * (1 + w.re * I) := by
  rw [isTangentVector_iff_shearBy mem_parabola_iff,
    PlaneModel.isTangentVector_real_iff_exists ((mem_parabola_iff w).1 hw)]
  constructor
  · rintro ⟨r, hr⟩
    have h1 := congrArg Complex.re hr
    have h2 := congrArg Complex.im hr
    simp at h1 h2
    refine ⟨r, Complex.ext (by simp [h1]) ?_⟩
    simp
    rw [h1] at h2
    linarith
  · rintro ⟨r, rfl⟩
    refine ⟨r, ?_⟩
    apply Complex.ext <;> simp
    ring

/-- The image of the tangent vector `i p` of the unit circle at `p` under the derivative of the
shear. -/
noncomputable def circleTangent (p : ℂ) : ℂ :=
  shearDeriv 1 p (I * p)

/-- The tangent vectors of the sheared circle at the image of `p` are the real multiples of the
image of the tangent vector `i p` of the circle. -/
theorem isTangentVector_shearedCircle_iff {w : ℂ} (hw : w ∈ shearedCircle) (τ : ℂ) :
    IsTangentVector shearedCircle w τ ↔ ∃ r : ℝ, τ = r * circleTangent (shearBy (-1) w) := by
  rw [isTangentVector_iff_shearBy mem_shearedCircle_iff,
    PlaneModel.isTangentVector_puncturedCircle_iff ((mem_shearedCircle_iff w).1 hw)]
  have hre : (shearBy (-1) w).re = w.re := shearBy_re _ _
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have := congrArg (shearDeriv 1 (shearBy (-1) w)) hr
    rwa [shearDeriv_one_shearDeriv_neg_one hre, shearDeriv_real_mul] at this
  · rintro ⟨r, rfl⟩
    refine ⟨r, ?_⟩
    rw [shearDeriv_real_mul, circleTangent, shearDeriv_neg_one_shearDeriv_one hre]

/-! ### The turning of the tangent lines -/

/-- A complex number other than zero, divided by its norm and squared, is `exp (2 i arg z)`. -/
theorem div_norm_sq {z : ℂ} (hz : z ≠ 0) :
    (z / ‖z‖) ^ 2 = Complex.exp (((2 * arg z : ℝ) : ℂ) * I) := by
  have hn : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
  have h1 : z / ‖z‖ = Complex.exp (arg z * I) := by
    rw [div_eq_iff hn, mul_comm]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm
  rw [h1, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The same for a product: the squares of the two unit vectors multiply. -/
theorem mul_div_norm_sq {z₁ z₂ : ℂ} (h₁ : z₁ ≠ 0) (h₂ : z₂ ≠ 0) :
    (z₁ * z₂ / ‖z₁ * z₂‖) ^ 2 = Complex.exp (((2 * arg z₁ + 2 * arg z₂ : ℝ) : ℂ) * I) := by
  have e : z₁ * z₂ / ‖z₁ * z₂‖ = z₁ / ‖z₁‖ * (z₂ / ‖z₂‖) := by
    rw [norm_mul]
    push_cast
    rw [mul_div_mul_comm]
  rw [e, mul_pow, div_norm_sq h₁, div_norm_sq h₂, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Twice the argument of the tangent vector `1 + x i` of the parabola at the point of
abscissa `x`. -/
noncomputable def parabolaAngle (w : ℂ) : ℝ :=
  2 * arg (1 + w.re * I)

/-- The tangent vector `1 + x i` of the parabola lies in the plane slit along the negative real
axis. -/
theorem one_add_re_mul_I_mem_slitPlane (w : ℂ) : 1 + (w.re : ℂ) * I ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  left
  simp

/-- The tangent vector `1 + x i` of the parabola is not zero. -/
theorem one_add_re_mul_I_ne_zero (w : ℂ) : 1 + (w.re : ℂ) * I ≠ 0 :=
  slitPlane_ne_zero (one_add_re_mul_I_mem_slitPlane w)

/-- The angle of the tangent line of the parabola is continuous. -/
theorem continuous_parabolaAngle : Continuous parabolaAngle := by
  unfold parabolaAngle
  refine continuous_const.mul (continuous_iff_continuousAt.2 fun w => ?_)
  exact ContinuousAt.comp (g := arg) (f := fun w : ℂ => 1 + (w.re : ℂ) * I)
    (continuousAt_arg (one_add_re_mul_I_mem_slitPlane w)) (by fun_prop)

/-- The factor by which the tangent vector of the sheared circle at the image of a point `p` of
the unit circle differs from the tangent vector `i p` of the circle. -/
noncomputable def circleFactor (p : ℂ) : ℂ :=
  1 - ((p.re * p.im : ℝ) : ℂ) * (starRingEnd ℂ) p

/-- The tangent vector of the sheared circle at the image of a point `p` of the unit circle is
`i p` times the factor `circleFactor p`. -/
theorem circleTangent_eq {p : ℂ} (hp : ‖p‖ = 1) : circleTangent p = I * p * circleFactor p := by
  have h : p.re * p.re + p.im * p.im = 1 := by
    have := Complex.sq_norm p
    rw [hp, normSq_apply] at this
    linarith
  apply Complex.ext
  · simp [circleTangent, circleFactor]
    ring
  · simp [circleTangent, circleFactor]
    linear_combination (p.re * p.im) * h

/-- On the unit circle the factor has positive real part. -/
theorem circleFactor_re_pos {p : ℂ} (hp : ‖p‖ = 1) : 0 < (circleFactor p).re := by
  have h : p.re * p.re + p.im * p.im = 1 := by
    have := Complex.sq_norm p
    rw [hp, normSq_apply] at this
    linarith
  simp only [circleFactor, sub_re, one_re, mul_re, ofReal_re, conj_re, ofReal_im, conj_im,
    zero_mul, sub_zero]
  by_cases him : 0 < p.im
  · nlinarith [sq_nonneg p.re, sq_nonneg p.im, sq_nonneg (p.im - 1)]
  · nlinarith [sq_nonneg p.re, sq_nonneg p.im]

/-- On the unit circle the factor lies in the plane slit along the negative real axis. -/
theorem circleFactor_mem_slitPlane {p : ℂ} (hp : ‖p‖ = 1) : circleFactor p ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inl (circleFactor_re_pos hp))

/-- Twice the argument of the tangent vector of the sheared circle at the point `w`, counted
along the curve from the image of the point `-i`. -/
noncomputable def circleAngle (w : ℂ) : ℝ :=
  2 * arg (-I * shearBy (-1) w) + 2 * arg (circleFactor (shearBy (-1) w))

/-- The square of the unit tangent vector of the sheared circle at the image of a point `p` of
the punctured unit circle is `exp (i θ)` for `θ` twice the sum of the arguments of `-i p` and of
the factor at `p`. -/
theorem circleTangent_div_norm_sq {p : ℂ} (hp : p ∈ {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) :
    (circleTangent p / ‖circleTangent p‖) ^ 2 =
      Complex.exp (((2 * arg (-I * p) + 2 * arg (circleFactor p) : ℝ) : ℂ) * I) := by
  have h1 : -I * p ≠ 0 := slitPlane_ne_zero (PlaneModel.neg_I_mul_mem_slitPlane hp)
  have h2 : circleFactor p ≠ 0 := slitPlane_ne_zero (circleFactor_mem_slitPlane hp.1)
  rw [← mul_div_norm_sq h1 h2, circleTangent_eq hp.1]
  have e : I * p * circleFactor p = -(-I * p * circleFactor p) := by ring
  rw [e, norm_neg, neg_div, neg_sq]

open PlaneModel ModelDisk ModuliTransport

/-! ### The two corners -/

/-- The argument of a complex number of positive real part is the arctangent of its slope. -/
theorem arg_eq_arctan {z : ℂ} (hz : 0 < z.re) : arg z = Real.arctan (z.im / z.re) := by
  have h := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hz))
  rw [← tan_arg, Real.arctan_tan h.1 h.2]

/-- The left corner of the sheared bigon, the image of `-1`. -/
noncomputable abbrev cornerLeft : ℂ := -1 + I / 2

/-- The right corner of the sheared bigon, the image of `1`. -/
noncomputable abbrev cornerRight : ℂ := 1 + I / 2

/-- The shear sends `-1` to the left corner. -/
theorem shearBy_one_neg_one : shearBy 1 (-1) = cornerLeft := by
  apply Complex.ext <;> simp

/-- The shear sends `1` to the right corner. -/
theorem shearBy_one_one : shearBy 1 1 = cornerRight := by
  apply Complex.ext <;> simp

/-- The inverse shear sends the left corner to `-1`. -/
theorem shearBy_neg_one_cornerLeft : shearBy (-1) cornerLeft = -1 := by
  rw [← shearBy_one_neg_one, shearBy_neg_one_shearBy_one]

/-- The inverse shear sends the right corner to `1`. -/
theorem shearBy_neg_one_cornerRight : shearBy (-1) cornerRight = 1 := by
  rw [← shearBy_one_one, shearBy_neg_one_shearBy_one]

/-- The parabola and the sheared circle meet in the two corners. -/
theorem mem_parabola_inter_shearedCircle_iff (w : ℂ) :
    w ∈ parabola ∧ w ∈ shearedCircle ↔ w = cornerLeft ∨ w = cornerRight := by
  constructor
  · rintro ⟨h1, h2, -⟩
    simp only [Set.mem_ofPred_eq] at h1 h2
    have h3 : (w.re + 1) * (w.re - 1) = 0 := by
      rw [h1] at h2
      nlinarith
    rcases mul_eq_zero.1 h3 with h | h
    · left
      have hre : w.re = -1 := by linarith
      apply Complex.ext
      · simp [hre]
      · rw [h1, hre]
        simp
    · right
      have hre : w.re = 1 := by linarith
      apply Complex.ext
      · simp [hre]
      · rw [h1, hre]
        simp
  · rintro (rfl | rfl)
    · refine ⟨by simp, by simp, fun h => ?_⟩
      have := congrArg Complex.re h
      simp at this
    · refine ⟨by simp, by simp, fun h => ?_⟩
      have := congrArg Complex.re h
      simp at this

/-- The angle of the tangent line of the parabola at the point of abscissa `x` is twice the
arctangent of `x`. -/
theorem parabolaAngle_eq (w : ℂ) : parabolaAngle w = 2 * Real.arctan w.re := by
  rw [parabolaAngle, arg_eq_arctan (by simp)]
  simp

/-- At the left corner the angle of the tangent line of the parabola is `-π / 2`. -/
theorem parabolaAngle_cornerLeft : parabolaAngle cornerLeft = -(π / 2) := by
  rw [parabolaAngle_eq]
  have : cornerLeft.re = -1 := by simp
  rw [this, Real.arctan_neg, Real.arctan_one]
  ring

/-- At the right corner the angle of the tangent line of the parabola is `π / 2`. -/
theorem parabolaAngle_cornerRight : parabolaAngle cornerRight = π / 2 := by
  rw [parabolaAngle_eq]
  have : cornerRight.re = 1 := by simp
  rw [this, Real.arctan_one]
  ring

/-- At a real point the factor is `1`. -/
theorem circleFactor_of_im_eq_zero {p : ℂ} (hp : p.im = 0) : circleFactor p = 1 := by
  simp [circleFactor, hp]

/-- At the left corner the angle of the tangent line of the sheared circle is `π`. -/
theorem circleAngle_cornerLeft : circleAngle cornerLeft = π := by
  rw [circleAngle, shearBy_neg_one_cornerLeft, circleFactor_of_im_eq_zero (by simp)]
  have : -I * (-1 : ℂ) = I := by ring
  rw [this, arg_I, arg_one]
  ring

/-- At the right corner the angle of the tangent line of the sheared circle is `-π`. -/
theorem circleAngle_cornerRight : circleAngle cornerRight = -π := by
  rw [circleAngle, shearBy_neg_one_cornerRight, circleFactor_of_im_eq_zero (by simp), mul_one,
    arg_neg_I, arg_one]
  ring


/-- The quotient of `i` by `1 + i` is `(1 + i) / 2`. -/
theorem I_div_one_add_I : I / (1 + I) = ((1 / 2 : ℝ) : ℂ) * (1 + I) := by
  have h : (1 : ℂ) + I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  rw [div_eq_iff h]
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- The quotient of `-i` by `1 - i` is `(1 - i) / 2`. -/
theorem neg_I_div_one_sub_I : -I / (1 - I) = ((1 / 2 : ℝ) : ℂ) * (1 - I) := by
  have h : (1 : ℂ) - I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  rw [div_eq_iff h]
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- The angle from the line of `1 + i` to the line of `i` is `π / 4`. -/
theorem lineAngle_one_add_I_I : lineAngle (1 + I) I = π / 4 := by
  rw [lineAngle, I_div_one_add_I, if_pos (by simp), arg_real_mul _ (by norm_num),
    arg_eq_arctan (by simp)]
  simp [Real.arctan_one]

/-- The angle from the line of `1 - i` to the line of `-i` is `3π / 4`. -/
theorem lineAngle_one_sub_I_neg_I : lineAngle (1 - I) (-I) = 3 * π / 4 := by
  rw [lineAngle, neg_I_div_one_sub_I, if_neg (by simp),
    arg_neg_eq_arg_add_pi_of_im_neg (by simp), arg_real_mul _ (by norm_num),
    arg_eq_arctan (by simp)]
  simp [Real.arctan_neg, Real.arctan_one]
  ring

/-- At the right corner the angle from the parabola to the sheared circle is `π / 4`. -/
theorem isCornerAngle_cornerRight_iff {Θ : ℝ} :
    IsCornerAngle (fun p : Fin 1 → ℂ => p) (fun _ => parabola) (fun _ => shearedCircle)
      (fun _ => cornerRight) Θ ↔ Θ = π / 4 := by
  have hmem := (mem_parabola_inter_shearedCircle_iff cornerRight).2 (Or.inr rfl)
  rw [isCornerAngle_iff_of (x := fun _ => cornerRight) (va := 1 + I) (vb := I) hmem.1
    (fun τ => by
      have := isTangentVector_parabola_iff hmem.1 τ
      simpa using this)
    (fun τ => by
      have := isTangentVector_shearedCircle_iff hmem.2 τ
      rw [shearBy_neg_one_cornerRight] at this
      simpa [circleTangent] using this)
    (by rw [I_div_one_add_I]; simp), lineAngle_one_add_I_I]

/-- At the left corner the angle from the parabola to the sheared circle is `3π / 4`. -/
theorem isCornerAngle_cornerLeft_iff {Θ : ℝ} :
    IsCornerAngle (fun p : Fin 1 → ℂ => p) (fun _ => parabola) (fun _ => shearedCircle)
      (fun _ => cornerLeft) Θ ↔ Θ = 3 * π / 4 := by
  have hmem := (mem_parabola_inter_shearedCircle_iff cornerLeft).2 (Or.inl rfl)
  have e1 : (1 : ℂ) + ((cornerLeft.re : ℝ) : ℂ) * I = 1 - I := by
    simp
    ring
  have e2 : circleTangent (-1) = -I := by
    simp [circleTangent]
  rw [isCornerAngle_iff_of (x := fun _ => cornerLeft) (va := 1 - I) (vb := -I) hmem.1
    (fun τ => by
      have := isTangentVector_parabola_iff hmem.1 τ
      rwa [e1] at this)
    (fun τ => by
      have := isTangentVector_shearedCircle_iff hmem.2 τ
      rwa [shearBy_neg_one_cornerLeft, e2] at this)
    (by rw [neg_I_div_one_sub_I]; simp), lineAngle_one_sub_I_neg_I]

/-- At a corner of abscissa `±1` the angle from the parabola to the sheared circle is
`π / 2 ∓ π / 4`. -/
theorem isCornerAngle_sheared_iff {x : ℂ} (hx : x = cornerLeft ∨ x = cornerRight) {Θ : ℝ} :
    IsCornerAngle (fun p : Fin 1 → ℂ => p) (fun _ => parabola) (fun _ => shearedCircle)
      (fun _ => x) Θ ↔ Θ = π / 2 - π / 4 * x.re := by
  rcases hx with rfl | rfl
  · rw [isCornerAngle_cornerLeft_iff]
    have : cornerLeft.re = -1 := by simp
    rw [this]
    constructor <;> intro h <;> linarith
  · rw [isCornerAngle_cornerRight_iff]
    have : cornerRight.re = 1 := by simp
    rw [this]
    constructor <;> intro h <;> linarith

/-- At a corner of abscissa `±1` the angle of the tangent line of the parabola is `±π / 2`. -/
theorem parabolaAngle_of_corner {x : ℂ} (hx : x = cornerLeft ∨ x = cornerRight) :
    parabolaAngle x = π / 2 * x.re := by
  rcases hx with rfl | rfl
  · rw [parabolaAngle_cornerLeft]
    simp
  · rw [parabolaAngle_cornerRight]
    simp

/-- At a corner of abscissa `±1` the angle of the tangent line of the sheared circle is `∓π`. -/
theorem circleAngle_of_corner {x : ℂ} (hx : x = cornerLeft ∨ x = cornerRight) :
    circleAngle x = -(π * x.re) := by
  rcases hx with rfl | rfl
  · rw [circleAngle_cornerLeft]
    simp
  · rw [circleAngle_cornerRight]
    simp

/-! ### The Maslov index of the disks of the sheared bigon -/

/-- The angle of the tangent line of the sheared circle is continuous at the points of the
curve. -/
theorem continuousAt_circleAngle {w : ℂ} (hw : w ∈ shearedCircle) :
    ContinuousAt circleAngle w := by
  have hp := (mem_shearedCircle_iff w).1 hw
  have hs : Continuous (shearBy (-1)) := (contDiff_shearBy (-1)).continuous
  have hc : Continuous circleFactor := by
    unfold circleFactor
    fun_prop
  unfold circleAngle
  refine ContinuousAt.add (continuousAt_const.mul ?_) (continuousAt_const.mul ?_)
  · exact ContinuousAt.comp (g := arg) (f := fun w => -I * shearBy (-1) w)
      (continuousAt_arg (neg_I_mul_mem_slitPlane hp)) (continuous_const.mul hs).continuousAt
  · exact ContinuousAt.comp (g := arg) (f := fun w => circleFactor (shearBy (-1) w))
      (continuousAt_arg (circleFactor_mem_slitPlane hp.1)) (hc.comp hs).continuousAt

/-- The real multiples of a vector other than zero are the real multiples of its unit
vector. -/
theorem exists_real_mul_div_norm_iff {v τ : ℂ} (hv : v ≠ 0) :
    (∃ r : ℝ, τ = r * (v / ‖v‖)) ↔ ∃ r : ℝ, τ = r * v := by
  have hn : ((‖v‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hv
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r / ‖v‖, by push_cast; ring⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r * ‖v‖, by push_cast; field_simp⟩

/-- The tangent vector of the sheared circle is not zero. -/
theorem circleTangent_ne_zero {p : ℂ} (hp : p ∈ {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) :
    circleTangent p ≠ 0 := by
  rw [circleTangent_eq hp.1]
  have h0 : p ≠ 0 := by
    intro h
    have := hp.1
    rw [h, norm_zero] at this
    exact zero_ne_one this
  exact mul_ne_zero (mul_ne_zero I_ne_zero h0) (slitPlane_ne_zero (circleFactor_mem_slitPlane hp.1))

/-- The Maslov index of every Whitney disk from `x` to `y` between the parabola and the sheared
circle: the disk has Maslov index `μ` exactly when `2 μ` is the difference of the abscissas of
`y` and `x`.  Along the parabola the tangent line turns by a quarter turn between the corners,
along the sheared circle by a half turn, and the two corners, of angles `3π / 4` and `π / 4`,
take a quarter turn back. -/
theorem hasMaslovIndex_sheared_iff {x y : ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyDisk parabola shearedCircle x y u) {μ : ℤ} :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => parabola) (fun _ => shearedCircle)
        (fun _ => x) (fun _ => y) (planeDisk u) μ ↔ 2 * (μ : ℝ) = y.re - x.re := by
  have hmI : (-I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hI : (I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hxc : x = cornerLeft ∨ x = cornerRight := by
    rw [← mem_parabola_inter_shearedCircle_iff, ← hu.1 ⟨-I, hmI⟩ rfl]
    exact ⟨hu.2.2.1 ⟨-I, hmI⟩ (by simp) (by simp), hu.2.2.2 ⟨-I, hmI⟩ (by simp) (by simp)⟩
  have hyc : y = cornerLeft ∨ y = cornerRight := by
    rw [← mem_parabola_inter_shearedCircle_iff, ← hu.2.1 ⟨I, hI⟩ rfl]
    exact ⟨hu.2.2.1 ⟨I, hI⟩ (by simp) (by simp), hu.2.2.2 ⟨I, hI⟩ (by simp) (by simp)⟩
  have hmemα : ∀ t ∈ Set.Icc (-(π / 2)) (π / 2), u (circlePt t) ∈ parabola := fun t ht =>
    hu.2.2.1 (circlePt t) (norm_circlePt t) (by rw [re_circlePt]; exact cos_nonneg_of_mem ht)
  have hmemβ : ∀ t ∈ Set.Icc (π / 2) (3 * π / 2), u (circlePt t) ∈ shearedCircle := fun t ht =>
    hu.2.2.2 (circlePt t) (norm_circlePt t) (by rw [re_circlePt]; exact cos_nonpos_of_mem ht)
  have hcu : Continuous fun t => u (circlePt t) := u.continuous.comp continuous_circlePt
  have hgα : ContinuousOn (fun t => parabolaAngle (u (circlePt t)))
      (Set.Icc (-(π / 2)) (π / 2)) := (continuous_parabolaAngle.comp hcu).continuousOn
  have hgβ : ContinuousOn (fun t => circleAngle (u (circlePt t)))
      (Set.Icc (π / 2) (3 * π / 2)) := fun t ht =>
    (ContinuousAt.comp (g := circleAngle) (f := fun t => u (circlePt t))
      (continuousAt_circleAngle (hmemβ t ht)) hcu.continuousAt).continuousWithinAt
  have hvα : ∀ w : ℂ, ((1 + (w.re : ℂ) * I) / ‖1 + (w.re : ℂ) * I‖) ^ 2 =
      Complex.exp ((parabolaAngle w : ℂ) * I) := fun w =>
    div_norm_sq (one_add_re_mul_I_ne_zero w)
  have hvβ : ∀ w ∈ shearedCircle,
      (circleTangent (shearBy (-1) w) / ‖circleTangent (shearBy (-1) w)‖) ^ 2 =
        Complex.exp ((circleAngle w : ℂ) * I) := fun w hw =>
    circleTangent_div_norm_sq ((mem_shearedCircle_iff w).1 hw)
  have hval : (parabolaAngle y - parabolaAngle x) + (circleAngle x - circleAngle y) +
      2 * ((π / 2 - π / 4 * y.re) - (π / 2 - π / 4 * x.re)) = π * (y.re - x.re) := by
    rw [parabolaAngle_of_corner hxc, parabolaAngle_of_corner hyc, circleAngle_of_corner hxc,
      circleAngle_of_corner hyc]
    ring
  have hends : u (circlePt (π / 2)) = y ∧ u (circlePt (-(π / 2))) = x ∧
      u (circlePt (3 * π / 2)) = x :=
    ⟨hu.2.1 _ coe_circlePt_pi_div_two, hu.1 _ coe_circlePt_neg_pi_div_two,
      hu.1 _ coe_circlePt_three_pi_div_two⟩
  constructor
  · intro h
    have key := two_pi_mul_eq_of_hasMaslovIndex h
      (vα := fun t => (1 + ((u (circlePt t)).re : ℂ) * I) / ‖1 + ((u (circlePt t)).re : ℂ) * I‖)
      (vβ := fun t => circleTangent (shearBy (-1) (u (circlePt t))) /
        ‖circleTangent (shearBy (-1) (u (circlePt t)))‖)
      (gα := fun t => parabolaAngle (u (circlePt t)))
      (gβ := fun t => circleAngle (u (circlePt t)))
      (Θx := π / 2 - π / 4 * x.re) (Θy := π / 2 - π / 4 * y.re) hgα hgβ
      (fun t ht => ⟨fun τ hτ => (exists_real_mul_div_norm_iff (one_add_re_mul_I_ne_zero _)).2
        ((isTangentVector_parabola_iff (hmemα t ht) τ).1 hτ), hvα _⟩)
      (fun t ht => ⟨fun τ hτ => (exists_real_mul_div_norm_iff
        (circleTangent_ne_zero ((mem_shearedCircle_iff _).1 (hmemβ t ht)))).2
        ((isTangentVector_shearedCircle_iff (hmemβ t ht) τ).1 hτ), hvβ _ (hmemβ t ht)⟩)
      (fun Θ hΘ => (isCornerAngle_sheared_iff hxc).1 hΘ)
      (fun Θ hΘ => (isCornerAngle_sheared_iff hyc).1 hΘ)
    simp only [hends.1, hends.2.1, hends.2.2] at key
    rw [hval] at key
    have h3 : π * (2 * (μ : ℝ) - (y.re - x.re)) = 0 := by linarith
    have h4 := (mul_eq_zero.1 h3).resolve_left Real.pi_ne_zero
    linarith
  · intro h
    refine hasMaslovIndex_of
      (vα := fun t => (1 + ((u (circlePt t)).re : ℂ) * I) / ‖1 + ((u (circlePt t)).re : ℂ) * I‖)
      (vβ := fun t => circleTangent (shearBy (-1) (u (circlePt t))) /
        ‖circleTangent (shearBy (-1) (u (circlePt t)))‖)
      (gα := fun t => parabolaAngle (u (circlePt t)))
      (gβ := fun t => circleAngle (u (circlePt t)))
      (Θx := π / 2 - π / 4 * x.re) (Θy := π / 2 - π / 4 * y.re) hgα hgβ
      (fun t ht => ⟨hmemα t ht, (isTangentVector_parabola_iff (hmemα t ht) _).2
        ((exists_real_mul_div_norm_iff (one_add_re_mul_I_ne_zero _)).1 ⟨1, by simp⟩), hvα _⟩)
      (fun t ht => ⟨hmemβ t ht, (isTangentVector_shearedCircle_iff (hmemβ t ht) _).2
        ((exists_real_mul_div_norm_iff
          (circleTangent_ne_zero ((mem_shearedCircle_iff _).1 (hmemβ t ht)))).1 ⟨1, by simp⟩),
        hvβ _ (hmemβ t ht)⟩)
      ((isCornerAngle_sheared_iff hxc).2 rfl) ((isCornerAngle_sheared_iff hyc).2 rfl) ?_
    simp only [hends.1, hends.2.1, hends.2.2]
    rw [hval]
    linear_combination π * h

/-- In the model, the Maslov index of every Whitney disk from `x` to `y` between the parabola
and the sheared circle: `2 μ` is the difference of the abscissas of `y` and `x`. -/
theorem hasMaslovIndex_sheared_iff_of_isWhitneyDisk {x y : Fin 1 → ℂ}
    {U : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    (hU : IsWhitneyDisk (torus.model (fun p : Fin 1 → ℂ => p) (fun _ => parabola))
      (torus.model (fun p : Fin 1 → ℂ => p) (fun _ => shearedCircle)) x y U) {μ : ℤ} :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => parabola) (fun _ => shearedCircle) x y U
        μ ↔ 2 * (μ : ℝ) = (y 0).re - (x 0).re := by
  have hx : x = fun _ => x 0 := funext fun k => by rw [Subsingleton.elim k 0]
  have hy : y = fun _ => y 0 := funext fun k => by rw [Subsingleton.elim k 0]
  rw [← planeDisk_eval U] at hU ⊢
  rw [hx, hy]
  exact hasMaslovIndex_sheared_iff (isWhitneyDisk_planeDisk_iff.1 hU)

/-! ### The shear of the model and the sheared complex structure -/

/-- The shear, as a diffeomorphism of the model `ℂ^1` of the first symmetric product of the
plane. -/
noncomputable def shearDiffeo :
    (Fin 1 → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin 1 → ℂ), 𝓘(ℝ, Fin 1 → ℂ)⟯ (Fin 1 → ℂ) where
  toFun p := fun _ => shearBy 1 (p 0)
  invFun p := fun _ => shearBy (-1) (p 0)
  left_inv p := funext fun k => by
    rw [Subsingleton.elim k 0]
    exact shearBy_neg_one_shearBy_one (p 0)
  right_inv p := funext fun k => by
    rw [Subsingleton.elim k 0]
    exact shearBy_one_shearBy_neg_one (p 0)
  contMDiff_toFun := contMDiff_iff_contDiff.2
    (contDiff_pi.2 fun _ => (contDiff_shearBy 1).comp (contDiff_apply ℝ ℂ 0))
  contMDiff_invFun := contMDiff_iff_contDiff.2
    (contDiff_pi.2 fun _ => (contDiff_shearBy (-1)).comp (contDiff_apply ℝ ℂ 0))

/-- The shear of the model applies the shear to the coordinate. -/
@[simp]
theorem shearDiffeo_apply (p : Fin 1 → ℂ) (k : Fin 1) : shearDiffeo p k = shearBy 1 (p 0) :=
  rfl

/-- The derivative of the shear of the model. -/
theorem mfderiv_shearDiffeo (p v : Fin 1 → ℂ) :
    mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) shearDiffeo p v =
      fun _ => shearDeriv 1 (p 0) (v 0) := by
  have h : HasFDerivAt (fun p : Fin 1 → ℂ => fun _ : Fin 1 => shearBy 1 (p 0))
      (ContinuousLinearMap.pi fun _ : Fin 1 => (shearDeriv 1 (p 0)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0)) p :=
    hasFDerivAt_pi.2 fun _ => HasFDerivAt.comp (g := shearBy 1) (f := fun f : Fin 1 → ℂ => f 0) p
      (hasFDerivAt_shearBy 1 (p 0)) (hasFDerivAt_apply 0 p)
  rw [mfderiv_eq_fderiv]
  show fderiv ℝ (fun p : Fin 1 → ℂ => fun _ : Fin 1 => shearBy 1 (p 0)) p v = _
  rw [h.fderiv]
  rfl

/-- The complex structure of the plane carried along by the shear `T`, as a constant path of
almost complex structures of the model: at the point `x` it is `dT ∘ i ∘ dT⁻¹`, the map
`v ↦ (a Re v - Im v) + i ((1 + a²) Re v - a Im v)` for `a = Re x`. -/
noncomputable def shearedStructure : ℝ → (Fin 1 → ℂ) → ((Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) :=
  fun _ x => ContinuousLinearMap.pi fun _ =>
    ((shearDeriv 1 (x 0)).comp
      (((I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp (shearDeriv (-1) (x 0)))).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0)

/-- The sheared complex structure at `x` sends `v` to `dT (i dT⁻¹ v)`. -/
theorem shearedStructure_apply (s : ℝ) (x v : Fin 1 → ℂ) (k : Fin 1) :
    shearedStructure s x v k = shearDeriv 1 (x 0) (I * shearDeriv (-1) (x 0) (v 0)) :=
  rfl

/-- The sheared complex structure in coordinates. -/
theorem shearedStructure_apply_eq (s : ℝ) (x v : Fin 1 → ℂ) (k : Fin 1) :
    shearedStructure s x v k =
      (((x 0).re * (v 0).re - (v 0).im : ℝ) : ℂ) +
        (((1 + (x 0).re ^ 2) * (v 0).re - (x 0).re * (v 0).im : ℝ) : ℂ) * I := by
  rw [shearedStructure_apply]
  apply Complex.ext <;> simp [sq] <;> ring

/-- The shear carries the standard complex structure to the sheared one. -/
theorem intertwines_shearDiffeo :
    Intertwines shearDiffeo standardStructure shearedStructure := by
  intro s p v
  have key : ∀ v : Fin 1 → ℂ,
      mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) shearDiffeo p (standardStructure s p v) =
        shearedStructure s (shearDiffeo p)
          (mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) shearDiffeo p v) := by
    intro v
    have hre : (p 0).re = (shearDiffeo p 0).re := by simp
    rw [mfderiv_shearDiffeo, mfderiv_shearDiffeo]
    funext k
    rw [shearedStructure_apply, shearDeriv_neg_one_shearDeriv_one hre]
    apply Complex.ext <;> simp [standardStructure]
  exact key v

/-! ### The disks of the sheared bigon -/

/-- The shear carries the torus of the real axis onto the torus of the parabola. -/
theorem shearDiffeo_mem_parabola_iff (p : Fin 1 → ℂ) :
    shearDiffeo p ∈ torus.model (fun p : Fin 1 → ℂ => p) (fun _ => parabola) ↔
      p ∈ realAxisTorus := by
  rw [realAxisTorus, torus_eq, torus_eq]
  show shearDiffeo p 0 ∈ parabola ↔ p 0 ∈ {w : ℂ | w.im = 0}
  rw [mem_parabola_iff, shearDiffeo_apply, shearBy_neg_one_shearBy_one]

/-- The shear carries the torus of the punctured circle onto the torus of the sheared circle. -/
theorem shearDiffeo_mem_shearedCircle_iff (p : Fin 1 → ℂ) :
    shearDiffeo p ∈ torus.model (fun p : Fin 1 → ℂ => p) (fun _ => shearedCircle) ↔
      p ∈ puncturedCircleTorus := by
  rw [puncturedCircleTorus, torus_eq, torus_eq]
  show shearDiffeo p 0 ∈ shearedCircle ↔ p 0 ∈ {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}
  rw [mem_shearedCircle_iff, shearDiffeo_apply, shearBy_neg_one_shearBy_one]

/-- The inverse of the shear sends the torus of the parabola into the torus of the real
axis. -/
theorem mapsTo_shearDiffeo_symm_parabola :
    Set.MapsTo shearDiffeo.symm (torus.model (fun p : Fin 1 → ℂ => p) (fun _ => parabola))
      realAxisTorus := fun p hp =>
  (shearDiffeo_mem_parabola_iff _).1 (by rwa [shearDiffeo.apply_symm_apply])

/-- The inverse of the shear sends the torus of the sheared circle into the torus of the
punctured circle. -/
theorem mapsTo_shearDiffeo_symm_shearedCircle :
    Set.MapsTo shearDiffeo.symm
      (torus.model (fun p : Fin 1 → ℂ => p) (fun _ => shearedCircle)) puncturedCircleTorus :=
  fun p hp => (shearDiffeo_mem_shearedCircle_iff _).1 (by rwa [shearDiffeo.apply_symm_apply])

/-- The bijection between the classes of Whitney disks of the bigon and of the sheared bigon:
the class of a disk goes to the class of its image under the shear. -/
noncomputable def shearClassEquiv (x y : Fin 1 → ℂ) :
    WhitneyClass realAxisTorus puncturedCircleTorus x y ≃
      WhitneyClass (torus.model (fun p : Fin 1 → ℂ => p) (fun _ => parabola))
        (torus.model (fun p : Fin 1 → ℂ => p) (fun _ => shearedCircle)) (shearDiffeo x)
        (shearDiffeo y) :=
  whitneyClassEquiv shearDiffeo.toHomeomorph
    (fun p hp => (shearDiffeo_mem_parabola_iff p).2 hp)
    (fun p hp => (shearDiffeo_mem_shearedCircle_iff p).2 hp)
    mapsTo_shearDiffeo_symm_parabola mapsTo_shearDiffeo_symm_shearedCircle rfl rfl

/-- The Maslov index of every class of Whitney disks from `x` to `y` between the parabola and
the sheared circle: `2 μ` is the difference of the abscissas of `y` and `x`. -/
theorem hasClassMaslovIndex_sheared_iff {x y : Fin 1 → ℂ}
    (φ : WhitneyClass (torus.model (fun p : Fin 1 → ℂ => p) (fun _ => parabola))
      (torus.model (fun p : Fin 1 → ℂ => p) (fun _ => shearedCircle)) x y) (μ : ℤ) :
    HasClassMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => parabola) (fun _ => shearedCircle)
      φ μ ↔ 2 * (μ : ℝ) = (y 0).re - (x 0).re := by
  constructor
  · rintro ⟨U, h, -, hμ⟩
    exact (hasMaslovIndex_sheared_iff_of_isWhitneyDisk h).1 hμ
  · intro hμ
    induction φ using Quot.ind with
    | _ uh =>
      obtain ⟨U, h⟩ := uh
      exact ⟨U, h, rfl, (hasMaslovIndex_sheared_iff_of_isWhitneyDisk h).2 hμ⟩

/-- A class of Whitney disks from `x` to `y` between the real axis and the unit circle without
`-i` has Maslov index one exactly when `x` is `-1` and `y` is `1`. -/
theorem hasClassMaslovIndex_bigon_one_iff {x y : Fin 1 → ℂ}
    (φ : WhitneyClass realAxisTorus puncturedCircleTorus x y) :
    HasClassMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) φ 1 ↔ (y 0).re - (x 0).re = 2 := by
  have hfun : ∀ (p : Fin 1 → ℂ) (c : ℂ), p 0 = c → p = fun _ => c := fun p c h =>
    funext fun k => by rw [Subsingleton.elim k 0, h]
  induction φ using Quot.ind with
  | _ uh =>
    obtain ⟨U, hU⟩ := uh
    have hU' := hU
    rw [← planeDisk_eval U] at hU'
    obtain ⟨hx, hy⟩ := eq_one_or_eq_neg_one_of_isWhitneyDisk (isWhitneyDisk_planeDisk_iff.1 hU')
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · obtain rfl := hfun x 1 hx
      obtain rfl := hfun y 1 hy
      exact (hasClassMaslovIndex_same_iff 1 _ 1).trans
        ⟨fun h => absurd h one_ne_zero, fun h => by norm_num at h⟩
    · obtain rfl := hfun x 1 hx
      obtain rfl := hfun y (-1) hy
      constructor
      · rintro ⟨V, hV, -, hμ⟩
        have := (hasMaslovIndex_iff_neg_one_of_isWhitneyDisk hV).1 hμ
        omega
      · intro h
        norm_num at h
    · obtain rfl := hfun x (-1) hx
      obtain rfl := hfun y 1 hy
      exact (hasClassMaslovIndex_bigon_iff _ 1).trans ⟨fun _ => by norm_num, fun _ => rfl⟩
    · obtain rfl := hfun x (-1) hx
      obtain rfl := hfun y (-1) hy
      exact (hasClassMaslovIndex_same_iff (-1) _ 1).trans
        ⟨fun h => absurd h one_ne_zero, fun h => by norm_num at h⟩

/-- A class of Whitney disks of the bigon has Maslov index one exactly when its image under
the shear has. -/
theorem hasClassMaslovIndex_shearClassEquiv_one_iff {x y : Fin 1 → ℂ}
    (φ : WhitneyClass realAxisTorus puncturedCircleTorus x y) :
    HasClassMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => parabola) (fun _ => shearedCircle)
        (shearClassEquiv x y φ) 1 ↔
      HasClassMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
        (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) φ 1 := by
  rw [hasClassMaslovIndex_sheared_iff, hasClassMaslovIndex_bigon_one_iff]
  simp only [shearDiffeo_apply, shearBy_re]
  constructor <;> intro h <;> push_cast at h ⊢ <;> linarith

/-- A class of Whitney disks of the bigon and its image under the shear have the same Maslov
indices. -/
theorem hasClassMaslovIndex_shearClassEquiv_iff {x y : Fin 1 → ℂ}
    (φ : WhitneyClass realAxisTorus puncturedCircleTorus x y) (μ : ℤ) :
    HasClassMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => parabola) (fun _ => shearedCircle)
        (shearClassEquiv x y φ) μ ↔
      HasClassMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
        (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) φ μ := by
  have hfun : ∀ (p : Fin 1 → ℂ) (c : ℂ), p 0 = c → p = fun _ => c := fun p c h =>
    funext fun k => by rw [Subsingleton.elim k 0, h]
  rw [hasClassMaslovIndex_sheared_iff]
  simp only [shearDiffeo_apply, shearBy_re]
  obtain ⟨⟨U, hU⟩, -⟩ := Quot.exists_rep φ
  rw [← planeDisk_eval U] at hU
  obtain ⟨hx, hy⟩ := eq_one_or_eq_neg_one_of_isWhitneyDisk (isWhitneyDisk_planeDisk_iff.1 hU)
  rcases hx with hx | hx <;> rcases hy with hy | hy
  all_goals
    obtain rfl := hfun x _ hx
    obtain rfl := hfun y _ hy
    first
      | refine Iff.trans ?_ (hasClassMaslovIndex_same_iff 1 φ μ).symm
      | refine Iff.trans ?_ (hasClassMaslovIndex_same_iff (-1) φ μ).symm
      | refine Iff.trans ?_ (hasClassMaslovIndex_bigon_iff φ μ).symm
      | refine Iff.trans ?_ (hasClassMaslovIndex_bigon_reversed_iff φ μ).symm
    constructor
    · intro h
      norm_num at h
      first
        | exact h
        | exact_mod_cast (by linarith : (μ : ℝ) = -1)
    · rintro rfl
      norm_num

/-- The count of holomorphic disks of Maslov index one of the sheared bigon, for the sheared
complex structure, is the count of the bigon for the standard complex structure: the number of
disks in the classes that satisfy `P` is the number of disks of the bigon in the classes whose
images under the shear satisfy `P`. -/
theorem diskCount_shear (x y : Fin 1 → ℂ)
    (P : WhitneyClass (torus.model (fun p : Fin 1 → ℂ => p) (fun _ => parabola))
      (torus.model (fun p : Fin 1 → ℂ => p) (fun _ => shearedCircle)) (shearDiffeo x)
      (shearDiffeo y) → Prop) :
    diskCount (fun p : Fin 1 → ℂ => p) (fun _ => parabola) (fun _ => shearedCircle)
        shearedStructure (shearDiffeo x) (shearDiffeo y) P =
      diskCount (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
        (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) standardStructure x y
        fun φ => P (shearClassEquiv x y φ) :=
  diskCount_comp shearDiffeo (fun p hp => (shearDiffeo_mem_parabola_iff p).2 hp)
    (fun p hp => (shearDiffeo_mem_shearedCircle_iff p).2 hp) mapsTo_shearDiffeo_symm_parabola
    mapsTo_shearDiffeo_symm_shearedCircle intertwines_shearDiffeo rfl rfl
    (fun φ => hasClassMaslovIndex_shearClassEquiv_one_iff φ) P

/-- The bijection between the generators of the bigon and of the sheared bigon. -/
noncomputable def shearGeneratorEquiv :
    ↥(realAxisTorus ∩ puncturedCircleTorus) ≃
      ↥(torus.model (fun p : Fin 1 → ℂ => p) (fun _ => parabola) ∩
        torus.model (fun p : Fin 1 → ℂ => p) (fun _ => shearedCircle)) :=
  shearDiffeo.toEquiv.subtypeEquiv fun p =>
    and_congr (shearDiffeo_mem_parabola_iff p).symm (shearDiffeo_mem_shearedCircle_iff p).symm

/-- Without basepoints, the hat homology of the sheared bigon for the sheared complex structure
is the hat homology of the bigon for the standard one. -/
theorem nonempty_hatFloerHomology_sheared_equiv :
    Nonempty (hatFloerHomology.model (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
        (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) (fun i : Fin 0 => i.elim0)
        standardStructure ≃ₗ[ZMod 2]
      hatFloerHomology.model (fun p : Fin 1 → ℂ => p) (fun _ => parabola)
        (fun _ => shearedCircle) (fun i : Fin 0 => i.elim0) shearedStructure) := by
  unfold hatFloerHomology.model
  refine ComplexTransport.nonempty_differentialHomology_equiv
    (Finsupp.domLCongr shearGeneratorEquiv) fun v => ?_
  refine ComplexTransport.linearCombination_domLCongr shearGeneratorEquiv (fun x y => ?_) v
  refine (diskCount_shear (x : Fin 1 → ℂ) (y : Fin 1 → ℂ) _).trans ?_
  refine congrArg (diskCount _ _ _ _ _ _) (funext fun φ => propext (and_congr
    (forall_congr' fun μ => imp_congr (hasClassMaslovIndex_shearClassEquiv_iff φ μ) Iff.rfl) ?_))
  exact ⟨fun _ p hp => hp.elim fun i _ => i.elim0, fun _ p hp => hp.elim fun i _ => i.elim0⟩

end ShearedBigon

end HeegaardFloer
