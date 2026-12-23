/-
The round sphere of curvature four, and the line bundle of constant curvature over it.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineOf
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Parametrisation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SphereLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Symmetric.Tautological
import Canon.Lemmas.FurtherProofs.InstantonKnot.Symmetric.TurnTo
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The sphere as a complex projective line

The points of the unit sphere are the lines in `ℂ²`.  So the sphere has the metric of Fubini and
Study, which is that of a sphere of radius `1 / 2`, and it carries the tautological line bundle,
whose curvature is constant.  The two stereographic projections make the sphere up of two discs.

## Main definitions

* `FurtherProofs.InstantonKnot.roundSphere`: the sphere of radius `1 / 2`.
* `FurtherProofs.InstantonKnot.hopfLine`: the line bundle.

## Main results

* `FurtherProofs.InstantonKnot.riemann_roundSphere`: the curvature of the sphere.
* `FurtherProofs.InstantonKnot.gaugeCurvature_hopfLine`: the curvature of the line bundle.
* `FurtherProofs.InstantonKnot.exists_hopfDiscs`: the two discs.
* `FurtherProofs.InstantonKnot.volume_roundSphere`: the area.
* `FurtherProofs.InstantonKnot.exists_hopfCoordinate`: a coordinate with two sections.
* `FurtherProofs.InstantonKnot.exists_hopfLine_pair`: the fibres are the points of the sphere.
-/

open scoped Manifold ContDiff InnerProductSpace ComplexConjugate
open Set Manifold MeasureTheory Metric Real

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The unit sphere. -/
private abbrev Sph : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The space whose lines are the points of the sphere. -/
private abbrev Two : Type := EuclideanSpace ℂ (Fin 2)

/-- A unit vector and a basis of its orthogonal complement. -/
private def lineBasis : ProjectiveBasis ℂ Two 2 where
  point := EuclideanSpace.single 0 1
  vec := ![EuclideanSpace.single 1 1, EuclideanSpace.single 1 Complex.I]
  norm_point := by simp
  inner_point_vec i := by
    fin_cases i <;> simp [EuclideanSpace.inner_single_left]
  re_inner_vec i j := by
    fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.inner_single_left]
  eq_sum {w} hw := by
    have h0 : w 0 = 0 := by simpa [EuclideanSpace.inner_single_left] using hw
    ext i
    fin_cases i
    · simp [h0]
    · apply Complex.ext <;> simp [EuclideanSpace.inner_single_left]

/-- Complex maps do not reverse the orientation. -/
private theorem det_nonneg_of_complex (f : Two →ₗ[ℂ] Two) : 0 ≤ Matrix.det (Matrix.of fun i j =>
    RCLike.re ⟪lineBasis.vec j, f (lineBasis.vec i)⟫_ℂ) := by
  set a := f (EuclideanSpace.single 1 1) with ha
  have h1 : f (EuclideanSpace.single 1 Complex.I) = Complex.I • a := by
    rw [ha, ← map_smul]
    congr 1
    ext i
    simp
  have h2 : (Matrix.of fun i j => RCLike.re ⟪lineBasis.vec j, f (lineBasis.vec i)⟫_ℂ) =
      !![(a 1).re, (a 1).im; -(a 1).im, (a 1).re] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lineBasis, EuclideanSpace.inner_single_left, ← ha, h1]
  rw [h2, Matrix.det_fin_two_of, mul_neg, sub_neg_eq_add]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- The sign of the first coordinate of a pole. -/
private def sgn (i : Fin 2) : ℝ := ![1, -1] i

private theorem sgn_mul_self (i : Fin 2) : sgn i * sgn i = 1 := by
  fin_cases i <;> simp [sgn]

/-- The inverse of the stereographic projection to the plane from the opposite of a pole. -/
private def disc (i : Fin 2) (z : ℂ) : Sph :=
  ⟨WithLp.toLp 2 ![sgn i * (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2), 2 * z.re / (1 + ‖z‖ ^ 2),
    2 * z.im / (1 + ‖z‖ ^ 2)], by
      have h : (1 : ℝ) + ‖z‖ ^ 2 ≠ 0 := by positivity
      have h1 := sgn_mul_self i
      have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
      simp [Fin.sum_univ_three]
      field_simp
      linear_combination (1 - ‖z‖ ^ 2) ^ 2 * h1 - 4 * h2⟩

/-- The stereographic projection from the opposite of a pole. -/
private def coord (i : Fin 2) (x : Sph) : ℂ :=
  ⟨x.1 1 / (1 + sgn i * x.1 0), x.1 2 / (1 + sgn i * x.1 0)⟩

private theorem coord_disc (i : Fin 2) (z : ℂ) : coord i (disc i z) = z := by
  have h : (1 : ℝ) + ‖z‖ ^ 2 ≠ 0 := by positivity
  have h1 := sgn_mul_self i
  have h2 : 1 + sgn i * (sgn i * (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2)) = 2 / (1 + ‖z‖ ^ 2) := by
    field_simp
    linear_combination (1 - ‖z‖ ^ 2) * h1
  apply Complex.ext <;> simp [coord, disc, h2] <;> field_simp

private theorem sq_add_sq (x : Sph) : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
  have h := norm_eq_of_mem_sphere x
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  simpa [Fin.sum_univ_three] using h

private theorem one_add_norm_coord_sq {i : Fin 2} {x : Sph} (hx : 1 + sgn i * x.1 0 ≠ 0) :
    1 + ‖coord i x‖ ^ 2 = 2 / (1 + sgn i * x.1 0) := by
  have h := sq_add_sq x
  have h1 := sgn_mul_self i
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [coord]
  field_simp
  linear_combination h + x.1 0 ^ 2 * h1

private theorem disc_coord {i : Fin 2} {x : Sph} (hx : 1 + sgn i * x.1 0 ≠ 0) :
    disc i (coord i x) = x := by
  have h1 := sgn_mul_self i
  have h2 := one_add_norm_coord_sq hx
  have h3 : ‖coord i x‖ ^ 2 = 2 / (1 + sgn i * x.1 0) - 1 := by linarith
  ext j
  fin_cases j
  · simp [disc, h3]
    field_simp
    linear_combination 2 * x.1 0 * h1
  · simp [disc, h2]
    simp [coord]
    field_simp
  · simp [disc, h2]
    simp [coord]
    field_simp

private theorem one_add_sgn_disc (i : Fin 2) (z : ℂ) : 1 + sgn i * (disc i z).1 0 ≠ 0 := by
  have h : (1 : ℝ) + ‖z‖ ^ 2 ≠ 0 := by positivity
  have h2 : 1 + sgn i * (disc i z).1 0 = 2 / (1 + ‖z‖ ^ 2) := by
    simp [disc]
    field_simp
    linear_combination (1 - ‖z‖ ^ 2) * sgn_mul_self i
  rw [h2]
  positivity

private theorem contMDiff_disc (i : Fin 2) : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (disc i) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  have h : ContDiff ℝ ∞ fun z : ℂ => (disc i z : EuclideanSpace ℝ (Fin 3)) := by
    have h0 (z : ℂ) : (1 : ℝ) + ‖z‖ ^ 2 ≠ 0 := by positivity
    have hr : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
    have hi : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
    have hn : ContDiff ℝ ∞ fun z : ℂ => ‖z‖ ^ 2 := contDiff_norm_sq ℝ
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j
    · exact (contDiff_const.mul (contDiff_const.sub hn)).div (contDiff_const.add hn) h0
    · exact (contDiff_const.mul hr).div (contDiff_const.add hn) h0
    · exact (contDiff_const.mul hi).div (contDiff_const.add hn) h0
  exact ContMDiff.codRestrict_sphere (n := 2) h.contMDiff _

private theorem contMDiff_coe : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
    ((↑) : Sph → EuclideanSpace ℝ (Fin 3)) :=
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  contMDiff_coe_sphere (n := 2)

private theorem contMDiffAt_coord {i : Fin 2} {x : Sph} (hx : 1 + sgn i * x.1 0 ≠ 0) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (coord i) x := by
  have h : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) => (1 + sgn i * y 0)⁻¹ •
      (y 1 • (1 : ℂ) + y 2 • Complex.I)) x.1 := by
    have h1 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) => 1 + sgn i * y 0) x.1 := by
      fun_prop
    have h2 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) =>
        y 1 • (1 : ℂ) + y 2 • Complex.I) x.1 := by
      fun_prop
    exact (h1.inv hx).smul h2
  refine (h.comp_contMDiffAt (contMDiff_coe x)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => ?_)
  apply Complex.ext <;>
    simp only [coord, Function.comp_apply, Complex.smul_re, Complex.smul_im, Complex.add_re,
      Complex.add_im] <;> simp [div_eq_inv_mul]

/-- The complex conjugation for the second pole. -/
private def mirror (i : Fin 2) : ℂ →L[ℝ] ℂ :=
  ![ContinuousLinearMap.id ℝ ℂ, Complex.conjCLE.toContinuousLinearMap] i

private theorem norm_mirror (i : Fin 2) (z : ℂ) : ‖mirror i z‖ = ‖z‖ := by
  fin_cases i <;> simp [mirror]

/-- A vector of the line with one coordinate equal to one. -/
private def affineVec (i : Fin 2) (z : ℂ) : Two :=
  EuclideanSpace.single i 1 + mirror i z • EuclideanSpace.single (i + 1) 1

private theorem norm_affineVec_sq (i : Fin 2) (z : ℂ) : ‖affineVec i z‖ ^ 2 = 1 + ‖z‖ ^ 2 := by
  rw [← norm_mirror i z, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  fin_cases i <;> simp [affineVec, add_comm]

/-- The factor which makes the vector a unit vector. -/
private def height (z : ℂ) : ℝ := (√(1 + ‖z‖ ^ 2))⁻¹

private theorem height_pos (z : ℂ) : 0 < height z := inv_pos.2 (Real.sqrt_pos.2 (by positivity))

private theorem height_sq (z : ℂ) : height z ^ 2 = (1 + ‖z‖ ^ 2)⁻¹ := by
  rw [height, inv_pow, Real.sq_sqrt (by positivity)]

private theorem contDiff_height : ContDiff ℝ ∞ height := by
  have h (z : ℂ) : 0 < 1 + ‖z‖ ^ 2 := by positivity
  exact ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun z => (h z).ne').inv
    fun z => (Real.sqrt_pos.2 (h z)).ne'

/-- The unit vector of the line. -/
private def unitVec (i : Fin 2) (z : ℂ) : Two := height z • affineVec i z

private theorem norm_unitVec (i : Fin 2) (z : ℂ) : ‖unitVec i z‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, unitVec, norm_smul, mul_pow, norm_affineVec_sq,
    Real.norm_eq_abs, sq_abs, height_sq, one_pow, inv_mul_cancel₀ (by positivity)]

private theorem unitVec_self (i : Fin 2) (z : ℂ) : unitVec i z i = height z := by
  fin_cases i <;> simp [unitVec, affineVec]

private theorem contDiff_unitVec (i : Fin 2) : ContDiff ℝ ∞ (unitVec i) :=
  contDiff_height.smul (contDiff_const.add ((mirror i).contDiff.smul contDiff_const))

/-- A unitary map which carries the first basis vector to another one. -/
private def toAxis (i : Fin 2) : Two ≃ₗᵢ[ℂ] Two :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap 0 i)

private theorem toAxis_point (i : Fin 2) :
    toAxis i lineBasis.point = EuclideanSpace.single i 1 := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [toAxis, lineBasis]

private theorem single_add_unitVec_ne_zero (i : Fin 2) (z : ℂ) :
    EuclideanSpace.single i 1 + unitVec i z ≠ 0 := fun h => by
  have h1 := congrArg (fun v : Two => (v i).re) h
  simp only [PiLp.add_apply, unitVec_self] at h1
  simp at h1
  linarith [height_pos z]

/-- The unitary map which carries the first basis vector to the unit vector of a line. -/
private def lineLift (i : Fin 2) (z : ℂ) : Two ≃ₗᵢ[ℂ] Two :=
  (toAxis i).trans (turnTo ℂ (EuclideanSpace.single i 1) (unitVec i z))

private theorem lineLift_point (i : Fin 2) (z : ℂ) :
    lineLift i z lineBasis.point = unitVec i z := by
  rw [lineLift, LinearIsometryEquiv.trans_apply, toAxis_point]
  refine turnTo_apply_self (by simp) (norm_unitVec i z) ?_ (single_add_unitVec_ne_zero i z)
  rw [EuclideanSpace.inner_single_left, unitVec_self]
  simp

private theorem fderiv_unitVec (i : Fin 2) (z w : ℂ) : fderiv ℝ (unitVec i) z w =
    fderiv ℝ height z w • affineVec i z +
      height z • mirror i w • (EuclideanSpace.single (i + 1) 1 : Two) := by
  have h1 : HasFDerivAt (affineVec i)
      ((mirror i).smulRight (EuclideanSpace.single (i + 1) 1 : Two)) z :=
    ((mirror i).hasFDerivAt.smul_const (EuclideanSpace.single (i + 1) 1 : Two)).const_add _
  have h2 := ((contDiff_height.differentiable (by simp) z).hasFDerivAt.smul h1).fderiv
  exact (congrArg (fun L : ℂ →L[ℝ] Two => L w) h2).trans (add_comm _ _)

private theorem eq_zero_of_fderiv {i : Fin 2} {z w c : ℂ}
    (h : fderiv ℝ (unitVec i) z w = c • unitVec i z) : w = 0 := by
  rw [fderiv_unitVec] at h
  have h1 := congrArg (fun v : Two => v i) h
  have h2 := congrArg (fun v : Two => v (i + 1)) h
  have h3 : mirror i w = 0 := by
    have h4 : (height z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (height_pos z).ne'
    have h5 : (fderiv ℝ height z w : ℂ) = c * height z := by
      fin_cases i <;> simpa [unitVec, affineVec] using h1
    have h6 : (fderiv ℝ height z w : ℂ) * mirror i z + height z * mirror i w =
        c * (height z * mirror i z) := by
      fin_cases i <;> simpa [unitVec, affineVec] using h2
    rw [h5] at h6
    refine (mul_eq_zero.1 (?_ : (height z : ℂ) * mirror i w = 0)).resolve_left h4
    linear_combination h6
  rw [← norm_eq_zero, ← norm_mirror i, h3, norm_zero]

private theorem isOpen_discSource (i : Fin 2) : IsOpen {x : Sph | 1 + sgn i * x.1 0 ≠ 0} :=
  isOpen_ne_fun (by fun_prop) continuous_const

private theorem mfderiv_disc_coord {i : Fin 2} {x : Sph} (hx : 1 + sgn i * x.1 0 ≠ 0)
    (v : TangentSpace (𝓡 2) x) : mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (disc i) (coord i x)
      (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (coord i) x v) = v := by
  have h1 : disc i ∘ coord i =ᶠ[nhds x] id := by
    filter_upwards [(isOpen_discSource i).mem_nhds hx] with y hy using disc_coord hy
  have h2 := mfderiv_comp x ((contMDiff_disc i).mdifferentiable (by simp) (coord i x))
    ((contMDiffAt_coord hx).mdifferentiableAt (by simp))
  rw [h1.mfderiv_eq, mfderiv_id] at h2
  exact (congrArg (fun f => f v) h2).symm

private theorem coord_mul_conj {x : Sph} (h0 : 1 + sgn 0 * x.1 0 ≠ 0) (h1 : 1 + sgn 1 * x.1 0 ≠ 0) :
    coord 0 x * conj (coord 1 x) = 1 := by
  have h := sq_add_sq x
  replace h0 : 1 + x.1 0 ≠ 0 := by simpa [sgn] using h0
  replace h1 : 1 + -x.1 0 ≠ 0 := by simpa [sgn] using h1
  apply Complex.ext <;> simp [coord, sgn] <;> field_simp
  · linear_combination h
  · ring

private theorem exists_affineVec_eq {i j : Fin 2} {x : Sph} (hi : 1 + sgn i * x.1 0 ≠ 0)
    (hj : 1 + sgn j * x.1 0 ≠ 0) :
    ∃ c : ℂ, affineVec i (coord i x) = c • affineVec j (coord j x) := by
  fin_cases i <;> fin_cases j
  · exact ⟨1, (one_smul _ _).symm⟩
  · refine ⟨coord 0 x, ?_⟩
    have h := coord_mul_conj hi hj
    ext k
    fin_cases k <;> simp [affineVec, mirror, h]
  · refine ⟨conj (coord 1 x), ?_⟩
    have h := coord_mul_conj hj hi
    rw [mul_comm] at h
    ext k
    fin_cases k <;> simp [affineVec, mirror, h]
  · exact ⟨1, (one_smul _ _).symm⟩

/-- The sphere as a complex projective line. -/
private def lineCover : ProjectiveCover lineBasis (𝓡 2) Sph where
  Index := Fin 2
  countable_index := inferInstance
  source i := {x | 1 + sgn i * x.1 0 ≠ 0}
  isOpen_source := isOpen_discSource
  exists_mem_source x := by
    by_contra! h
    have h1 : 1 + sgn 0 * x.1 0 = 0 := not_not.1 (h 0)
    have h2 : 1 + sgn 1 * x.1 0 = 0 := not_not.1 (h 1)
    simp [sgn] at h1 h2
    linarith
  lift i x := lineLift i (coord i x)
  contMDiffOn_lift i w x hx := by
    have h1 := contMDiffAt_turnTo (𝕜 := ℂ) ((contDiff_unitVec i).contMDiff.contMDiffAt.comp x
      (contMDiffAt_coord hx)) (single_add_unitVec_ne_zero i (coord i x))
    exact (h1 (toAxis i w)).contMDiffWithinAt
  eq_zero {i x} hx {v c} h := by
    have h0 : (fun y => lineLift i (coord i y) lineBasis.point) = unitVec i ∘ coord i :=
      funext fun y => lineLift_point i _
    rw [h0, lineLift_point] at h
    have h1 := mfderiv_comp x ((contDiff_unitVec i).contMDiff.mdifferentiable (by simp) (coord i x))
      ((contMDiffAt_coord hx).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h1
    have h2 := eq_zero_of_fderiv ((congrArg (fun f => f v) h1).symm.trans h)
    exact (mfderiv_disc_coord hx v).symm.trans
      ((congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (disc i) (coord i x)) h2).trans (map_zero _))
  exists_smul {i j x} hi hj := by
    obtain ⟨c, hc⟩ := exists_affineVec_eq hi hj
    refine ⟨height (coord i x) * c * (height (coord j x) : ℂ)⁻¹, ?_⟩
    have h : (height (coord j x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (height_pos _).ne'
    simp only [lineLift_point, unitVec, hc, ← Complex.coe_smul, smul_smul]
    rw [inv_mul_cancel_right₀ h]
  det_nonneg {i j x} _ _ {c} _ := det_nonneg_of_complex ((starRingEnd ℂ) c •
    ((lineLift i (coord i x)).trans (lineLift j (coord j x)).symm).toLinearEquiv.toLinearMap)

/-- **The sphere of radius `1 / 2`.** -/
def roundSphere : MetricFrame (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2 :=
  lineCover.toMetricFrame finrank_euclideanSpace_fin

/-- **A line bundle of constant curvature** over the sphere. -/
def hopfLine : LineBundle roundSphere := lineCover.tautologicalLine finrank_euclideanSpace_fin

/-- The unit vectors span the lines which are the points of the sphere. -/
private theorem unitVec_mul_conj {k : Fin 2} {x : Sph} (hx : 1 + sgn k * x.1 0 ≠ 0) (a b : Fin 2) :
    unitVec k (coord k x) a * conj (unitVec k (coord k x) b) = sphereLine x a b := by
  set z := coord k x with hz
  have h1 : (height z : ℂ) * height z = (1 + sgn k * x.1 0 : ℝ) / 2 := by
    rw [← Complex.ofReal_mul, ← sq, height_sq, one_add_norm_coord_sq hx, inv_div]
    push_cast
    ring
  have h2 : ((1 + sgn k * x.1 0 : ℝ) : ℂ) * z = x.1 1 + x.1 2 * Complex.I := by
    apply Complex.ext <;> simp [hz, coord, mul_div_cancel₀, hx]
  have h3 : ((1 + sgn k * x.1 0 : ℝ) : ℂ) * conj z = x.1 1 - x.1 2 * Complex.I := by
    rw [← Complex.conj_ofReal (1 + _), ← map_mul, h2]
    simp [sub_eq_add_neg]
  have h4 : ((1 + sgn k * x.1 0 : ℝ) : ℂ) * (z * conj z) = (1 - sgn k * x.1 0 : ℝ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
      eq_sub_of_add_eq' (one_add_norm_coord_sq hx)]
    congr 1
    field_simp
    ring
  obtain rfl | rfl := Fin.exists_fin_two.1 (⟨k, rfl⟩ : ∃ i : Fin 2, k = i) <;> fin_cases a <;>
    fin_cases b <;> simp [unitVec, affineVec, mirror, sphereLine, sgn] at h1 h2 h3 h4 ⊢
  · linear_combination h1
  · linear_combination conj z * h1 + h3 / 2
  · linear_combination z * h1 + h2 / 2
  · linear_combination z * conj z * h1 + h4 / 2
  · linear_combination z * conj z * h1 + h4 / 2
  · linear_combination conj z * h1 + h3 / 2
  · linear_combination z * h1 + h2 / 2
  · linear_combination h1

/-- The frames of the sphere come from lifts to unit vectors, and the height is given by their first
coordinates. -/
theorem exists_cover_roundSphere : ∃ (B : ProjectiveBasis ℂ (EuclideanSpace ℂ (Fin 2)) 2)
    (C : ProjectiveCover B (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
    roundSphere = C.toMetricFrame finrank_euclideanSpace_fin ∧ ∀ k x, x ∈ C.source k →
      2 * ‖⟪EuclideanSpace.single 0 1, C.lift k x B.point⟫_ℂ‖ ^ 2 = 1 + x.1 0 := by
  refine ⟨lineBasis, lineCover, rfl, fun k x hx => ?_⟩
  have h1 : lineCover.lift k x lineBasis.point = unitVec k (coord k x) := lineLift_point k _
  have h2 := congrArg Complex.re (unitVec_mul_conj hx 0 0)
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re] at h2
  rw [h1, EuclideanSpace.inner_single_left, map_one, one_mul]
  simp [sphereLine] at h2
  linarith

/-- **The curvature of the sphere** is four. -/
theorem riemann_roundSphere {k : roundSphere.Index} {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hk : x ∈ roundSphere.source k) :
    roundSphere.riemann k 0 1 x = (4 : ℝ) • !![0, 1; -1, 0] := by
  ext m l
  refine (lineCover.riemann_toMetricFrame hk 0 1 m l).trans ?_
  fin_cases m <;> fin_cases l <;>
    simp [lineBasis, EuclideanSpace.inner_single_left]
  all_goals norm_num

/-- **The curvature of the line bundle** is constant. -/
theorem gaugeCurvature_hopfLine {k : roundSphere.Index}
    {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hk : x ∈ roundSphere.source k) :
    hopfLine.toMetricBundle.gaugeCurvature k 0 1 x 1 = 2 * Complex.I := by
  refine (lineCover.gaugeCurvature_tautologicalLine hk 0 1).trans ?_
  simp [lineBasis, EuclideanSpace.inner_single_left]
  ring

private theorem coframe_disc (i : Fin 2) (z w : ℂ) (m : Fin 2) :
    lineCover.coframe i (disc i z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (disc i) z w) m =
      (⟪lineLift i z (lineBasis.vec m), EuclideanSpace.single (i + 1) 1⟫_ℂ *
        (height z * mirror i w)).re := by
  have h0 : (fun y => lineCover.lift i y lineBasis.point) = unitVec i ∘ coord i :=
    funext fun y => lineLift_point i _
  have h1 : lineCover.pointDeriv i (disc i z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (disc i) z w) =
      fderiv ℝ (unitVec i) z w := by
    have h2 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, Two) (unitVec i ∘ coord i) (disc i z) :=
      ((contDiff_unitVec i).contMDiff.contMDiffAt.comp _
        (contMDiffAt_coord (one_add_sgn_disc i z))).mdifferentiableAt (by simp)
    have h3 := mfderiv_comp z h2 ((contMDiff_disc i).mdifferentiable (by simp) z)
    have h4 : (unitVec i ∘ coord i) ∘ disc i = unitVec i :=
      funext fun y => congrArg (unitVec i) (coord_disc i y)
    rw [h4, mfderiv_eq_fderiv] at h3
    exact (congrArg (fun f => mfderiv (𝓡 2) 𝓘(ℝ, Two) f (disc i z)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (disc i) z w)) h0).trans (congrArg (fun f => f w) h3).symm
  have h2 : ⟪lineLift i z (lineBasis.vec m), affineVec i z⟫_ℂ = 0 := by
    have h3 : affineVec i z = ((height z)⁻¹ : ℂ) • lineLift i z lineBasis.point := by
      rw [lineLift_point, unitVec, ← Complex.coe_smul, smul_smul,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (height_pos z).ne'), one_smul]
    rw [h3, inner_smul_right, (lineLift i z).inner_map_map, lineBasis.inner_vec_point, mul_zero]
  have h3 : lineCover.lift i (disc i z) = lineLift i z := congrArg (lineLift i) (coord_disc i z)
  refine (ProjectiveCover.coframe_apply (C := lineCover) i (disc i z) _ m).trans ?_
  refine (congrArg₂ (fun (f : Two ≃ₗᵢ[ℂ] Two) v => RCLike.re ⟪f (lineBasis.vec m), v⟫_ℂ) h3
    h1).trans ?_
  simp only [fderiv_unitVec, ← Complex.coe_smul, smul_smul, inner_add_right, inner_smul_right, h2]
  simp [mul_comm]

/-- The coefficients of the derivative of a disc in the frame. -/
private def discCoeff (i : Fin 2) (z w : ℂ) (j : Fin 2) : ℝ :=
  ∑ m, lineCover.coframe i (disc i z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (disc i) z w) m *
    roundSphere.turn i (disc i z) m j

private theorem mfderiv_disc (i : Fin 2) (z w : ℂ) : mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (disc i) z w =
    ∑ j, discCoeff i z w j • roundSphere.frame j (disc i z) := by
  have hk : disc i z ∈ lineCover.source i := one_add_sgn_disc i z
  set v := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (disc i) z w
  set Φ := lineCover.coframe i (disc i z)
  have h1 : v = ∑ m, Φ v m • roundSphere.gauge i m (disc i z) := by
    have h2 : Φ.IsInvertible := ProjectiveCover.isInvertible_coframe finrank_euclideanSpace_fin hk
    refine (h2.inverse_apply_self v).symm.trans ?_
    conv_lhs => rw [pi_eq_sum_univ' (Φ v), map_sum]
    exact Finset.sum_congr rfl fun m _ => (map_smul _ _ _).trans
      (congrArg (Φ v m • ·) (ProjectiveCover.gauge_toMetricFrame hk m).symm)
  refine h1.trans ?_
  simp only [discCoeff, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.smul_sum

private theorem vec_one : lineBasis.vec 1 = Complex.I • lineBasis.vec 0 := by
  ext k
  fin_cases k <;> simp [lineBasis]

private theorem discCoeff_eq (i : Fin 2) (z w : ℂ) (j : Fin 2) : discCoeff i z w j =
    (⟪lineLift i z (lineBasis.vec 0), EuclideanSpace.single (i + 1) 1⟫_ℂ *
      (height z * mirror i w)).re * roundSphere.turn i (disc i z) 0 j +
    (⟪lineLift i z (lineBasis.vec 0), EuclideanSpace.single (i + 1) 1⟫_ℂ *
      (height z * mirror i w)).im * roundSphere.turn i (disc i z) 1 j := by
  have h4 : ⟪lineLift i z (lineBasis.vec 1), EuclideanSpace.single (i + 1) 1⟫_ℂ =
      -Complex.I * ⟪lineLift i z (lineBasis.vec 0), EuclideanSpace.single (i + 1) 1⟫_ℂ := by
    rw [vec_one, map_smul, inner_smul_left, Complex.conj_I]
  rw [discCoeff, Fin.sum_univ_two, coframe_disc, coframe_disc, h4]
  congr 2
  rw [mul_assoc]
  simp only [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]

private theorem det_discCoeff (i : Fin 2) (z : ℂ) :
    discCoeff i z 1 0 * discCoeff i z Complex.I 1 - discCoeff i z 1 1 * discCoeff i z Complex.I 0 =
      sgn i * (1 + ‖z‖ ^ 2)⁻¹ ^ 2 := by
  set R := roundSphere.turn i (disc i z)
  set q := ⟪lineLift i z (lineBasis.vec 0), EuclideanSpace.single (i + 1) 1⟫_ℂ with hq
  have h1 (w : ℂ) : discCoeff i z w = fun j => (q * (height z * mirror i w)).re * R 0 j +
      (q * (height z * mirror i w)).im * R 1 j := funext (discCoeff_eq i z w)
  have h2 : R 0 0 * R 1 1 - R 0 1 * R 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact (Matrix.mem_specialOrthogonalGroup_iff.1 (roundSphere.turn_mem i (disc i z))).2
  have h3 : q.re ^ 2 + q.im ^ 2 = height z ^ 2 := by
    set w := (lineLift i z).symm (EuclideanSpace.single (i + 1) 1) with hw
    have h4 : ‖w‖ = 1 := ((lineLift i z).symm.norm_map _).trans (by simp)
    have h5 (v : Two) : ⟪v, w⟫_ℂ = ⟪lineLift i z v, EuclideanSpace.single (i + 1) 1⟫_ℂ := by
      rw [← (lineLift i z).inner_map_map, hw, (lineLift i z).apply_symm_apply]
    have h6 : ‖w 0‖ ^ 2 = height z ^ 2 * ‖z‖ ^ 2 := by
      have h7 : w 0 = ⟪lineBasis.point, w⟫_ℂ := by
        simp [lineBasis, EuclideanSpace.inner_single_left]
      rw [h7, h5, lineLift_point, EuclideanSpace.inner_single_right, one_mul, ← norm_mirror i z,
        ← mul_pow]
      fin_cases i <;> simp [unitVec, affineVec, abs_of_pos (height_pos z)]
    have h7 : w 1 = q := by
      rw [hq, ← h5]
      simp [lineBasis, EuclideanSpace.inner_single_left]
    have h8 := EuclideanSpace.norm_sq_eq w
    rw [h4, Fin.sum_univ_two, h6, h7] at h8
    have h9 : height z ^ 2 * (1 + ‖z‖ ^ 2) = 1 := by
      rw [height_sq, inv_mul_cancel₀ (by positivity)]
    have h10 : ‖q‖ ^ 2 = q.re ^ 2 + q.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    linear_combination -h9 - h8 - h10
  have h4 : mirror i Complex.I = sgn i * Complex.I := by
    fin_cases i <;> simp [mirror, sgn]
  have h5 : mirror i 1 = 1 := by
    fin_cases i <;> simp [mirror]
  rw [← height_sq, h1, h1, h4, h5]
  simp
  linear_combination sgn i * height z ^ 2 * (q.re ^ 2 + q.im ^ 2) * h2 + sgn i * height z ^ 2 * h3

/-- The matrix of the coefficients on the basis of the plane. -/
private def discMatrix (i : Fin 2) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![discCoeff i z 1, discCoeff i z Complex.I]

private theorem det_discMatrix (i : Fin 2) (z : ℂ) :
    (discMatrix i z).det = sgn i * (1 + ‖z‖ ^ 2)⁻¹ ^ 2 := by
  rw [Matrix.det_fin_two]
  exact det_discCoeff i z

private theorem injective_disc (i : Fin 2) : Function.Injective (disc i) :=
  Function.LeftInverse.injective (coord_disc i)

/-- The integral over the image of a piece of the plane. -/
private theorem setIntegral_disc (i : Fin 2) {s : Set ℂ} (hs : MeasurableSet s) {g : Sph → ℝ}
    (hg : Continuous g) : ∫ x in disc i '' s, g x ∂roundSphere.volume =
      ∫ z in s, |(discMatrix i z).det| * g (disc i z) := by
  have hb : Complex.basisOneI.addHaar = volume := Complex.orthonormalBasisOneI.addHaar_eq_volume
  rw [← hb]
  refine roundSphere.setIntegral_image Complex.basisOneI (c := disc i 0) hs
    (fun z _ => (contMDiff_disc i).mdifferentiable (by simp) z) (injective_disc i).injOn
    (fun z _ j => ?_) (fun z _ => ?_) ?_ ?_ hg.aestronglyMeasurable
  · fin_cases j
    · exact (congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (disc i) z)
        (by simp : Complex.basisOneI 0 = 1)).trans (mfderiv_disc i z 1)
    · exact (congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (disc i) z)
        (by simp : Complex.basisOneI 1 = Complex.I)).trans (mfderiv_disc i z Complex.I)
  · rw [det_discMatrix]
    have h := sgn_mul_self i
    exact mul_ne_zero (fun h0 => by simp [h0] at h) (by positivity)
  · have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
    intro z _
    refine (stereographic'_source (n := 2) (-disc i 0)).ge fun h => one_add_sgn_disc i z ?_
    rw [mem_singleton_iff] at h
    rw [h]
    simp [disc, sgn_mul_self]
  · simp only [det_discMatrix]
    have h (z : ℂ) : (1 : ℝ) + ‖z‖ ^ 2 ≠ 0 := by positivity
    exact (continuous_const.mul (((continuous_const.add (continuous_norm.pow 2)).inv₀ h).pow
      2)).aemeasurable

private theorem sgn_mul_disc (i : Fin 2) (z : ℂ) :
    sgn i * (disc i z).1 0 = (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) := by
  simp [disc]
  linear_combination (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) * sgn_mul_self i

private theorem mem_image_disc {i : Fin 2} {x : Sph} (hx : 0 ≤ sgn i * x.1 0) :
    x ∈ disc i '' closedBall 0 1 := by
  have h1 : 1 + sgn i * x.1 0 ≠ 0 := by positivity
  refine ⟨coord i x, ?_, disc_coord h1⟩
  have h2 : 1 + ‖coord i x‖ ^ 2 ≤ 2 := (one_add_norm_coord_sq h1).trans_le
    (div_le_self zero_le_two (by linarith))
  rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _)]
  linarith

/-- **The integral over the sphere.** -/
private theorem integral_roundSphere {g : Sph → ℝ} (hg : Continuous g) :
    ∫ x, g x ∂roundSphere.volume = (∫ z in closedBall 0 1, |(discMatrix 0 z).det| * g (disc 0 z)) +
      ∫ z in closedBall 0 1, |(discMatrix 1 z).det| * g (disc 1 z) := by
  have h1 : disc 0 '' closedBall 0 1 ∪ disc 1 '' closedBall 0 1 = univ :=
    eq_univ_of_forall fun x => (le_total 0 (x.1 0)).imp
      (fun h => mem_image_disc (by simpa [sgn] using h))
      fun h => mem_image_disc (by simpa [sgn] using h)
  have h2 : roundSphere.volume (disc 0 '' sphere 0 1) = 0 := by
    have h3 := setIntegral_disc 0 (isClosed_sphere (x := (0 : ℂ)) (ε := 1)).measurableSet
      (continuous_const (y := (1 : ℝ)))
    rw [setIntegral_measure_zero _ (Measure.addHaar_sphere volume (0 : ℂ) 1)] at h3
    simpa [measureReal_eq_zero_iff] using h3
  have h4 : AEDisjoint roundSphere.volume (disc 0 '' closedBall 0 1)
      (disc 1 '' closedBall 0 1) := by
    refine measure_mono_null ?_ h2
    rintro _ ⟨⟨z, hz, rfl⟩, w, hw, h⟩
    rw [mem_closedBall_zero_iff] at hz hw
    have h4 := sgn_mul_disc 1 w
    rw [h] at h4
    have h5 := sgn_mul_disc 0 z
    have h6 : 0 ≤ (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2) :=
      div_nonneg (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) hw)) (by positivity)
    have h7 : (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) ≤ 0 := by
      rw [← h5]
      rw [← h4] at h6
      simp only [sgn, Matrix.cons_val_zero, Matrix.cons_val_one] at h6 ⊢
      linarith
    rw [div_le_iff₀ (by positivity), zero_mul, sub_nonpos] at h7
    exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.2
      (le_antisymm hz ((one_le_sq_iff₀ (norm_nonneg z)).1 h7)))
  have hi : Integrable g roundSphere.volume :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  rw [← setIntegral_disc 0 isClosed_closedBall.measurableSet hg,
    ← setIntegral_disc 1 isClosed_closedBall.measurableSet hg,
    ← setIntegral_union₀ h4 ?_ hi.integrableOn hi.integrableOn, h1, setIntegral_univ]
  exact ((isCompact_closedBall (0 : ℂ) 1).image (contMDiff_disc 1).continuous).measurableSet
    |>.nullMeasurableSet

/-- **The sphere is made up of two discs.**  They agree along their common boundary, where the two
gauges of the line bundle turn once against each other. -/
theorem exists_hopfDiscs : ∃ (k l : roundSphere.Index)
    (φ ψ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (u v : ℂ → ℂ → Fin 2 → ℝ),
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ φ ∧ ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ ∧
    (∀ z w, mfderiv 𝓘(ℝ, ℂ) (𝓡 2) φ z w = ∑ i, u z w i • roundSphere.frame i (φ z)) ∧
    (∀ z w, mfderiv 𝓘(ℝ, ℂ) (𝓡 2) ψ z w = ∑ i, v z w i • roundSphere.frame i (ψ z)) ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, φ z ∈ roundSphere.source k) ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, ψ z ∈ roundSphere.source l) ∧
    (∀ z : ℂ, ‖z‖ = 1 → φ z = ψ z) ∧
    (∀ t : ℝ, ((hopfLine.phase l (φ (Complex.exp (t * Complex.I))) : Circle) : ℂ) =
      Complex.exp (t * Complex.I) * hopfLine.phase k (φ (Complex.exp (t * Complex.I)))) ∧
    ∀ g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ, Continuous g →
      ∫ x, g x ∂roundSphere.volume =
        (∫ z in closedBall 0 1, |u z 1 0 * u z Complex.I 1 - u z 1 1 * u z Complex.I 0| * g (φ z)) +
          ∫ z in closedBall 0 1, |v z 1 0 * v z Complex.I 1 - v z 1 1 * v z Complex.I 0| *
            g (ψ z) := by
  have h0 (z : ℂ) (hz : ‖z‖ = 1) : disc 0 z = disc 1 z := by
    simp [disc, hz]
  refine ⟨(0 : Fin 2), (1 : Fin 2), disc 0, disc 1, discCoeff 0, discCoeff 1, contMDiff_disc 0,
    contMDiff_disc 1, mfderiv_disc 0, mfderiv_disc 1, fun z _ => one_add_sgn_disc 0 z,
    fun z _ => one_add_sgn_disc 1 z, h0, fun t => ?_, fun g hg => ?_⟩
  · set z := Complex.exp (t * Complex.I)
    have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    have hk : disc 0 z ∈ lineCover.source (0 : Fin 2) := one_add_sgn_disc 0 z
    have hl : disc 0 z ∈ lineCover.source (1 : Fin 2) := by
      rw [h0 z hz]
      exact one_add_sgn_disc 1 z
    have h1 := lineCover.phase_div_phase_tautologicalLine (hE := finrank_euclideanSpace_fin) hl hk
    have h2 : ⟪unitVec 1 z, unitVec 0 z⟫_ℂ = z := by
      have h3 : (height z : ℂ) * height z = 1 / 2 := by
        rw [← Complex.ofReal_mul, ← sq, height_sq, hz]
        norm_num
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [unitVec, affineVec, mirror]
      linear_combination 2 * z * h3
    have h3 : ⟪lineCover.lift (1 : Fin 2) (disc 0 z) lineBasis.point,
        lineCover.lift (0 : Fin 2) (disc 0 z) lineBasis.point⟫_ℂ = z := by
      refine Eq.trans ?_ h2
      refine congrArg₂ (fun v w : Two => ⟪v, w⟫_ℂ) ((lineLift_point 1 _).trans ?_)
        ((lineLift_point 0 _).trans ?_)
      · rw [h0 z hz, coord_disc]
      · rw [coord_disc]
    rw [h3, Circle.coe_div, div_eq_iff (Circle.coe_ne_zero _)] at h1
    exact h1
  · have h := integral_roundSphere hg
    simp only [Matrix.det_fin_two] at h
    exact h

private theorem integral_closedBall :
    ∫ z in closedBall (0 : ℂ) 1, (1 + ‖z‖ ^ 2)⁻¹ ^ 2 = π / 2 := by
  set f : ℝ → ℝ := (Iic 1).indicator fun y => (1 + y ^ 2)⁻¹ ^ 2
  have h1 := integral_fun_norm_addHaar (volume : Measure ℂ) f
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ ℂ - 1) • f y = 1 / 4 := by
    have h3 (y : ℝ) : y ^ (Module.finrank ℝ ℂ - 1) • f y =
        (Iic 1).indicator (fun y => y * (1 + y ^ 2)⁻¹ ^ 2) y := by
      by_cases hy : y ≤ 1 <;> simp [f, indicator, hy]
    have h4 (y : ℝ) : HasDerivAt (fun y : ℝ => -(1 / 2) * (1 + y ^ 2)⁻¹)
        (y * (1 + y ^ 2)⁻¹ ^ 2) y := by
      have h5 : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
      refine ((((hasDerivAt_pow 2 y).const_add 1).inv h5).const_mul (-(1 / 2))).congr_deriv ?_
      field_simp
      simp
    have h5 : Continuous fun y : ℝ => y * (1 + y ^ 2)⁻¹ ^ 2 := by
      have h6 (y : ℝ) : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
      exact continuous_id.mul (((continuous_const.add (continuous_pow 2)).inv₀ h6).pow 2)
    simp only [h3]
    rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => h4 y) (h5.intervalIntegrable _ _)]
    norm_num
  have h3 : (fun z : ℂ => f ‖z‖) = (closedBall (0 : ℂ) 1).indicator fun z =>
      (1 + ‖z‖ ^ 2)⁻¹ ^ 2 := by
    funext z
    simp [f, indicator]
  rw [h2, h3, integral_indicator isClosed_closedBall.measurableSet] at h1
  rw [h1]
  simp [measureReal_def, Complex.volume_ball]
  ring

/-- **The area of the sphere.** -/
theorem volume_roundSphere : roundSphere.volume.real univ = π := by
  have h := integral_roundSphere (continuous_const (y := (1 : ℝ)))
  have h1 (i : Fin 2) (z : ℂ) : |(discMatrix i z).det| = (1 + ‖z‖ ^ 2)⁻¹ ^ 2 := by
    rw [det_discMatrix, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 + ‖z‖ ^ 2)⁻¹ ^ 2)]
    fin_cases i <;> simp [sgn]
  simp only [h1, mul_one, integral_closedBall] at h
  simpa using h

/-- The matrices of the gauges are rotations of the plane. -/
private theorem turn_roundSphere (k : roundSphere.Index) (x : Sph) :
    roundSphere.turn k x 1 0 = -roundSphere.turn k x 0 1 ∧
      roundSphere.turn k x 1 1 = roundSphere.turn k x 0 0 := by
  obtain ⟨h1, h2⟩ := Matrix.mem_specialOrthogonalGroup_iff.1 (roundSphere.turn_mem k x)
  have h3 := Matrix.mul_adjugate (roundSphere.turn k x)
  rw [h2, one_smul] at h3
  have h4 := left_inv_eq_right_inv (Matrix.mem_unitaryGroup_iff'.1 h1) h3
  rw [Matrix.adjugate_fin_two] at h4
  have h5 := congrFun (congrFun h4 0) 1
  have h6 := congrFun (congrFun h4 0) 0
  simp at h5 h6
  exact ⟨h5, h6.symm⟩

/-- **An affine coordinate of the projective line**, and the sections given by the basis. -/
theorem exists_hopfCoordinate : ∃ (φ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (c : ℂ → ℂ)
    (f : Fin 2 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ),
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ φ ∧ DenseRange φ ∧
    (∀ z, (φ z).1 = !₂[(1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2), 2 * z.re / (1 + ‖z‖ ^ 2),
      2 * z.im / (1 + ‖z‖ ^ 2)]) ∧
    (∀ z w : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓡 2) φ z w =
      (c z * w).re • roundSphere.frame 0 (φ z) + (c z * w).im • roundSphere.frame 1 (φ z)) ∧
    (∀ i, hopfLine.toMetricBundle.IsSmooth (f i) ∧ ∀ x, hopfLine.toMetricBundle.deriv 0 (f i) x =
      Complex.I * hopfLine.toMetricBundle.deriv 1 (f i) x) ∧
    ∀ z, ‖f 0 (φ z)‖ = (√(1 + ‖z‖ ^ 2))⁻¹ ∧ f 1 (φ z) = conj z * f 0 (φ z) := by
  refine ⟨disc 0, fun z => (roundSphere.turn (0 : Fin 2) (disc 0 z) 0 0 +
    roundSphere.turn (0 : Fin 2) (disc 0 z) 0 1 * Complex.I) *
      (⟪lineLift 0 z (lineBasis.vec 0), EuclideanSpace.single 1 1⟫_ℂ * height z),
    fun i => lineCover.linearSection finrank_euclideanSpace_fin (EuclideanSpace.single i 1),
    contMDiff_disc 0, ?_, fun z => by simp [disc, sgn], fun z w => ?_,
      fun i => ⟨ProjectiveCover.isSmooth_linearSection _, fun x => ?_⟩, fun z => ?_⟩
  · have := isConnected_iff_connectedSpace.1 (isConnected_sphere (E := EuclideanSpace ℝ (Fin 3))
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one)
    have : Nontrivial Sph := ⟨disc 0 0, disc 0 1, (injective_disc 0).ne zero_ne_one⟩
    refine (dense_compl_singleton (disc 1 0)).mono fun x hx => ?_
    have h1 : 1 + sgn 0 * x.1 0 ≠ 0 := fun h => hx (by
      have h2 : 1 + sgn 1 * x.1 0 = 2 := by
        simp [sgn] at h ⊢
        linarith
      have h3 := one_add_norm_coord_sq (i := 1) (x := x) (by rw [h2]; norm_num)
      rw [h2, div_self two_ne_zero, add_eq_left, sq_eq_zero_iff, norm_eq_zero] at h3
      rw [← disc_coord (i := 1) (x := x) (by rw [h2]; norm_num), h3]
      rfl)
    exact ⟨coord 0 x, disc_coord h1⟩
  · obtain ⟨h1, h2⟩ := turn_roundSphere (0 : Fin 2) (disc 0 z)
    rw [mfderiv_disc, Fin.sum_univ_two, discCoeff_eq, discCoeff_eq, h1, h2]
    refine congrArg₂ (fun a b : ℝ => a • roundSphere.frame 0 (disc 0 z) +
      b • roundSphere.frame 1 (disc 0 z)) ?_ ?_
    · simp [mirror]
      ring
    · simp [mirror]
      ring
  · set k := roundSphere.index x
    have hk : x ∈ lineCover.source k := roundSphere.mem_source_index x
    set F := hopfLine.toMetricBundle
    set s := lineCover.linearSection finrank_euclideanSpace_fin (EuclideanSpace.single i 1)
    have h1 (m : Fin 2) : ∑ j, roundSphere.turn k x m j • ((hopfLine.phase k x : ℂ) *
        F.deriv j s x) = ⟪lineCover.lift k x (lineBasis.vec m), EuclideanSpace.single i 1⟫_ℂ :=
      ProjectiveCover.read_gradient_linearSection hk (EuclideanSpace.single i 1) m
    have h2 := h1 0
    have h3 := h1 1
    rw [vec_one, map_smul, inner_smul_left, ← h2, Complex.conj_I, Fin.sum_univ_two,
      Fin.sum_univ_two] at h3
    obtain ⟨h4, h5⟩ := turn_roundSphere k x
    have h6 := (Matrix.mem_specialOrthogonalGroup_iff.1 (roundSphere.turn_mem k x)).2
    rw [Matrix.det_fin_two, h5, h4] at h6
    rw [h5, h4] at h3
    have h7 : (roundSphere.turn k x 0 0 + roundSphere.turn k x 0 1 * Complex.I : ℂ) ≠ 0 := by
      intro h
      have h8 := congrArg Complex.re h
      have h9 := congrArg Complex.im h
      simp at h8 h9
      simp [h8, h9] at h6
    have h8 : F.deriv 0 s x - Complex.I * F.deriv 1 s x = 0 := by
      refine (mul_eq_zero.1 (?_ : (hopfLine.phase k x : ℂ) * (roundSphere.turn k x 0 0 +
        roundSphere.turn k x 0 1 * Complex.I) * _ = 0)).resolve_left
          (mul_ne_zero (Circle.coe_ne_zero _) h7)
      simp only [Complex.real_smul] at h3
      push_cast at h3
      linear_combination -Complex.I * h3 +
        hopfLine.phase k x * roundSphere.turn k x 0 0 * F.deriv 0 s x * Complex.I_sq
    exact sub_eq_zero.1 h8
  · have hk : disc 0 z ∈ lineCover.source (0 : Fin 2) := one_add_sgn_disc 0 z
    have h1 (w : Two) : hopfLine.toMetricBundle.turn (0 : Fin 2) (disc 0 z)
        (lineCover.linearSection finrank_euclideanSpace_fin w (disc 0 z)) = ⟪unitVec 0 z, w⟫_ℂ := by
      refine (ProjectiveCover.read_linearSection hk w).trans (congrArg (⟪·, w⟫_ℂ) ?_)
      exact (lineLift_point 0 _).trans (congrArg (unitVec 0) (coord_disc 0 z))
    have h2 := h1 (EuclideanSpace.single 0 1)
    have h3 := h1 (EuclideanSpace.single 1 1)
    rw [EuclideanSpace.inner_single_right, one_mul] at h2 h3
    refine ⟨?_, ?_⟩
    · refine ((hopfLine.toMetricBundle.turn (0 : Fin 2) (disc 0 z)).norm_map _).symm.trans ?_
      rw [h2]
      simp [unitVec, affineVec, abs_of_pos (height_pos z)]
      rfl
    · apply (hopfLine.toMetricBundle.turn (0 : Fin 2) (disc 0 z)).injective
      refine h3.trans (Eq.trans ?_ ((congrArg (conj z * ·) h2).symm.trans (mul_left_comm _ _ _)))
      simp [unitVec, affineVec, mirror]
      ring

/-- **Two sections without common zeros** map the fibres to the lines which are the points. -/
theorem exists_hopfLine_pair : ∃ f : Fin 2 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ,
    (∀ i, hopfLine.toMetricBundle.IsSmooth (f i)) ∧ (∀ x, ∑ i, ‖f i x‖ ^ 2 = 1) ∧
      lineOf f = sphereLine := by
  have h1 (x : Sph) : ∃ (k : Fin 2) (c : Circle), 1 + sgn k * x.1 0 ≠ 0 ∧ ∀ i,
      c * lineCover.linearSection finrank_euclideanSpace_fin (EuclideanSpace.single i 1) x =
        conj (unitVec k (coord k x) i) := by
    obtain ⟨k, hk⟩ := lineCover.exists_mem_source x
    refine ⟨k, hopfLine.phase k x, hk, fun i => ?_⟩
    refine (ProjectiveCover.read_linearSection hk (EuclideanSpace.single i 1)).trans ?_
    rw [EuclideanSpace.inner_single_right, one_mul]
    exact congrArg (fun v : Two => conj (v i)) (lineLift_point k _)
  refine ⟨fun i => lineCover.linearSection finrank_euclideanSpace_fin (EuclideanSpace.single i 1),
    fun i => ProjectiveCover.isSmooth_linearSection _, fun x => ?_, ?_⟩
  · obtain ⟨k, c, -, hc⟩ := h1 x
    have h2 := norm_unitVec k (coord k x)
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq] at h2
    refine (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_).trans h2
    have h3 := congrArg norm (hc i)
    rwa [norm_mul, Circle.norm_coe, one_mul, RCLike.norm_conj] at h3
  · ext x a b
    obtain ⟨k, c, hk, hc⟩ := h1 x
    rw [← unitVec_mul_conj hk, ← hc, ← Complex.conj_conj (unitVec k (coord k x) a), ← hc, map_mul]
    show conj (lineCover.linearSection _ _ x) * lineCover.linearSection _ _ x = _
    linear_combination -(conj (lineCover.linearSection finrank_euclideanSpace_fin
      (EuclideanSpace.single a 1) x) * lineCover.linearSection finrank_euclideanSpace_fin
        (EuclideanSpace.single b 1) x) * conj_mul_circle c

end FurtherProofs.InstantonKnot
