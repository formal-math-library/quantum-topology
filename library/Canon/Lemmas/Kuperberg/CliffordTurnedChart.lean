/-
A framing of the 3-sphere for the standard Heegaard diagram of genus one: charts which
straighten the Clifford torus.
-/
import Canon.Kuperberg.FramedDiagram
import Canon.Lemmas.Kuperberg.CliffordFrameDefs
import Canon.Lemmas.Manifold3.CliffordChart

/-!
# Charts of the 3-sphere which straighten the Clifford torus, with any centre and scale

For a point `(cos A₀, sin A₀, cos B₀, sin B₀) / √2` of the Clifford torus and a scale `κ > 0`, the
map

`(x, y, z) ↦ (cos φ cos A, cos φ sin A, sin φ cos B, sin φ sin B)`,

with `A = A₀ + 2 arctan (κ x)`, `B = B₀ + 2 arctan (κ y)` and `φ = π / 4 - arctan z / 2`, is a
smooth injective map of `ℝ³` into the sphere which preserves orientation, sends the plane `z = 0`
into the torus and the upper half space to the side `x₀² + x₁² > x₂² + x₃²`.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter Metric Module

namespace Kuperberg

/-! ### The rational circle -/

/-- The denominator of the rational parametrisation of the circle is positive. -/
private theorem cliffDen_pos (κ v : ℝ) : 0 < 1 + κ ^ 2 * v ^ 2 := by positivity

/-- The rational parametrisation stays on the circle through `(c, s)`. -/
private theorem cliffCos_sq_add_cliffSin_sq (c s κ v : ℝ) :
    cliffCos c s κ v ^ 2 + cliffSin c s κ v ^ 2 = c ^ 2 + s ^ 2 := by
  have h := (cliffDen_pos κ v).ne'
  unfold cliffCos cliffSin
  field_simp
  ring

/-- The cosine of the angle from `(c, s)` to the point of parameter `v`. -/
private theorem cliffCos_mul_add_cliffSin_mul {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (κ v : ℝ) :
    c * cliffCos c s κ v + s * cliffSin c s κ v = (1 - κ ^ 2 * v ^ 2) / (1 + κ ^ 2 * v ^ 2) := by
  have hD := (cliffDen_pos κ v).ne'
  unfold cliffCos cliffSin
  field_simp
  linear_combination (1 - κ ^ 2 * v ^ 2) * h

/-- The sine of the angle from `(c, s)` to the point of parameter `v`. -/
private theorem cliffSin_mul_sub_cliffCos_mul {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (κ v : ℝ) :
    c * cliffSin c s κ v - s * cliffCos c s κ v = 2 * κ * v / (1 + κ ^ 2 * v ^ 2) := by
  have hD := (cliffDen_pos κ v).ne'
  unfold cliffCos cliffSin
  field_simp
  linear_combination (2 * κ * v) * h

/-- The point of the rational circle determines the parameter. -/
private theorem cliff_parameter_eq {c s κ v w : ℝ} (h : c ^ 2 + s ^ 2 = 1) (hκ : κ ≠ 0)
    (hc : cliffCos c s κ v = cliffCos c s κ w) (hs : cliffSin c s κ v = cliffSin c s κ w) :
    v = w := by
  have key : ∀ u : ℝ, κ * u = (c * cliffSin c s κ u - s * cliffCos c s κ u) /
      (1 + (c * cliffCos c s κ u + s * cliffSin c s κ u)) := by
    intro u
    have hD := (cliffDen_pos κ u).ne'
    rw [cliffCos_mul_add_cliffSin_mul h, cliffSin_mul_sub_cliffCos_mul h]
    field_simp
    ring
  have hκvw : κ * v = κ * w := by rw [key v, key w, hc, hs]
  exact mul_left_cancel₀ hκ hκvw

/-- The derivative of the cosine of the rational circle along its parameter. -/
private theorem hasDerivAt_cliffCos_add (c s κ v : ℝ) :
    HasDerivAt (fun t : ℝ => cliffCos c s κ (v + t))
      (-(2 * κ / (1 + κ ^ 2 * v ^ 2)) * cliffSin c s κ v) 0 := by
  have hD := (cliffDen_pos κ v).ne'
  have h1 : HasDerivAt (fun t : ℝ => v + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add v
  have h2 : HasDerivAt (fun t : ℝ => (v + t) ^ 2) (2 * v) 0 := by
    simpa using h1.fun_pow 2
  have hN : HasDerivAt (fun t : ℝ => c * (1 - κ ^ 2 * (v + t) ^ 2) - s * (2 * κ * (v + t)))
      (c * (-(κ ^ 2 * (2 * v))) - s * (2 * κ * 1)) 0 :=
    (((h2.const_mul (κ ^ 2)).const_sub 1).const_mul c).sub ((h1.const_mul (2 * κ)).const_mul s)
  have hDen : HasDerivAt (fun t : ℝ => 1 + κ ^ 2 * (v + t) ^ 2) (κ ^ 2 * (2 * v)) 0 :=
    (h2.const_mul (κ ^ 2)).const_add 1
  have h := hN.div hDen (by simpa using hD)
  refine h.congr_deriv ?_
  unfold cliffSin
  simp only [add_zero]
  field_simp
  ring

/-- The derivative of the sine of the rational circle along its parameter. -/
private theorem hasDerivAt_cliffSin_add (c s κ v : ℝ) :
    HasDerivAt (fun t : ℝ => cliffSin c s κ (v + t))
      (2 * κ / (1 + κ ^ 2 * v ^ 2) * cliffCos c s κ v) 0 := by
  have hD := (cliffDen_pos κ v).ne'
  have h1 : HasDerivAt (fun t : ℝ => v + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add v
  have h2 : HasDerivAt (fun t : ℝ => (v + t) ^ 2) (2 * v) 0 := by
    simpa using h1.fun_pow 2
  have hN : HasDerivAt (fun t : ℝ => s * (1 - κ ^ 2 * (v + t) ^ 2) + c * (2 * κ * (v + t)))
      (s * (-(κ ^ 2 * (2 * v))) + c * (2 * κ * 1)) 0 :=
    (((h2.const_mul (κ ^ 2)).const_sub 1).const_mul s).add ((h1.const_mul (2 * κ)).const_mul c)
  have hDen : HasDerivAt (fun t : ℝ => 1 + κ ^ 2 * (v + t) ^ 2) (κ ^ 2 * (2 * v)) 0 :=
    (h2.const_mul (κ ^ 2)).const_add 1
  have h := hN.div hDen (by simpa using hD)
  refine h.congr_deriv ?_
  unfold cliffCos
  simp only [add_zero]
  field_simp
  ring

/-- The cosine of the rational circle is a smooth function of a coordinate. -/
private theorem contDiff_cliffCos_apply (c s κ : ℝ) (k : Fin 3) :
    ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => cliffCos c s κ (v k) := by
  have hp : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v k :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  unfold cliffCos
  exact ((contDiff_const.mul (contDiff_const.sub (contDiff_const.mul (hp.pow 2)))).sub
    (contDiff_const.mul (contDiff_const.mul hp))).div
      (contDiff_const.add (contDiff_const.mul (hp.pow 2))) fun v => (cliffDen_pos κ (v k)).ne'

/-- The sine of the rational circle is a smooth function of a coordinate. -/
private theorem contDiff_cliffSin_apply (c s κ : ℝ) (k : Fin 3) :
    ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => cliffSin c s κ (v k) := by
  have hp : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v k :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  unfold cliffSin
  exact ((contDiff_const.mul (contDiff_const.sub (contDiff_const.mul (hp.pow 2)))).add
    (contDiff_const.mul (contDiff_const.mul hp))).div
      (contDiff_const.add (contDiff_const.mul (hp.pow 2))) fun v => (cliffDen_pos κ (v k)).ne'

/-! ### The chart -/

/-- The chart centred at the point with angle coordinates `(cA, sA)`, `(cB, sB)` of the Clifford
torus, with scale `κ`, as a map into `ℝ⁴`. -/
noncomputable def turnedCliffordMap (cA sA cB sB κ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.cos (Manifold3.cliffordAngle (v 2)) * cliffCos cA sA κ (v 0),
    Real.cos (Manifold3.cliffordAngle (v 2)) * cliffSin cA sA κ (v 0),
    Real.sin (Manifold3.cliffordAngle (v 2)) * cliffCos cB sB κ (v 1),
    Real.sin (Manifold3.cliffordAngle (v 2)) * cliffSin cB sB κ (v 1)]

/-- The first coordinate of the chart. -/
private theorem turnedCliffordMap_apply_zero (cA sA cB sB κ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    turnedCliffordMap cA sA cB sB κ v 0 =
      Real.cos (Manifold3.cliffordAngle (v 2)) * cliffCos cA sA κ (v 0) := rfl

/-- The second coordinate of the chart. -/
private theorem turnedCliffordMap_apply_one (cA sA cB sB κ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    turnedCliffordMap cA sA cB sB κ v 1 =
      Real.cos (Manifold3.cliffordAngle (v 2)) * cliffSin cA sA κ (v 0) := rfl

/-- The third coordinate of the chart. -/
private theorem turnedCliffordMap_apply_two (cA sA cB sB κ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    turnedCliffordMap cA sA cB sB κ v 2 =
      Real.sin (Manifold3.cliffordAngle (v 2)) * cliffCos cB sB κ (v 1) := rfl

/-- The fourth coordinate of the chart. -/
private theorem turnedCliffordMap_apply_three (cA sA cB sB κ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    turnedCliffordMap cA sA cB sB κ v 3 =
      Real.sin (Manifold3.cliffordAngle (v 2)) * cliffSin cB sB κ (v 1) := rfl

/-- The first two coordinates of the chart lie on the circle of radius `cos φ`. -/
private theorem turnedCliffordMap_sq_add_lower {cA sA : ℝ} (hA : cA ^ 2 + sA ^ 2 = 1)
    (cB sB κ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    turnedCliffordMap cA sA cB sB κ v 0 ^ 2 + turnedCliffordMap cA sA cB sB κ v 1 ^ 2 =
      Real.cos (Manifold3.cliffordAngle (v 2)) ^ 2 := by
  have h2 := cliffCos_sq_add_cliffSin_sq cA sA κ (v 0)
  rw [hA] at h2
  rw [turnedCliffordMap_apply_zero, turnedCliffordMap_apply_one]
  linear_combination Real.cos (Manifold3.cliffordAngle (v 2)) ^ 2 * h2

/-- The last two coordinates of the chart lie on the circle of radius `sin φ`. -/
private theorem turnedCliffordMap_sq_add_upper (cA sA : ℝ) {cB sB : ℝ}
    (hB : cB ^ 2 + sB ^ 2 = 1) (κ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    turnedCliffordMap cA sA cB sB κ v 2 ^ 2 + turnedCliffordMap cA sA cB sB κ v 3 ^ 2 =
      Real.sin (Manifold3.cliffordAngle (v 2)) ^ 2 := by
  have h2 := cliffCos_sq_add_cliffSin_sq cB sB κ (v 1)
  rw [hB] at h2
  rw [turnedCliffordMap_apply_two, turnedCliffordMap_apply_three]
  linear_combination Real.sin (Manifold3.cliffordAngle (v 2)) ^ 2 * h2

/-- The chart takes its values in the unit sphere. -/
theorem norm_turnedCliffordMap {cA sA cB sB : ℝ} (hA : cA ^ 2 + sA ^ 2 = 1)
    (hB : cB ^ 2 + sB ^ 2 = 1) (κ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖turnedCliffordMap cA sA cB sB κ v‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]
  have h1 := Real.cos_sq_add_sin_sq (Manifold3.cliffordAngle (v 2))
  have h2 := turnedCliffordMap_sq_add_lower hA cB sB κ v
  have h3 := turnedCliffordMap_sq_add_upper cA sA hB κ v
  linarith

/-- The chart as a map into the 3-sphere. -/
noncomputable def turnedCliffordChart {cA sA cB sB : ℝ} (hA : cA ^ 2 + sA ^ 2 = 1)
    (hB : cB ^ 2 + sB ^ 2 = 1) (κ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨turnedCliffordMap cA sA cB sB κ v,
    mem_sphere_zero_iff_norm.2 (norm_turnedCliffordMap hA hB κ v)⟩

/-- The chart is smooth as a map into `ℝ⁴`. -/
private theorem contDiff_turnedCliffordMap (cA sA cB sB κ : ℝ) :
    ContDiff ℝ ∞ (turnedCliffordMap cA sA cB sB κ) := by
  rw [contDiff_euclidean]
  intro i
  have hp : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hφ : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) =>
      Manifold3.cliffordAngle (v 2) := by
    unfold Manifold3.cliffordAngle
    exact contDiff_const.sub (hp.arctan.div_const 2)
  fin_cases i
  · exact hφ.cos.mul (contDiff_cliffCos_apply cA sA κ 0)
  · exact hφ.cos.mul (contDiff_cliffSin_apply cA sA κ 0)
  · exact hφ.sin.mul (contDiff_cliffCos_apply cB sB κ 1)
  · exact hφ.sin.mul (contDiff_cliffSin_apply cB sB κ 1)

/-- The chart is differentiable as a map into `ℝ⁴`. -/
private theorem differentiableAt_turnedCliffordMap (cA sA cB sB κ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (turnedCliffordMap cA sA cB sB κ) v :=
  ((contDiff_turnedCliffordMap cA sA cB sB κ).differentiable (by simp)).differentiableAt

/-- The chart is smooth as a map into the sphere. -/
private theorem contMDiff_turnedCliffordChart {cA sA cB sB : ℝ} (hA : cA ^ 2 + sA ^ 2 = 1)
    (hB : cB ^ 2 + sB ^ 2 = 1) (κ : ℝ) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (turnedCliffordChart hA hB κ) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact ContMDiff.codRestrict_sphere (n := 3)
    (contMDiff_iff_contDiff.2 (contDiff_turnedCliffordMap cA sA cB sB κ))
    fun v => mem_sphere_zero_iff_norm.2 (norm_turnedCliffordMap hA hB κ v)

/-- The chart is injective as a map into `ℝ⁴`, for a nonzero scale. -/
private theorem turnedCliffordMap_injective {cA sA cB sB : ℝ} (hA : cA ^ 2 + sA ^ 2 = 1)
    (hB : cB ^ 2 + sB ^ 2 = 1) {κ : ℝ} (hκ : κ ≠ 0) :
    Function.Injective (turnedCliffordMap cA sA cB sB κ) := by
  intro v w h
  have hc : Real.cos (Manifold3.cliffordAngle (v 2)) =
      Real.cos (Manifold3.cliffordAngle (w 2)) := by
    have h1 := turnedCliffordMap_sq_add_lower hA cB sB κ v
    have h2 := turnedCliffordMap_sq_add_lower hA cB sB κ w
    rw [h] at h1
    exact (pow_left_inj₀ (Manifold3.cos_cliffordAngle_pos _).le
      (Manifold3.cos_cliffordAngle_pos _).le two_ne_zero).1 (h1.symm.trans h2)
  have hπ := Real.pi_pos
  have hφ : Manifold3.cliffordAngle (v 2) = Manifold3.cliffordAngle (w 2) :=
    Real.injOn_cos
      ⟨(Manifold3.cliffordAngle_pos _).le, by linarith [Manifold3.cliffordAngle_lt (v 2)]⟩
      ⟨(Manifold3.cliffordAngle_pos _).le, by linarith [Manifold3.cliffordAngle_lt (w 2)]⟩ hc
  have h2 : v 2 = w 2 := by
    unfold Manifold3.cliffordAngle at hφ
    exact Real.arctan_injective (by linarith)
  have hc0 := (Manifold3.cos_cliffordAngle_pos (w 2)).ne'
  have hs0 := (Manifold3.sin_cliffordAngle_pos (w 2)).ne'
  have e0 : turnedCliffordMap cA sA cB sB κ v 0 = turnedCliffordMap cA sA cB sB κ w 0 := by
    rw [h]
  have e1 : turnedCliffordMap cA sA cB sB κ v 1 = turnedCliffordMap cA sA cB sB κ w 1 := by
    rw [h]
  have e2 : turnedCliffordMap cA sA cB sB κ v 2 = turnedCliffordMap cA sA cB sB κ w 2 := by
    rw [h]
  have e3 : turnedCliffordMap cA sA cB sB κ v 3 = turnedCliffordMap cA sA cB sB κ w 3 := by
    rw [h]
  rw [turnedCliffordMap_apply_zero, turnedCliffordMap_apply_zero, hφ] at e0
  rw [turnedCliffordMap_apply_one, turnedCliffordMap_apply_one, hφ] at e1
  rw [turnedCliffordMap_apply_two, turnedCliffordMap_apply_two, hφ] at e2
  rw [turnedCliffordMap_apply_three, turnedCliffordMap_apply_three, hφ] at e3
  have h0 : v 0 = w 0 :=
    cliff_parameter_eq hA hκ (mul_left_cancel₀ hc0 e0) (mul_left_cancel₀ hc0 e1)
  have h1 : v 1 = w 1 :=
    cliff_parameter_eq hB hκ (mul_left_cancel₀ hs0 e2) (mul_left_cancel₀ hs0 e3)
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The first partial derivative of the chart. -/
private theorem fderiv_turnedCliffordMap_single_zero (cA sA cB sB κ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (turnedCliffordMap cA sA cB sB κ) v (EuclideanSpace.single 0 1) =
      !₂[Real.cos (Manifold3.cliffordAngle (v 2)) *
          (-(2 * κ / (1 + κ ^ 2 * v 0 ^ 2)) * cliffSin cA sA κ (v 0)),
        Real.cos (Manifold3.cliffordAngle (v 2)) *
          (2 * κ / (1 + κ ^ 2 * v 0 ^ 2) * cliffCos cA sA κ (v 0)), 0, 0] := by
  have hd := differentiableAt_turnedCliffordMap cA sA cB sB κ v
  ext i
  fin_cases i
  · refine Manifold3.fderiv_single_apply_eq hd 0 0 ?_
    refine ((hasDerivAt_cliffCos_add cA sA κ (v 0)).const_mul
      (Real.cos (Manifold3.cliffordAngle (v 2)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
    simp [turnedCliffordMap_apply_zero]
  · refine Manifold3.fderiv_single_apply_eq hd 0 1 ?_
    refine ((hasDerivAt_cliffSin_add cA sA κ (v 0)).const_mul
      (Real.cos (Manifold3.cliffordAngle (v 2)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
    simp [turnedCliffordMap_apply_one]
  · refine Manifold3.fderiv_single_apply_eq hd 0 2 ?_
    refine (hasDerivAt_const (0 : ℝ)
      (turnedCliffordMap cA sA cB sB κ v 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
    simp [turnedCliffordMap_apply_two]
  · refine Manifold3.fderiv_single_apply_eq hd 0 3 ?_
    refine (hasDerivAt_const (0 : ℝ)
      (turnedCliffordMap cA sA cB sB κ v 3)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
    simp [turnedCliffordMap_apply_three]

/-- The second partial derivative of the chart. -/
private theorem fderiv_turnedCliffordMap_single_one (cA sA cB sB κ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (turnedCliffordMap cA sA cB sB κ) v (EuclideanSpace.single 1 1) =
      !₂[0, 0, Real.sin (Manifold3.cliffordAngle (v 2)) *
          (-(2 * κ / (1 + κ ^ 2 * v 1 ^ 2)) * cliffSin cB sB κ (v 1)),
        Real.sin (Manifold3.cliffordAngle (v 2)) *
          (2 * κ / (1 + κ ^ 2 * v 1 ^ 2) * cliffCos cB sB κ (v 1))] := by
  have hd := differentiableAt_turnedCliffordMap cA sA cB sB κ v
  ext i
  fin_cases i
  · refine Manifold3.fderiv_single_apply_eq hd 1 0 ?_
    refine (hasDerivAt_const (0 : ℝ)
      (turnedCliffordMap cA sA cB sB κ v 0)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
    simp [turnedCliffordMap_apply_zero]
  · refine Manifold3.fderiv_single_apply_eq hd 1 1 ?_
    refine (hasDerivAt_const (0 : ℝ)
      (turnedCliffordMap cA sA cB sB κ v 1)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
    simp [turnedCliffordMap_apply_one]
  · refine Manifold3.fderiv_single_apply_eq hd 1 2 ?_
    refine ((hasDerivAt_cliffCos_add cB sB κ (v 1)).const_mul
      (Real.sin (Manifold3.cliffordAngle (v 2)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
    simp [turnedCliffordMap_apply_two]
  · refine Manifold3.fderiv_single_apply_eq hd 1 3 ?_
    refine ((hasDerivAt_cliffSin_add cB sB κ (v 1)).const_mul
      (Real.sin (Manifold3.cliffordAngle (v 2)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
    simp [turnedCliffordMap_apply_three]

/-- The third partial derivative of the chart. -/
private theorem fderiv_turnedCliffordMap_single_two (cA sA cB sB κ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (turnedCliffordMap cA sA cB sB κ) v (EuclideanSpace.single 2 1) =
      !₂[Real.sin (Manifold3.cliffordAngle (v 2)) * (1 / (1 + v 2 ^ 2) / 2) *
          cliffCos cA sA κ (v 0),
        Real.sin (Manifold3.cliffordAngle (v 2)) * (1 / (1 + v 2 ^ 2) / 2) *
          cliffSin cA sA κ (v 0),
        -Real.cos (Manifold3.cliffordAngle (v 2)) * (1 / (1 + v 2 ^ 2) / 2) *
          cliffCos cB sB κ (v 1),
        -Real.cos (Manifold3.cliffordAngle (v 2)) * (1 / (1 + v 2 ^ 2) / 2) *
          cliffSin cB sB κ (v 1)] := by
  have hd := differentiableAt_turnedCliffordMap cA sA cB sB κ v
  ext i
  fin_cases i
  · refine Manifold3.fderiv_single_apply_eq hd 2 0 ?_
    refine ((Manifold3.hasDerivAt_cos_cliffordAngle_add (v 2)).mul_const
      (cliffCos cA sA κ (v 0))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
    simp [turnedCliffordMap_apply_zero]
  · refine Manifold3.fderiv_single_apply_eq hd 2 1 ?_
    refine ((Manifold3.hasDerivAt_cos_cliffordAngle_add (v 2)).mul_const
      (cliffSin cA sA κ (v 0))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
    simp [turnedCliffordMap_apply_one]
  · refine Manifold3.fderiv_single_apply_eq hd 2 2 ?_
    refine ((Manifold3.hasDerivAt_sin_cliffordAngle_add (v 2)).mul_const
      (cliffCos cB sB κ (v 1))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
    simp [turnedCliffordMap_apply_two]
  · refine Manifold3.fderiv_single_apply_eq hd 2 3 ?_
    refine ((Manifold3.hasDerivAt_sin_cliffordAngle_add (v 2)).mul_const
      (cliffSin cB sB κ (v 1))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
    simp [turnedCliffordMap_apply_three]

/-- The chart preserves orientation, for the standard orientations of `ℝ³` and of the 3-sphere
and a positive scale. -/
private theorem turnedCliffordChart_preserves {cA sA cB sB : ℝ} (hA : cA ^ 2 + sA ^ 2 = 1)
    (hB : cB ^ 2 + sB ^ 2 = 1) {κ : ℝ} (hκ : 0 < κ) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3)
      (turnedCliffordChart hA hB κ) := by
  intro v
  have hf : MDifferentiableAt (𝓡 3) (𝓡 3) (turnedCliffordChart hA hB κ) v :=
    (contMDiff_turnedCliffordChart hA hB κ).mdifferentiableAt (by simp)
  rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 3 hf]
  have hcons : (Fin.cons
      ((turnedCliffordChart hA hB κ v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4))
      (fun j : Fin 3 => fderiv ℝ (fun y =>
          ((turnedCliffordChart hA hB κ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
            EuclideanSpace ℝ (Fin 4))) v (EuclideanSpace.single j (1 : ℝ))) :
        Fin 4 → EuclideanSpace ℝ (Fin 4)) =
      ![turnedCliffordMap cA sA cB sB κ v,
        fderiv ℝ (turnedCliffordMap cA sA cB sB κ) v (EuclideanSpace.single 0 1),
        fderiv ℝ (turnedCliffordMap cA sA cB sB κ) v (EuclideanSpace.single 1 1),
        fderiv ℝ (turnedCliffordMap cA sA cB sB κ) v (EuclideanSpace.single 2 1)] := by
    ext j : 1
    fin_cases j <;> rfl
  rw [hcons, Manifold3.det_basisFun_fin_four, fderiv_turnedCliffordMap_single_zero,
    fderiv_turnedCliffordMap_single_one, fderiv_turnedCliffordMap_single_two]
  simp only [turnedCliffordMap_apply_zero, turnedCliffordMap_apply_one,
    turnedCliffordMap_apply_two, turnedCliffordMap_apply_three]
  simp
  have hcf := Manifold3.cos_cliffordAngle_pos (v 2)
  have hsf := Manifold3.sin_cliffordAngle_pos (v 2)
  have hDA : 0 < 2 * κ / (1 + κ ^ 2 * v 0 ^ 2) := by positivity
  have hDB : 0 < 2 * κ / (1 + κ ^ 2 * v 1 ^ 2) := by positivity
  have hF : 0 < (1 + v 2 ^ 2)⁻¹ / 2 := by positivity
  have ha := cliffCos_sq_add_cliffSin_sq cA sA κ (v 0)
  have hb := cliffCos_sq_add_cliffSin_sq cB sB κ (v 1)
  have hc := Real.cos_sq_add_sin_sq (Manifold3.cliffordAngle (v 2))
  rw [hA] at ha
  rw [hB] at hb
  refine lt_of_lt_of_eq (?_ : 0 <
    (Real.cos (Manifold3.cliffordAngle (v 2)) * Real.sin (Manifold3.cliffordAngle (v 2))) *
    (cliffCos cA sA κ (v 0) ^ 2 + cliffSin cA sA κ (v 0) ^ 2) *
    (cliffCos cB sB κ (v 1) ^ 2 + cliffSin cB sB κ (v 1) ^ 2) *
    (Real.cos (Manifold3.cliffordAngle (v 2)) ^ 2 +
      Real.sin (Manifold3.cliffordAngle (v 2)) ^ 2) *
    (2 * κ / (1 + κ ^ 2 * v 0 ^ 2)) * (2 * κ / (1 + κ ^ 2 * v 1 ^ 2)) *
    ((1 + v 2 ^ 2)⁻¹ / 2)) (by ring)
  rw [ha, hb, hc]
  simp only [mul_one]
  exact mul_pos (mul_pos (mul_pos (mul_pos hcf hsf) hDA) hDB) hF

/-- The height of a point of the chart: `v₂ / √(1 + v₂²)`. -/
private theorem cliffordHeight_turnedCliffordChart {cA sA cB sB : ℝ} (hA : cA ^ 2 + sA ^ 2 = 1)
    (hB : cB ^ 2 + sB ^ 2 = 1) (κ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    cliffordHeight (turnedCliffordChart hA hB κ v) = v 2 / √(1 + v 2 ^ 2) := by
  have h1 := turnedCliffordMap_sq_add_lower hA cB sB κ v
  have h2 := turnedCliffordMap_sq_add_upper cA sA hB κ v
  have h3 : cliffordHeight (turnedCliffordChart hA hB κ v) =
      Real.cos (Manifold3.cliffordAngle (v 2)) ^ 2 -
        Real.sin (Manifold3.cliffordAngle (v 2)) ^ 2 := by
    rw [← h1, ← h2]
    simp only [cliffordHeight, turnedCliffordChart]
    ring
  have h4 : 2 * Manifold3.cliffordAngle (v 2) = π / 2 - Real.arctan (v 2) := by
    unfold Manifold3.cliffordAngle
    ring
  have h5 : Real.sin (Real.arctan (v 2)) = Real.cos (2 * Manifold3.cliffordAngle (v 2)) := by
    rw [h4, Real.cos_pi_div_two_sub]
  rw [h3, ← Real.sin_arctan, h5, Real.cos_two_mul, Real.sin_sq]
  ring

/-- The chart straightens the Clifford torus, with the side `x₀² + x₁² > x₂² + x₃²` above. -/
theorem isSurfaceChart_turnedCliffordChart {cA sA cB sB : ℝ} (hA : cA ^ 2 + sA ^ 2 = 1)
    (hB : cB ^ 2 + sB ^ 2 = 1) {κ : ℝ} (hκ : 0 < κ) :
    IsSurfaceChart (Manifold.sphereOrientation 3) cliffordHeight
      (turnedCliffordChart hA hB κ) := by
  refine ⟨contMDiff_turnedCliffordChart hA hB κ, fun v w h =>
    turnedCliffordMap_injective hA hB hκ.ne' (congrArg Subtype.val h),
    turnedCliffordChart_preserves hA hB hκ, fun v => ?_⟩
  have hD : 0 < √(1 + v 2 ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [cliffordHeight_turnedCliffordChart]
  rcases lt_trichotomy (v 2) 0 with h | h | h
  · rw [sign_neg h, sign_neg (div_neg_of_neg_of_pos h hD)]
  · rw [h]
    simp
  · rw [sign_pos h, sign_pos (div_pos h hD)]

/-- On the plane `v₂ = 0` the chart is the rational parametrisation of the torus. -/
theorem turnedCliffordMap_of_apply_two_eq_zero (cA sA cB sB κ : ℝ)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 = 0) :
    turnedCliffordMap cA sA cB sB κ v =
      !₂[cliffCos cA sA κ (v 0) / √2, cliffSin cA sA κ (v 0) / √2,
        cliffCos cB sB κ (v 1) / √2, cliffSin cB sB κ (v 1) / √2] := by
  ext i
  fin_cases i <;>
    simp [turnedCliffordMap, hv, Manifold3.cliffordAngle_zero, Real.cos_pi_div_four,
      Real.sin_pi_div_four, Manifold3.sqrt_two_div_two] <;> ring

/-- The derivative of the chart, seen in `ℝ⁴`, is the derivative of the map into `ℝ⁴`. -/
private theorem mvfderiv_coe_mfderiv_turnedCliffordChart {cA sA cB sB : ℝ}
    (hA : cA ^ 2 + sA ^ 2 = 1) (hB : cB ^ 2 + sB ^ 2 = 1) (κ : ℝ)
    (v e : EuclideanSpace ℝ (Fin 3)) :
    mvfderiv (𝓡 3)
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
        (turnedCliffordChart hA hB κ v)
        (mfderiv (𝓡 3) (𝓡 3) (turnedCliffordChart hA hB κ) v e) =
      fderiv ℝ (turnedCliffordMap cA sA cB sB κ) v e :=
  (Manifold.fderiv_coe_sphere_comp_apply 3
    ((contMDiff_turnedCliffordChart hA hB κ).mdifferentiableAt (by simp) :
      MDifferentiableAt (𝓡 3) (𝓡 3) (turnedCliffordChart hA hB κ) v) e).symm

/-- The first coordinate direction of the chart at a point of the plane `v₂ = 0`, in `ℝ⁴`: a
positive multiple of the direction of the first angle of the torus. -/
theorem mvfderiv_coe_mfderiv_turnedCliffordChart_single_zero {cA sA cB sB : ℝ}
    (hA : cA ^ 2 + sA ^ 2 = 1) (hB : cB ^ 2 + sB ^ 2 = 1) (κ : ℝ)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 = 0) :
    mvfderiv (𝓡 3)
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
        (turnedCliffordChart hA hB κ v)
        (mfderiv (𝓡 3) (𝓡 3) (turnedCliffordChart hA hB κ) v (EuclideanSpace.single 0 (1 : ℝ))) =
      (2 * κ / (1 + κ ^ 2 * v 0 ^ 2)) •
        (!₂[-cliffSin cA sA κ (v 0) / √2, cliffCos cA sA κ (v 0) / √2, 0, 0] :
          EuclideanSpace ℝ (Fin 4)) +
        (0 : ℝ) • (!₂[0, 0, -cliffSin cB sB κ (v 1) / √2, cliffCos cB sB κ (v 1) / √2] :
          EuclideanSpace ℝ (Fin 4)) := by
  rw [mvfderiv_coe_mfderiv_turnedCliffordChart, fderiv_turnedCliffordMap_single_zero]
  ext i
  fin_cases i <;>
    simp [hv, Manifold3.cliffordAngle_zero, Real.cos_pi_div_four,
      Manifold3.sqrt_two_div_two] <;> ring

/-- The second coordinate direction of the chart at a point of the plane `v₂ = 0`, in `ℝ⁴`: a
positive multiple of the direction of the second angle of the torus. -/
theorem mvfderiv_coe_mfderiv_turnedCliffordChart_single_one {cA sA cB sB : ℝ}
    (hA : cA ^ 2 + sA ^ 2 = 1) (hB : cB ^ 2 + sB ^ 2 = 1) (κ : ℝ)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 = 0) :
    mvfderiv (𝓡 3)
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
        (turnedCliffordChart hA hB κ v)
        (mfderiv (𝓡 3) (𝓡 3) (turnedCliffordChart hA hB κ) v (EuclideanSpace.single 1 (1 : ℝ))) =
      (0 : ℝ) • (!₂[-cliffSin cA sA κ (v 0) / √2, cliffCos cA sA κ (v 0) / √2, 0, 0] :
          EuclideanSpace ℝ (Fin 4)) +
        (2 * κ / (1 + κ ^ 2 * v 1 ^ 2)) •
          (!₂[0, 0, -cliffSin cB sB κ (v 1) / √2, cliffCos cB sB κ (v 1) / √2] :
            EuclideanSpace ℝ (Fin 4)) := by
  rw [mvfderiv_coe_mfderiv_turnedCliffordChart, fderiv_turnedCliffordMap_single_one]
  ext i
  fin_cases i <;>
    simp [hv, Manifold3.cliffordAngle_zero, Real.sin_pi_div_four,
      Manifold3.sqrt_two_div_two] <;> ring

end Kuperberg
