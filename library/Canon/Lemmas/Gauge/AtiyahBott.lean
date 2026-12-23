/-
Quaternion-valued one-forms on a surface: the group of unit quaternions and its Lie algebra,
connections on the flat two-torus, and the integral of the wedge of two of them.
-/
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
import Canon.Lemmas.Gauge.ChernSimons.Euclidean
import Canon.Lemmas.Manifold.TorusFrame

/-!
# Quaternion-valued one-forms on the two-torus

The group `SU(2)` is the group of quaternions of norm one, Mathlib's `unitary ℍ[ℝ]`.  Its Lie
algebra is the space of quaternions with zero real part, on which the inner product of the
quaternions is the one for which `i`, `j`, `k` are orthonormal.

On the flat torus `ℝ² / ℤ²`, a closed connected oriented surface, this file computes the
integral of the wedge `B (α ∧ β)` of two one-forms, paired by a bilinear map `B`.

## Main results

* `Gauge.mem_unitary_quaternion_iff`, `Gauge.mem_lieAlgebra_unitary_quaternion_iff`,
  `Gauge.inner_quaternion_eq`: the unit quaternions, their Lie algebra and the inner product.
* `Gauge.integral_flatTorus_wedgeOne`: the integral over the torus of the wedge of two one-forms
  is the integral over the unit square of `B (α ∂₀) (β ∂₁) - B (α ∂₁) (β ∂₀)`.
* `Gauge.Connection.flatTorusQuaternion`: the connection `X dx + Y dy` with constant
  coefficients; `Gauge.integral_wedgeOne_flatTorusQuaternion`: for two of them the integral is
  `B X Y' - B Y X'`.
* `Gauge.Connection.flatTorusRotate`: the connection `v ↦ a (J v)` for the rotation `J` of the
  plane by a quarter of a turn; `Gauge.integral_wedgeOne_inner_flatTorusRotate_pos`: the
  integral of the wedge of `a` and its rotation, paired by the inner product, is positive
  unless `a` is zero.
-/

open scoped Manifold ContDiff Quaternion
open MeasureTheory Set

noncomputable section

namespace Gauge

section Quaternion

/-- The unitary quaternions are the quaternions of norm one. -/
theorem mem_unitary_quaternion_iff (q : ℍ[ℝ]) : q ∈ unitary ℍ[ℝ] ↔ ‖q‖ = 1 := by
  rw [Unitary.mem_iff, Quaternion.self_mul_star, Quaternion.star_mul_self,
    Quaternion.normSq_eq_norm_mul_self]
  constructor
  · rintro ⟨h, -⟩
    have h1 : ‖q‖ * ‖q‖ = 1 := Quaternion.coe_injective (by rw [h, Quaternion.coe_one])
    nlinarith [norm_nonneg q]
  · intro h
    rw [h]
    simp

/-- The Lie algebra of the group of quaternions of norm one is the space of quaternions with
zero real part, the span of `i`, `j`, `k`. -/
theorem mem_lieAlgebra_unitary_quaternion_iff (X : ℍ[ℝ]) :
    X ∈ lieAlgebra (unitary ℍ[ℝ]) ↔ X.re = 0 := by
  have key : ∀ t : ℝ, ‖NormedSpace.exp (t • X)‖ = Real.exp (t * X.re) := by
    intro t
    rw [Quaternion.norm_exp, Quaternion.re_smul, smul_eq_mul, ← Real.exp_eq_exp_ℝ,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  constructor
  · intro h
    have h1 := (mem_unitary_quaternion_iff _).1 (h 1)
    rw [key] at h1
    simpa using h1
  · intro h t
    rw [mem_unitary_quaternion_iff, key, h]
    simp

/-- The inner product of the quaternions in coordinates: `1`, `i`, `j`, `k` are orthonormal. -/
theorem inner_quaternion_eq (X Y : ℍ[ℝ]) :
    inner ℝ X Y = X.re * Y.re + X.imI * Y.imI + X.imJ * Y.imJ + X.imK * Y.imK := by
  rw [Quaternion.inner_def]
  simp

/-- For a quaternion `Y` with zero real part, the real part of the product `X Y` is minus the
inner product of `X` and `Y`. -/
theorem re_mul_quaternion_eq_neg_inner (X : ℍ[ℝ]) {Y : ℍ[ℝ]} (hY : Y.re = 0) :
    (X * Y).re = -inner ℝ X Y := by
  rw [inner_quaternion_eq]
  simp [hY]
  ring

/-- The quaternion `i`, the image of the complex number `i`, has zero real part. -/
theorem re_quaternion_I : ((Complex.I : ℂ) : ℍ[ℝ]).re = 0 := by
  simp

/-- The quaternion `i` has norm one: `(i, i) = 1`. -/
theorem inner_quaternion_I_self :
    inner ℝ ((Complex.I : ℂ) : ℍ[ℝ]) ((Complex.I : ℂ) : ℍ[ℝ]) = 1 := by
  rw [inner_quaternion_eq]
  simp

/-- The square of the quaternion `i` is `-1`. -/
theorem quaternion_I_mul_self : ((Complex.I : ℂ) : ℍ[ℝ]) * ((Complex.I : ℂ) : ℍ[ℝ]) = -1 := by
  ext <;> simp

end Quaternion

section Pairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [IsManifold I ∞ M] in
/-- The wedge of two one-forms paired by an inner product changes sign when the two forms are
exchanged. -/
theorem wedgeOne_innerSL_swap (α β : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V) :
    Manifold.wedgeOne I (innerSL ℝ) β α =
      fun x => (-1 : ℝ) • Manifold.wedgeOne I (innerSL ℝ) α β x := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  refine (Manifold.wedgeOne_apply_one (innerSL ℝ) β α x (v 0) (v 1)).trans ?_
  refine Eq.trans ?_ (congrArg (fun t : ℝ => (-1 : ℝ) • t)
    (Manifold.wedgeOne_apply_one (innerSL ℝ) α β x (v 0) (v 1))).symm
  show inner ℝ (β x ![v 0]) (α x ![v 1]) - inner ℝ (β x ![v 1]) (α x ![v 0]) =
    (-1 : ℝ) * (inner ℝ (α x ![v 0]) (β x ![v 1]) - inner ℝ (α x ![v 1]) (β x ![v 0]))
  linarith [real_inner_comm (α x ![v 1]) (β x ![v 0]), real_inner_comm (α x ![v 0]) (β x ![v 1])]

/-- The sum of two connections on the product `SU(2)`-bundle, the group being that of the
quaternions of norm one: the sum of their forms. -/
def Connection.addQuaternion (a b : Connection I M (unitary ℍ[ℝ])) :
    Connection I M (unitary ℍ[ℝ]) where
  toFun := a.toFun + b.toFun
  smooth' := a.smooth'.add b.smooth'
  mem_lieAlgebra' := fun x v => (mem_lieAlgebra_unitary_quaternion_iff _).2 (by
    have h1 := (mem_lieAlgebra_unitary_quaternion_iff _).1 (a.mem_lieAlgebra' x v)
    have h2 := (mem_lieAlgebra_unitary_quaternion_iff _).1 (b.mem_lieAlgebra' x v)
    show (a.toFun x v + b.toFun x v).re = 0
    rw [Quaternion.re_add, h1, h2, add_zero])

end Pairing

section Torus

open Manifold

variable {V₁ V₂ V₃ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup V₂]
  [NormedSpace ℝ V₂] [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]

/-- The standard frame of `ℝ²`. -/
theorem single_eq_vecCons_two :
    (fun i : Fin 2 => EuclideanSpace.single i (1 : ℝ)) =
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] := by
  funext i
  fin_cases i <;> rfl

/-- **The wedge of two one-forms on the two-torus.**  Let `α` and `β` be one-forms on the flat
torus `ℝ² / ℤ²` whose pull-backs to `ℝ²` are continuous, with values paired by a bilinear map
`B`.  The integral of `B (α ∧ β)` over the torus, with its standard orientation, is the integral
over the unit square of `B (α ∂₀) (β ∂₁) - B (α ∂₁) (β ∂₀)`, for the coordinate vectors `∂₀`,
`∂₁`. -/
theorem integral_flatTorus_wedgeOne (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    {α : (q : FlatTorus 2) → TangentSpace (𝓡 2) q [⋀^Fin 1]→L[ℝ] V₁}
    {β : (q : FlatTorus 2) → TangentSpace (𝓡 2) q [⋀^Fin 1]→L[ℝ] V₂}
    (hα : Continuous (FlatTorus.pullback α)) (hβ : Continuous (FlatTorus.pullback β)) :
    Manifold.integral (𝓡 2) (FlatTorus.orientation 2) (Manifold.wedgeOne (𝓡 2) B α β) =
      ∫ z in {z : EuclideanSpace ℝ (Fin 2) | ∀ i, z i ∈ Ico (0 : ℝ) 1},
        (B (FlatTorus.pullback α z ![EuclideanSpace.single 0 1])
            (FlatTorus.pullback β z ![EuclideanSpace.single 1 1]) -
          B (FlatTorus.pullback α z ![EuclideanSpace.single 1 1])
            (FlatTorus.pullback β z ![EuclideanSpace.single 0 1])) := by
  have hc : Continuous (FlatTorus.pullback (Manifold.wedgeOne (𝓡 2) B α β)) :=
    continuous_wedgeOneAt B hα hβ
  rw [Manifold.integral_flatTorus_of_continuous 2 hc]
  refine setIntegral_congr_fun (Manifold.measurableSet_unitCube 2) fun z _ => ?_
  rw [single_eq_vecCons_two]
  exact Manifold.wedgeOne_apply_one B α β (FlatTorus.proj z) _ _

/-- The linear map `v ↦ v₀ X + v₁ Y` on the plane. -/
def planeLinear (X Y : V₁) : EuclideanSpace ℝ (Fin 2) →L[ℝ] V₁ :=
  (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight X +
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight Y

/-- The value of the linear map `v ↦ v₀ X + v₁ Y`. -/
theorem planeLinear_apply (X Y : V₁) (v : EuclideanSpace ℝ (Fin 2)) :
    planeLinear X Y v = v 0 • X + v 1 • Y :=
  rfl

/-- For quaternions `X`, `Y` with zero real part, `v₀ X + v₁ Y` has zero real part. -/
theorem re_planeLinear {X Y : ℍ[ℝ]} (hX : X.re = 0) (hY : Y.re = 0)
    (v : EuclideanSpace ℝ (Fin 2)) : (planeLinear X Y v).re = 0 := by
  rw [planeLinear_apply]
  simp [hX, hY]

/-- The connection `X dx + Y dy` on the flat torus `ℝ² / ℤ²`, a connection on the product
`SU(2)`-bundle, with constant coefficients `X`, `Y` in the quaternions with zero real part. -/
def Connection.flatTorusQuaternion (X Y : ℍ[ℝ]) (hX : X.re = 0) (hY : Y.re = 0) :
    Connection (𝓡 2) (FlatTorus 2) (unitary ℍ[ℝ]) where
  toFun _ := ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 2)) ℍ[ℝ]
    (0 : Fin 1) (planeLinear X Y)
  smooth' := (FlatTorus.isSmoothForm_iff _).2 contDiff_const
  mem_lieAlgebra' := fun _ v =>
    (mem_lieAlgebra_unitary_quaternion_iff _).2 (re_planeLinear hX hY (v 0))

/-- The connection `X dx + Y dy` takes the value `v₀ X + v₁ Y` on the tangent vector `v`. -/
theorem Connection.flatTorusQuaternion_apply {X Y : ℍ[ℝ]} (hX : X.re = 0) (hY : Y.re = 0)
    (q : FlatTorus 2) (v : EuclideanSpace ℝ (Fin 2)) :
    (Connection.flatTorusQuaternion X Y hX hY).toFun q ![v] = v 0 • X + v 1 • Y :=
  rfl

/-- **Constant connections on the two-torus.**  For the connections `a = X dx + Y dy` and
`b = X' dx + Y' dy` with constant coefficients on the flat torus `ℝ² / ℤ²`, the integral of
`B (a ∧ b)` is `B X Y' - B Y X'`. -/
theorem integral_wedgeOne_flatTorusQuaternion [CompleteSpace V₃]
    (B : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] V₃) {X Y X' Y' : ℍ[ℝ]} (hX : X.re = 0) (hY : Y.re = 0)
    (hX' : X'.re = 0) (hY' : Y'.re = 0) :
    Manifold.integral (𝓡 2) (FlatTorus.orientation 2)
        (Manifold.wedgeOne (𝓡 2) B (Connection.flatTorusQuaternion X Y hX hY).toFun
          (Connection.flatTorusQuaternion X' Y' hX' hY').toFun) =
      B X Y' - B Y X' := by
  rw [integral_flatTorus_wedgeOne B (α := (Connection.flatTorusQuaternion X Y hX hY).toFun)
    (β := (Connection.flatTorusQuaternion X' Y' hX' hY').toFun) continuous_const
    continuous_const]
  have hpt : ∀ z : EuclideanSpace ℝ (Fin 2),
      B (FlatTorus.pullback (Connection.flatTorusQuaternion X Y hX hY).toFun z
            ![EuclideanSpace.single 0 1])
          (FlatTorus.pullback (Connection.flatTorusQuaternion X' Y' hX' hY').toFun z
            ![EuclideanSpace.single 1 1]) -
        B (FlatTorus.pullback (Connection.flatTorusQuaternion X Y hX hY).toFun z
            ![EuclideanSpace.single 1 1])
          (FlatTorus.pullback (Connection.flatTorusQuaternion X' Y' hX' hY').toFun z
            ![EuclideanSpace.single 0 1]) = B X Y' - B Y X' := by
    intro z
    show B (planeLinear X Y (EuclideanSpace.single 0 1))
          (planeLinear X' Y' (EuclideanSpace.single 1 1)) -
        B (planeLinear X Y (EuclideanSpace.single 1 1))
          (planeLinear X' Y' (EuclideanSpace.single 0 1)) = _
    simp [planeLinear_apply]
  rw [setIntegral_congr_fun (Manifold.measurableSet_unitCube 2) fun z _ => hpt z,
    setIntegral_const, measureReal_def, Manifold.volume_unitCube, ENNReal.toReal_one, one_smul]

/-- For the connections `i dx` and `i dy` on the flat torus `ℝ² / ℤ²`, the integral of
`B (i dx ∧ i dy)` is `B i i`. -/
theorem integral_wedgeOne_flatTorus_I_dx_I_dy [CompleteSpace V₃]
    (B : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] V₃) :
    Manifold.integral (𝓡 2) (FlatTorus.orientation 2)
        (Manifold.wedgeOne (𝓡 2) B
          (Connection.flatTorusQuaternion Complex.I 0 re_quaternion_I rfl).toFun
          (Connection.flatTorusQuaternion 0 Complex.I rfl re_quaternion_I).toFun) =
      B Complex.I Complex.I :=
  (integral_wedgeOne_flatTorusQuaternion B _ _ _ _).trans (by simp)

/-- For the connections `i dy` and `i dx` on the flat torus `ℝ² / ℤ²`, the integral of
`B (i dy ∧ i dx)` is `-B i i`. -/
theorem integral_wedgeOne_flatTorus_I_dy_I_dx [CompleteSpace V₃]
    (B : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] V₃) :
    Manifold.integral (𝓡 2) (FlatTorus.orientation 2)
        (Manifold.wedgeOne (𝓡 2) B
          (Connection.flatTorusQuaternion 0 Complex.I rfl re_quaternion_I).toFun
          (Connection.flatTorusQuaternion Complex.I 0 re_quaternion_I rfl).toFun) =
      -B Complex.I Complex.I :=
  (integral_wedgeOne_flatTorusQuaternion B _ _ _ _).trans (by simp)

/-- The rotation `J` of the plane by a quarter of a turn, with `J ∂₀ = -∂₁` and `J ∂₁ = ∂₀`. -/
def planeRotation : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  planeLinear (-EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)

/-- The rotation sends `∂₀` to `-∂₁`. -/
theorem planeRotation_single_zero :
    planeRotation (EuclideanSpace.single 0 1) = -EuclideanSpace.single 1 1 := by
  simp [planeRotation, planeLinear_apply]

/-- The rotation sends `∂₁` to `∂₀`. -/
theorem planeRotation_single_one :
    planeRotation (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 := by
  simp [planeRotation, planeLinear_apply]

/-- A one-form changes sign with its argument. -/
theorem map_vecCons_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E [⋀^Fin 1]→L[ℝ] V₁) (v : E) : f ![-v] = -f ![v] := by
  have h := f.map_update_smul ![v] 0 (-1 : ℝ) v
  have h1 : Function.update ![v] 0 ((-1 : ℝ) • v) = ![-v] := by
    funext i
    fin_cases i
    simp
  have h2 : Function.update ![v] 0 v = ![v] := by
    funext i
    fin_cases i
    simp
  rw [h1, h2] at h
  rw [h, neg_one_smul]

/-- A one-form on the plane which vanishes on the two coordinate vectors is zero. -/
theorem eq_zero_of_apply_single {f : EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] V₁}
    (h0 : f ![EuclideanSpace.single 0 1] = 0) (h1 : f ![EuclideanSpace.single 1 1] = 0) :
    f = 0 := by
  ext v
  have hv : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  have hw : v 0 = (v 0) 0 • EuclideanSpace.single 0 (1 : ℝ) +
      (v 0) 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  have hL : ∀ x, (ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 2)) V₁
      (0 : Fin 1)).symm f x = f ![x] := fun x =>
    congrArg f (funext fun i => by
      fin_cases i
      rfl)
  rw [hv, ← hL, hw, map_add, map_smul, map_smul, hL, hL, h0, h1]
  simp

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The rotation of a connection `a` on the flat torus `ℝ² / ℤ²`: the connection `v ↦ a (J v)`,
for the rotation `J` of the plane by a quarter of a turn. -/
def Connection.flatTorusRotate (a : Connection (𝓡 2) (FlatTorus 2) G) :
    Connection (𝓡 2) (FlatTorus 2) G where
  toFun q := ContinuousAlternatingMap.compContinuousLinearMapCLM planeRotation (a.toFun q)
  smooth' := by
    have h : ContDiff ℝ ∞ fun z =>
        ContinuousAlternatingMap.compContinuousLinearMapCLM (F := 𝔸) (ι := Fin 1) planeRotation
          (FlatTorus.pullback a.toFun z) :=
      (ContinuousLinearMap.contDiff _).comp ((FlatTorus.isSmoothForm_iff _).1 a.smooth')
    exact (FlatTorus.isSmoothForm_iff _).2 h
  mem_lieAlgebra' := fun q _ => a.mem_lieAlgebra' q _

/-- The rotated connection takes the value `a (J v)` on the tangent vector `v`. -/
theorem Connection.flatTorusRotate_apply (a : Connection (𝓡 2) (FlatTorus 2) G)
    (q : FlatTorus 2) (v : EuclideanSpace ℝ (Fin 2)) :
    (show EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] 𝔸 from a.flatTorusRotate.toFun q) ![v] =
      (show EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] 𝔸 from a.toFun q) ![planeRotation v] := by
  refine congrArg (show EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] 𝔸 from a.toFun q)
    (funext fun i => ?_)
  fin_cases i
  rfl

/-- The Haar measure of the torus is positive on nonempty open sets. -/
theorem isOpenPosMeasure_haar (d : ℕ) : (FlatTorus.haar d).IsOpenPosMeasure :=
  inferInstanceAs (Measure.IsOpenPosMeasure
    (Measure.pi fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle)))

/-- **The pairing is nondegenerate on the two-torus.**  For a connection `a` on the product
`SU(2)`-bundle over the flat torus `ℝ² / ℤ²` whose form is not zero, the integral of the wedge
of `a` and its rotation `v ↦ a (J v)`, paired by the inner product of the quaternions, is
positive: it is the integral of `|a ∂₀|² + |a ∂₁|²`. -/
theorem integral_wedgeOne_inner_flatTorusRotate_pos
    {a : Connection (𝓡 2) (FlatTorus 2) (unitary ℍ[ℝ])} (ha : a.toFun ≠ 0) :
    0 < Manifold.integral (𝓡 2) (FlatTorus.orientation 2)
      (Manifold.wedgeOne (𝓡 2) (innerSL ℝ) a.toFun a.flatTorusRotate.toFun) := by
  have hca : Continuous (FlatTorus.pullback a.toFun) :=
    ((FlatTorus.isSmoothForm_iff _).1 a.smooth').continuous
  have hcb : Continuous (FlatTorus.pullback a.flatTorusRotate.toFun) :=
    ((FlatTorus.isSmoothForm_iff _).1 a.flatTorusRotate.smooth').continuous
  rw [integral_flatTorus_wedgeOne (innerSL ℝ) hca hcb]
  let F : FlatTorus 2 → ℝ := fun q =>
    ‖(show EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℍ[ℝ] from a.toFun q)
        ![EuclideanSpace.single 0 1]‖ ^ 2 +
      ‖(show EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℍ[ℝ] from a.toFun q)
        ![EuclideanSpace.single 1 1]‖ ^ 2
  have hpt : ∀ z : EuclideanSpace ℝ (Fin 2),
      innerSL ℝ (FlatTorus.pullback a.toFun z ![EuclideanSpace.single 0 1])
          (FlatTorus.pullback a.flatTorusRotate.toFun z ![EuclideanSpace.single 1 1]) -
        innerSL ℝ (FlatTorus.pullback a.toFun z ![EuclideanSpace.single 1 1])
          (FlatTorus.pullback a.flatTorusRotate.toFun z ![EuclideanSpace.single 0 1]) =
      F (FlatTorus.proj z) := by
    intro z
    have h1 := a.flatTorusRotate_apply (FlatTorus.proj z) (EuclideanSpace.single 1 1)
    have h0 := a.flatTorusRotate_apply (FlatTorus.proj z) (EuclideanSpace.single 0 1)
    rw [planeRotation_single_one] at h1
    rw [planeRotation_single_zero, map_vecCons_neg] at h0
    show innerSL ℝ ((show EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℍ[ℝ] from
            a.toFun (FlatTorus.proj z)) ![EuclideanSpace.single 0 1])
          ((show EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℍ[ℝ] from
            a.flatTorusRotate.toFun (FlatTorus.proj z)) ![EuclideanSpace.single 1 1]) -
        innerSL ℝ ((show EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℍ[ℝ] from
            a.toFun (FlatTorus.proj z)) ![EuclideanSpace.single 1 1])
          ((show EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℍ[ℝ] from
            a.flatTorusRotate.toFun (FlatTorus.proj z)) ![EuclideanSpace.single 0 1]) = _
    rw [h1, h0, innerSL_apply_apply, innerSL_apply_apply, inner_neg_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, sub_neg_eq_add]
  rw [setIntegral_congr_fun (Manifold.measurableSet_unitCube 2) fun z _ => hpt z]
  have hFc : Continuous F := by
    refine FlatTorus.isQuotientMap_proj.continuous_iff.2 ?_
    have hev : ∀ v : Fin 1 → EuclideanSpace ℝ (Fin 2),
        Continuous fun z => FlatTorus.pullback a.toFun z v := fun v =>
      (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) ℍ[ℝ] v).continuous.comp hca
    exact ((hev _).norm.pow 2).add ((hev _).norm.pow 2)
  have hFnn : 0 ≤ F := fun q => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hFi : Integrable F (FlatTorus.haar 2) :=
    (FlatTorus.memLp_haar_of_continuous hFc 1).integrable le_rfl
  have hbox : ∫ z in {z : EuclideanSpace ℝ (Fin 2) | ∀ i, z i ∈ Ico (0 : ℝ) 1},
      F (FlatTorus.proj z) = ∫ q, F q ∂FlatTorus.haar 2 :=
    (FlatTorus.integral_haar_eq_integral_unitBox hFc.aestronglyMeasurable).symm
  rw [hbox, integral_pos_iff_support_of_nonneg hFnn hFi]
  have hne : (Function.support F).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Function.support_eq_empty_iff] at hemp
    apply ha
    funext q
    have hq : F q = 0 := congrFun hemp q
    have h0 : (show EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℍ[ℝ] from a.toFun q)
        ![EuclideanSpace.single 0 1] = 0 := by
      have : ‖(show EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℍ[ℝ] from a.toFun q)
          ![EuclideanSpace.single 0 1]‖ ^ 2 = 0 := by
        have h1 := sq_nonneg ‖(show EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℍ[ℝ] from a.toFun q)
          ![EuclideanSpace.single 0 1]‖
        have h2 := sq_nonneg ‖(show EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℍ[ℝ] from a.toFun q)
          ![EuclideanSpace.single 1 1]‖
        have h3 : ‖(show EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℍ[ℝ] from a.toFun q)
            ![EuclideanSpace.single 0 1]‖ ^ 2 +
          ‖(show EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℍ[ℝ] from a.toFun q)
            ![EuclideanSpace.single 1 1]‖ ^ 2 = 0 := hq
        linarith
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this)
    have h1 : (show EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℍ[ℝ] from a.toFun q)
        ![EuclideanSpace.single 1 1] = 0 := by
      have : ‖(show EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℍ[ℝ] from a.toFun q)
          ![EuclideanSpace.single 1 1]‖ ^ 2 = 0 := by
        have h1 := sq_nonneg ‖(show EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℍ[ℝ] from a.toFun q)
          ![EuclideanSpace.single 0 1]‖
        have h2 := sq_nonneg ‖(show EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℍ[ℝ] from a.toFun q)
          ![EuclideanSpace.single 1 1]‖
        have h3 : ‖(show EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℍ[ℝ] from a.toFun q)
            ![EuclideanSpace.single 0 1]‖ ^ 2 +
          ‖(show EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℍ[ℝ] from a.toFun q)
            ![EuclideanSpace.single 1 1]‖ ^ 2 = 0 := hq
        linarith
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this)
    exact eq_zero_of_apply_single h0 h1
  have := isOpenPosMeasure_haar 2
  exact hFc.isOpen_support.measure_pos _ hne

end Torus

end Gauge
