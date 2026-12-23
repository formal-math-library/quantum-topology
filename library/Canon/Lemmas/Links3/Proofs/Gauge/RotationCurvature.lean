/-
The curvature of a connection with values in the rotations of three-space, in its two versions.
-/
import Canon.Lemmas.Manifold.AlgebraConnection.Curvature
import Canon.Lemmas.Manifold.DifferentialForm.CompLinear
import Canon.Lemmas.Manifold3.KKT.Anomaly.TwistedForm

/-!
# The curvature of an `𝔰𝔬(3)`-connection, by the cross product and by the product of operators

The proof of the theorem of Kuperberg and Thurston computes with an `𝔰𝔬(3)`-connection as a
one-form `a` with values in three-space, whose curvature is `da + a × a`, from the value and the
exterior derivative of `a` at one point.  The official curvature is that of a connection `Ω` with
values in a topological algebra, `dΩ + Ω ∧ Ω`.  A vector `x` is the operator `y ↦ x × y`, and the
curvature of the proof is the official one for the connections with values in these operators.

## Main definitions

* `crossOperator`: the operator of a vector.
* `ofForm`: the connection of a one-form with values in three-space.

## Main results

* `curvature_eq_crossOperator`: the official curvature is the operator of that of the proof.
* `exists_connection_curvature_eq`: every value and every alternating exterior derivative occur.
-/

open scoped Manifold ContDiff
open Manifold Manifold3.KKT

noncomputable section

namespace Published3.Links.RotationCurvature

/-- The vector `x` of three-space as the operator `y ↦ x × y`. -/
def crossOperator : R3 →L[ℝ] R3 →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ cross)

theorem crossOperator_apply (x y : R3) : crossOperator x y = cross x y := rfl

/-- A vector is determined by its operator. -/
theorem crossOperator_injective : Function.Injective crossOperator := by
  refine (injective_iff_map_eq_zero _).2 fun x h => ?_
  have h0 := DFunLike.congr_fun h (EuclideanSpace.single 0 1)
  have h1 := DFunLike.congr_fun h (EuclideanSpace.single 1 1)
  ext i
  fin_cases i
  · simpa [crossOperator_apply, cross_apply] using congrArg (fun v : R3 => v 2) h1
  · simpa [crossOperator_apply, cross_apply] using congrArg (fun v : R3 => v 2) h0
  · simpa [crossOperator_apply, cross_apply] using congrArg (fun v : R3 => v 1) h0

/-- The operator of a cross product is the commutator of the operators. -/
theorem crossOperator_cross (x y : R3) :
    crossOperator (cross x y) =
      crossOperator x * crossOperator y - crossOperator y * crossOperator x := by
  ext z i
  simp only [sub_apply, mul_apply_eq_comp, crossOperator_apply, cross_apply]
  fin_cases i <;> simp <;> ring

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {a : (x : X) → TangentSpace I x [⋀^Fin 1]→L[ℝ] R3}

/-- The connection with values in the operators of vectors that a smooth one-form with values in
three-space gives. -/
def ofForm (ha : IsSmoothForm I a) : AlgebraValuedConnection I X (R3 →L[ℝ] R3) where
  toFun x := crossOperator.compContinuousAlternatingMap (a x)
  smooth' := contDiffOnTVS_oneFormInChart_comp
    ((contDiffOnTVS_oneFormInChart_iff_isSmoothForm a).2 ha) crossOperator

/-- **The two curvatures agree.** Let `A` be the value at `x` of a smooth one-form `a` with values
in three-space and `dA` its exterior derivative at `x`, by components. The official curvature at
`x` of the connection of `a` is the operator of the curvature that the proof takes of `A` and
`dA`. -/
theorem curvature_eq_crossOperator (ha : IsSmoothForm I a) (x : X)
    {A : TangentSpace I x →ₗ[ℝ] R3} {dA : Fin 3 → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ}
    (hA : ∀ v, A v = a x ![v]) (hdA : ∀ i u v, dA i u v = extDeriv I a x ![u, v] i)
    (u v : TangentSpace I x) :
    (ofForm ha).curvature x ![u, v] =
      crossOperator (WithLp.toLp 2 fun i => curvature A dA i u v) := by
  have hs : IsSmoothForm I (ofForm ha).toFun :=
    (contDiffOnTVS_oneFormInChart_iff_isSmoothForm _).1 (ofForm ha).smooth'
  have hd : extDeriv I (ofForm ha).toFun x ![u, v] = crossOperator (extDeriv I a x ![u, v]) :=
    congrArg (fun ζ : E [⋀^Fin 2]→L[ℝ] (R3 →L[ℝ] R3) => ζ ![u, v])
      (extDeriv_comp_continuousLinearMap crossOperator ha x)
  have hv : (WithLp.toLp 2 fun i => curvature A dA i u v) =
      extDeriv I a x ![u, v] + cross (a x ![u]) (a x ![v]) := by
    ext i
    rw [PiLp.toLp_apply, curvature_apply, hdA, hA, hA, PiLp.add_apply]
  rw [hv, map_add, crossOperator_cross, ← hd, extDeriv_apply_eq_fderivWithin hs]
  exact (ofForm ha).curvature_apply_fderivWithin x u v

end Manifold

/-- Every linear map `A` to three-space and every three alternating forms `dA` are the value at the
origin and the exterior derivative of a smooth one-form. So the curvature of the proof is on all
alternating data an official curvature. -/
theorem exists_connection_curvature_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] R3) {dA : Fin 3 → E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hdA : ∀ i u v, dA i v u = -dA i u v) :
    ∃ Ω : AlgebraValuedConnection 𝓘(ℝ, E) E (R3 →L[ℝ] R3),
      (∀ v : E, Ω (0 : E) ![v] = crossOperator (A v)) ∧
      ∀ u v : E, Ω.curvature (0 : E) ![u, v] =
        crossOperator (WithLp.toLp 2 fun i => curvature A dA i u v) := by
  let L : E →L[ℝ] R3 := LinearMap.toContinuousLinearMap A
  let T : E →L[ℝ] E →L[ℝ] R3 := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ LinearMap.mk₂ ℝ
      (fun u v => WithLp.toLp 2 fun i => (1 / 2 : ℝ) * dA i u v)
      (fun u u' v => by ext i; simp [mul_add])
      (fun c u v => by ext i; simp [mul_left_comm])
      (fun u v v' => by ext i; simp [mul_add])
      (fun c u v => by ext i; simp [mul_left_comm]))
  let a : (x : E) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] R3 := fun x =>
    ContinuousAlternatingMap.ofSubsingleton ℝ E R3 (0 : Fin 1) (L + T x)
  have ha : IsSmoothForm 𝓘(ℝ, E) a := (isSmoothForm_self_iff a).2
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := R3)
      (0 : Fin 1)).contDiff.comp (contDiff_const.add T.contDiff))
  have hval : ∀ x v : E, a x ![v] = L v + T x v := fun x v => rfl
  have h0 : ∀ v : E, A v = a 0 ![v] := fun v =>
    ((hval 0 v).trans (by rw [map_zero, zero_apply, add_zero]; rfl)).symm
  have h1 : ∀ i (u v : E), dA i u v = T u v i - T v u i := fun i u v => by
    simp only [T, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearMap.mk₂_apply, hdA i u v]
    ring
  exact ⟨ofForm ha, fun v => congrArg crossOperator (h0 v).symm,
    curvature_eq_crossOperator ha 0 h0 fun i u v => (h1 i u v).trans
      (congrArg (fun w : R3 => w i) (extDeriv_apply_of_forall_apply_eq_add hval 0 u v)).symm⟩

end Published3.Links.RotationCurvature
