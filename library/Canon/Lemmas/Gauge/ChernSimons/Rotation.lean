/-
Constant connections of the rotation group on the three-torus.
-/
import Canon.Lemmas.Gauge.ChernSimons.Complex
import Canon.Lemmas.Gauge.RotationGroup

/-!
# Constant `SO(3)`-connections on the three-torus

The Lie algebra of `SU(2)` has the basis `I`, `J`, `K` with `[I, J] = 2 K`, `[J, K] = 2 I` and
`[K, I] = 2 J`, and its adjoint representation in this basis takes `a I + b J + c K` to the
infinitesimal rotation `Gauge.so3Mat (2 a) (2 b) (2 c)`.  The connection
`t (I dx₀ + J dx₁ + K dx₂)` of `SU(2)` on the flat torus `ℝ³ / ℤ³` thus corresponds to an
`SO(3)`-connection with constant coefficients, for which the integral of
`trace (A ∧ dA + κ A ∧ A ∧ A)` is four times as large: the trace form of the rotation matrices
is four times the trace form of `SU(2)`.

* `Gauge.so3Linear`: the linear map `v ↦ Gauge.so3Mat (2 v₀) (2 v₁) (2 v₂)` from `ℝ³` to the Lie
  algebra of `SO(3)`.
* `Gauge.trace_so3Linear_single`: the trace of `X₀ (X₁ X₂ - X₂ X₁)` for the images of the basis
  vectors is `-16`, four times the trace `-4` of `I (J K - K J)`.
* `Gauge.integral_csFormOf_flatTorus_so3`: the integral of `trace (A ∧ dA + κ A ∧ A ∧ A)` for the
  corresponding connection on the torus is `-48 κ t ^ 3`.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open MeasureTheory Manifold

noncomputable section

namespace Gauge

/-- The linear map from `ℝ³` onto the Lie algebra of the rotation group `SO(3)` that takes `v`
to the infinitesimal rotation `Gauge.so3Mat (2 v₀) (2 v₁) (2 v₂)`.  It is the composite of
`Gauge.su2Linear` with the adjoint representation of the Lie algebra of `SU(2)`, written in the
basis `I`, `J`, `K`. -/
def so3Linear : EuclideanSpace ℝ (Fin 3) →L[ℝ] Matrix (Fin 3) (Fin 3) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => so3Mat (2 * v 0) (2 * v 1) (2 * v 2)
      map_add' := fun v w => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [so3Mat] <;> ring
      map_smul' := fun c v => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [so3Mat] <;> ring }

/-- The map `so3Linear` takes a vector `v` to `so3Mat (2 * v 0) (2 * v 1) (2 * v 2)`. -/
theorem so3Linear_apply (v : EuclideanSpace ℝ (Fin 3)) :
    so3Linear v = so3Mat (2 * v 0) (2 * v 1) (2 * v 2) := rfl

/-- The values of `Gauge.so3Linear` lie in the Lie algebra of the rotation group. -/
theorem so3Linear_mem_lieAlgebra (v : EuclideanSpace ℝ (Fin 3)) :
    so3Linear v ∈ lieAlgebra ((Matrix.specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)) :=
  (mem_lieAlgebra_map_specialOrthogonalGroup_three_iff_exists _).mpr ⟨_, _, _, rfl⟩

/-- The value of `Gauge.so3Linear` on `v`, as a matrix. -/
theorem so3Linear_apply_eq (v : EuclideanSpace ℝ (Fin 3)) :
    so3Linear v =
      !![0, -(2 * (v 2 : ℂ)), 2 * (v 1 : ℂ);
        2 * (v 2 : ℂ), 0, -(2 * (v 0 : ℂ));
        -(2 * (v 1 : ℂ)), 2 * (v 0 : ℂ), 0] := by
  rw [so3Linear_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [so3Mat]

/-- The trace of `X₀ (X₁ X₂ - X₂ X₁)` for the images `Xᵢ` of the basis vectors under
`Gauge.so3Linear` is `-16`. -/
theorem trace_so3Linear_single :
    (so3Linear (EuclideanSpace.single 0 1) *
      (so3Linear (EuclideanSpace.single 1 1) * so3Linear (EuclideanSpace.single 2 1) -
        so3Linear (EuclideanSpace.single 2 1) * so3Linear (EuclideanSpace.single 1 1))).trace =
      -16 := by
  simp only [so3Linear_apply]
  rw [so3Mat_commutator]
  simp [so3Mat, Matrix.trace_fin_three]
  norm_num

/-- For the connection `A = t (X₀ dx₀ + X₁ dx₁ + X₂ dx₂)` with constant coefficients on the flat
three-torus, where `Xᵢ` is the image of the `i`-th basis vector under `Gauge.so3Linear`, the
integral of `trace (A ∧ dA + κ A ∧ A ∧ A)` is `-48 κ t ^ 3`.  The group `G` is any group of
matrices whose Lie algebra contains the coefficients, for instance the rotation group. -/
theorem integral_csFormOf_flatTorus_so3 {G : Submonoid (Matrix (Fin 3) (Fin 3) ℂ)} (t κ : ℝ)
    (hΛ : ∀ v, (t • so3Linear) v ∈ lieAlgebra G) :
    Manifold.integral (𝓡 3) (FlatTorus.orientation 3)
        ((Connection.flatTorusLinear (t • so3Linear) hΛ).csFormOf (traceCLM 3) κ) =
      ((-48 * κ * t ^ 3 : ℝ) : ℂ) := by
  rw [integral_csFormOf_flatTorusLinear _ _ traceCLM_mul_comm, traceCLM_apply]
  have h : ((t • so3Linear) (EuclideanSpace.single 0 1) *
      ((t • so3Linear) (EuclideanSpace.single 1 1) * (t • so3Linear) (EuclideanSpace.single 2 1) -
        (t • so3Linear) (EuclideanSpace.single 2 1) *
          (t • so3Linear) (EuclideanSpace.single 1 1))).trace = ((t ^ 3 : ℝ) : ℂ) * (-16) := by
    rw [← trace_so3Linear_single]
    simp only [FunLike.coe_smul, Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
      Matrix.trace_smul, smul_smul, Complex.real_smul]
    push_cast
    ring
  rw [h, Complex.real_smul]
  push_cast
  ring

end Gauge
