/-
Tangent vectors of one-parameter groups on the closure of a group of matrices.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Translation
import Canon.Lemmas.LowDimensionalTopology.Complexification.Derivations

/-!
# Tangent vectors of one-parameter groups

A matrix `X` in the Lie algebra of a group of matrices gives a point derivation of the functions on
the Zariski closure: the derivative at `0` of a function along `exp (t X)`.

## Main results

* `FurtherProofs.VerlindeRow.curveDerivation`: the point derivation.
* `FurtherProofs.VerlindeRow.derivMatrix_curveDerivation`: its matrix is `X`.
* `FurtherProofs.VerlindeRow.hasDerivAt_toPoints_mul`: its invariant derivation.
* `FurtherProofs.VerlindeRow.derivMatrix_lie`: brackets are commutators.
-/

noncomputable section

open Coalgebra HopfAlgebra Matrix NormedSpace LowDimensionalTopology.Complexification WithConv TensorProduct
open scoped Matrix.Norms.L2Operator

namespace FurtherProofs.VerlindeRow

variable {G : Type*} [Group G] {N : ℕ} {ρ : G →* Matrix (Fin N) (Fin N) ℂ}
  {X : Matrix (Fin N) (Fin N) ℂ} {γ : ℝ → G} (hγ : ∀ t, ρ (γ t) = exp (t • X))

include hγ in
/-- The inverses along a one-parameter group. -/
theorem map_inv_eq_exp (t : ℝ) : ρ (γ t)⁻¹ = exp (t • -X) := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℂ) := .restrictScalars ℚ ℂ _
  refine left_inv_eq_right_inv (a := ρ (γ t)) (by rw [← map_mul, inv_mul_cancel, map_one]) ?_
  rw [hγ, smul_neg, ← exp_add_of_commute (Commute.refl (t • X)).neg_right, add_neg_cancel,
    exp_zero]

include hγ in
/-- Functions on the closure are differentiable along a one-parameter group. -/
theorem differentiableAt_toPoints_curve (f : ClosureRing ρ) :
    DifferentiableAt ℝ (fun t => (toPoints ρ (γ t)).ofConv f) 0 := by
  have h : ∀ (Y : Matrix (Fin N) (Fin N) ℂ) i j,
      DifferentiableAt ℝ (fun t : ℝ => exp (t • Y) i j) 0 := fun Y i j =>
    ((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.differentiableAt).comp (0 : ℝ)
      (JonesRep.hasDerivAt_exp_smul_zero Y).differentiableAt
  induction f using closureRing_induction ρ with
  | const a => simp
  | coord c i j =>
    simp only [toPoints_coord, map_inv_eq_exp hγ, hγ]
    cases c
    · exact h X i j
    · exact h (-X) i j
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy
  | mul x y hx hy =>
    simp only [map_mul]
    exact hx.mul hy

/-- The tangent vector of a one-parameter group: the derivative of functions along it. -/
def curveDerivation : PointDerivation ℂ (ClosureRing ρ) :=
  PointDerivation.mk
    { toFun := fun f => deriv (fun t => (toPoints ρ (γ t)).ofConv f) 0
      map_add' := fun x y => by
        simp only [map_add]
        exact deriv_fun_add (differentiableAt_toPoints_curve hγ x)
          (differentiableAt_toPoints_curve hγ y)
      map_smul' := fun a x => by
        simp only [map_smul]
        exact deriv_const_smul a (differentiableAt_toPoints_curve hγ x) }
    fun x y => by
      have h1 : toPoints ρ (γ 0) = toPoints ρ 1 := points_ext ρ fun x => by
        have h0 : ρ.toHomUnits (γ 0) = ρ.toHomUnits 1 := Units.ext (by
          rw [MonoidHom.coe_toHomUnits, MonoidHom.coe_toHomUnits, hγ, zero_smul,
            NormedSpace.exp_zero, map_one])
        rw [toPoints_closureMk, toPoints_closureMk, glPoint, MonoidHom.comp_apply, h0]
        rfl
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, counit_eq_toPoints_one]
      rw [deriv_fun_mul (differentiableAt_toPoints_curve hγ x)
        (differentiableAt_toPoints_curve hγ y), h1, add_comm]

/-- The value of the tangent vector is a derivative. -/
theorem hasDerivAt_toPoints_curve (f : ClosureRing ρ) :
    HasDerivAt (fun t => (toPoints ρ (γ t)).ofConv f)
      (PointDerivation.toForm ℂ _ (curveDerivation hγ) f) 0 :=
  (differentiableAt_toPoints_curve hγ f).hasDerivAt

/-- The matrix of the tangent vector of `exp (t X)` is `X`. -/
theorem derivMatrix_curveDerivation : derivMatrix ρ (curveDerivation hγ) = X := by
  ext i j
  have h := hasDerivAt_toPoints_curve hγ (coord ρ false i j)
  simp only [toPoints_coord, hγ] at h
  exact h.unique
    (((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt
      (0 : ℝ) (JonesRep.hasDerivAt_exp_smul_zero X))

/-- The derivative of a function along a translate of the one-parameter group is the value of its
derivative by the invariant vector field. -/
theorem hasDerivAt_toPoints_mul (g : G) (f : ClosureRing ρ) :
    HasDerivAt (fun t => (toPoints ρ (g * γ t)).ofConv f)
      ((toPoints ρ g).ofConv (invariantDerivation ℂ _ (curveDerivation hγ) f)) 0 := by
  have h : ∀ z : ClosureRing ρ ⊗[ℂ] ClosureRing ρ,
      HasDerivAt (fun t => Algebra.TensorProduct.lift (toPoints ρ g).ofConv
        (toPoints ρ (γ t)).ofConv (fun _ _ => Commute.all _ _) z)
        ((toPoints ρ g).ofConv (TensorProduct.rid ℂ _
          ((PointDerivation.toForm ℂ _ (curveDerivation hγ)).lTensor _ z))) 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)
    | tmul a b =>
      simp only [Algebra.TensorProduct.lift_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
        map_smul, smul_eq_mul, mul_comm _ ((toPoints ρ g).ofConv a)]
      exact (hasDerivAt_toPoints_curve hγ b).const_mul _
    | add a b ha hb =>
      simp only [map_add]
      exact ha.add hb
  refine (h (comul f)).congr_of_eventuallyEq (.of_forall fun t => ?_)
  show (toPoints ρ (g * γ t)).ofConv f = _
  rw [map_mul, AlgHom.convMul_apply]

/-- The coproduct of a coordinate is the product of matrices. -/
theorem comul_coord (i j : Fin N) : comul (R := ℂ) (coord ρ false i j) =
    ∑ l, coord ρ false i l ⊗ₜ[ℂ] coord ρ false l j := by
  have h := CoalgHomClass.map_comp_comul_apply (closureMk ρ)
    (GeneralLinearQuotient.entry ℂ N i j)
  rw [comul_entry, map_sum] at h
  exact h.symm

/-- The matrix of a bracket is the commutator. -/
theorem derivMatrix_lie (ξ η : PointDerivation ℂ (ClosureRing ρ)) :
    derivMatrix ρ ⁅ξ, η⁆ =
      derivMatrix ρ ξ * derivMatrix ρ η - derivMatrix ρ η * derivMatrix ρ ξ := by
  ext i j
  have h : ∀ φ ψ : WithConv (ClosureRing ρ →ₗ[ℂ] ℂ), (φ * ψ).ofConv (coord ρ false i j) =
      ∑ l, φ.ofConv (coord ρ false i l) * ψ.ofConv (coord ρ false l j) := fun φ ψ => by
    rw [LinearMap.convMul_apply, comul_coord]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply]
  show PointDerivation.toForm ℂ _ ⁅ξ, η⁆ (coord ρ false i j) = _
  rw [PointDerivation.toForm_lie, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  exact congrArg₂ (· - ·) (h _ _) (h _ _)

end FurtherProofs.VerlindeRow
