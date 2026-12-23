import Canon.Lemmas.QuantumGroup.UhVectorContract
import Canon.Published.QuantumGroup.UhDual
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# The dual of the vector representation of `U_h(𝔰𝔩₂)`

The vector representation of the h-adic quantum group of rank one acts on `k⟦X⟧²`. Its dual
`Published.QuantumGroup.uhDualRep` acts on the linear forms on `k⟦X⟧²`. In a suitable basis of these
forms the dual representation is given by the matrices `QuantumGroup.UhB.rankOneRepDual`.

## Main definitions

* `Published.Links.DualVectorRep.dualEquiv`: the coordinates of a linear form.
* `Published.Links.DualVectorRep.vectorRep`: the vector representation.

## Main results

* `Published.Links.DualVectorRep.toLin'_rankOneRepDual`: the two dual representations correspond to
  each other.
-/

open PowerSeries
open _root_.QuantumGroup _root_.QuantumGroup.UhB

noncomputable section

namespace Published.Links.DualVectorRep

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧)

/-- The identification of the linear forms on `k⟦X⟧²` with `k⟦X⟧²`: the vector of the values of a
linear form on the standard basis is multiplied by the transpose of `J = !![0, 1; -v, 0]`, where
`v = q ^ d`. -/
def dualEquiv (i : I) : Module.Dual k⟦X⟧ (Fin 2 → k⟦X⟧) ≃ₗ[k⟦X⟧] (Fin 2 → k⟦X⟧) :=
  (Pi.basisFun k⟦X⟧ (Fin 2)).dualBasis.equivFun.trans <| Matrix.toLin'OfInv
    (M := !![0, -(((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧); 1, 0].transpose)
    (M' := !![0, 1; -((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧), 0].transpose)
    (by rw [← Matrix.transpose_mul, dualMatrix_mul (Units.mul_inv _), Matrix.transpose_one])
    (by rw [← Matrix.transpose_mul, dualMatrix_mul' (Units.mul_inv _), Matrix.transpose_one])

theorem dualEquiv_apply (i : I) (φ : Module.Dual k⟦X⟧ (Fin 2 → k⟦X⟧)) : dualEquiv k C t i φ =
    !![0, 1; -((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧), 0].transpose.mulVec
      fun j => φ (Pi.single j 1) := by
  have h : (Pi.basisFun k⟦X⟧ (Fin 2)).dualBasis.equivFun φ = fun j => φ (Pi.single j 1) :=
    funext fun j => by rw [Module.Basis.dualBasis_equivFun, Pi.basisFun_apply]
  rw [← h]
  rfl

variable [Subsingleton I]

/-- The vector representation `QuantumGroup.UhB.rankOneRep`, as an action on `k⟦X⟧²`. -/
def vectorRep : UhB k C t →ₐ[k⟦X⟧] Module.End k⟦X⟧ (Fin 2 → k⟦X⟧) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) k⟦X⟧ ≃ₐ[k⟦X⟧] _).toAlgHom.comp
    (rankOneRep k C t)

/-- In the dual of the vector representation an element `x` acts on the values of a linear form on
the standard basis by the transpose of the matrix of the antipode of `x`. -/
theorem uhDualRep_single (x : UhB k C t) (φ : Module.Dual k⟦X⟧ (Fin 2 → k⟦X⟧)) :
    (fun j => QuantumGroup.uhDualRep (vectorRep k C t) x φ (Pi.single j 1)) =
      (rankOneRep k C t (antipode k C t x)).transpose.mulVec fun j => φ (Pi.single j 1) := by
  funext j
  change φ (Matrix.toLin' (rankOneRep k C t (antipode k C t x)) (Pi.single j 1)) = _
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one,
    ← (Pi.basisFun k⟦X⟧ (Fin 2)).sum_repr (Matrix.col _ j), map_sum, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul, Pi.basisFun_repr, Pi.basisFun_apply, smul_eq_mul, Matrix.col_apply,
      Matrix.transpose_apply]

/-- **The dual of the vector representation.** Under the identification `dualEquiv` of the linear
forms on `k⟦X⟧²` with `k⟦X⟧²`, the dual `Published.QuantumGroup.uhDualRep` of the vector
representation is the representation `QuantumGroup.UhB.rankOneRepDual` by matrices. -/
theorem toLin'_rankOneRepDual (i : I) (x : UhB k C t) :
    Matrix.toLin' (rankOneRepDual k C t i x) =
      (dualEquiv k C t i).conj (QuantumGroup.uhDualRep (vectorRep k C t) x) := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨φ, rfl⟩ := (dualEquiv k C t i).surjective v
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, dualEquiv_apply, dualEquiv_apply,
    uhDualRep_single, rankOneRepDual_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← Matrix.transpose_mul, ← mul_assoc, ← mul_assoc,
    dualMatrix_mul (Units.mul_inv _), one_mul]

end Published.Links.DualVectorRep
