/-
The letters of a braid word on states of monomials and operators on neighbouring factors.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.Braid
import Canon.Lemmas.LinearAlgebra.AdjacentOperatorBraid
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The letters of a braid word on states of monomials

In the proofs a letter of a braid word acts on the states of its strands, the families of monomials
indexed by the strands, by the braiding of monomials or its inverse on the two strands of the
letter.  The states are a basis of a tensor power of the space of all monomials, and the action is
the official operator `TensorPower.adjacentOperator` of the braiding on two neighbouring factors.

## Main result

* `Published2.Links.SymmetricPower.symSite_eq`
-/

noncomputable section

open Finsupp (single)
open Homfly.SymColour
open scoped TensorProduct

namespace Published2.Links.SymmetricPower

variable (K : Type*) [Field K] (k : ℕ)

/-- The tensor power of the space of monomials has the states as a basis. -/
def stateEquiv : (⨂[K]^k ((ℕ →₀ ℕ) →₀ K)) ≃ₗ[K] ((Fin k → ℕ →₀ ℕ) →₀ K) :=
  (Basis.piTensorProduct fun _ : Fin k ↦ Finsupp.basisSingleOne).repr

variable {K k}

/-- The pure tensor of monomials is the state of these monomials. -/
theorem stateEquiv_tprod (f : Fin k → ℕ →₀ ℕ) :
    stateEquiv K k (PiTensorProduct.tprod K fun j ↦ single (f j) 1) = single f 1 :=
  (congrArg (stateEquiv K k) (Basis.piTensorProduct_apply
    (fun _ : Fin k ↦ (Finsupp.basisSingleOne : Module.Basis (ℕ →₀ ℕ) K _)) f).symm).trans
      (Module.Basis.repr_self _ f)

/-- **A letter of a braid word**, the braiding of monomials or its inverse on two neighbouring
strands, is the official operator on two neighbouring factors. -/
theorem symSite_eq (v : Kˣ) (l : Fin (k - 1) × Bool) :
    symSite v l = (stateEquiv K k).conj (TensorPower.adjacentOperator K ((ℕ →₀ ℕ) →₀ K) k l.1
      ((finsuppTensorFinsupp' K (ℕ →₀ ℕ) (ℕ →₀ ℕ)).symm.conj (Finsupp.linearCombination K fun p ↦
        if l.2 then symBraid v p.1 p.2 else symBraidInv v p.1 p.2))) := by
  have hlr : siteLeft l ≠ siteRight l := fun h ↦ by
    simpa [siteLeft, siteRight] using congrArg Fin.val h
  refine Finsupp.lhom_ext' fun f ↦ LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
    LinearEquiv.conj_apply_apply, ← stateEquiv_tprod f, LinearEquiv.symm_apply_apply,
    TensorPower.adjacentOperator_tprod l.1 hlr rfl rfl, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_symm, finsuppTensorFinsupp'_single_tmul_single, mul_one, stateEquiv_tprod,
    symSite, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul]
  generalize (if l.2 then _ else _ : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K) = g
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add g h hg hh => rw [Finsupp.mapDomain_add, map_add, map_add, map_add, hg, hh]
  | single p c =>
    have h (g : Fin k → ℕ →₀ ℕ) (j : Fin k) (x : ℕ →₀ ℕ) :
        (fun i ↦ single (Function.update g j x i) (1 : K)) =
          Function.update (fun i ↦ single (g i) 1) j (single x 1) := by
      funext i
      exact Function.apply_update (fun _ y ↦ single y (1 : K)) g j x i
    rw [Finsupp.mapDomain_single, finsuppTensorFinsupp'_symm_single_eq_single_one_tmul,
      TensorPower.insertTwo_tmul, show single p.2 c = c • single p.2 1 by simp,
      MultilinearMap.map_update_smul, ← h, ← h, map_smul, stateEquiv_tprod, Finsupp.smul_single,
      smul_eq_mul, mul_one]

end Published2.Links.SymmetricPower
