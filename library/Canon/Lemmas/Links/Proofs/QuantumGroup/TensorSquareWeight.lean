import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.QuantumGroup.AntipodeSquare
import Canon.Lemmas.QuantumGroup.WeightModule
import Canon.Lemmas.QuantumGroup.WeylModule
import Canon.Lemmas.QuantumInvariant.BraidingYangBaxter
import Canon.QuantumGroup.CoOpposite
import Canon.QuantumGroup.Hopf
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# Weight spaces of the tensor square of a module of a quantum group

Let `ρ` be a finite-dimensional module of a quantum group, given by matrices. The vectors of total
weight `θ` of its tensor square, `QuantumGroup.tensorWeightVectors C s ρ θ`, are functions on pairs
of indices. They are the weight space `QuantumGroup.weightSpace` of weight `θ` of the tensor square
`V ⊗ V` of the module `V` of column vectors, on which the quantum group acts through the coproduct.

## Main definitions

* `Published.Links.TensorSquareWeight.squareRep`: the action on `V ⊗ V` through the coproduct with
  `Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i`.
* `Published.Links.TensorSquareWeight.squareEquiv`: elements of `V ⊗ V` as functions on pairs.

## Main results

* `Published.Links.TensorSquareWeight.map_weightSpace`: the weight spaces agree.
* `Published.Links.TensorSquareWeight.map_weightSpace_tensorRep`: they agree for the opposite
  coproduct too, as the `K_γ` act in the same way.
* `Published.Links.TensorSquareWeight.squareEquiv_squareRep_E`, `squareEquiv_squareRep_F`,
  `squareEquiv_squareRep_K`: the generators act on functions on pairs by the matrices
  `QuantumGroup.tensorE`, `QuantumGroup.tensorF` and `QuantumGroup.tensorK`.
-/

open scoped TensorProduct Kronecker

namespace Published.Links.TensorSquareWeight

open _root_.QuantumGroup

section Matrix

variable {K ι : Type*} [Field K] [Fintype ι]

variable (K ι) in
/-- The tensor square of the space of column vectors, as the functions on pairs of indices. -/
noncomputable def squareEquiv : (ι → K) ⊗[K] (ι → K) ≃ₗ[K] (ι × ι → K) :=
  ((Pi.basisFun K ι).tensorProduct (Pi.basisFun K ι)).equivFun

/-- The product of two column vectors is the function `(a, b) ↦ x a * y b`. -/
@[simp]
theorem squareEquiv_tmul (x y : ι → K) : squareEquiv K ι (x ⊗ₜ y) = fun p => x p.1 * y p.2 := by
  ext ⟨a, b⟩
  simp [squareEquiv, Module.Basis.tensorProduct_repr_tmul_apply, mul_comm]

variable [DecidableEq ι]

/-- The Kronecker product of two matrices acts as the tensor product of the two maps. -/
theorem squareEquiv_map (A B : Matrix ι ι K) (t : (ι → K) ⊗[K] (ι → K)) :
    squareEquiv K ι (TensorProduct.map (Matrix.toLin' A) (Matrix.toLin' B) t) =
      (A ⊗ₖ B).mulVec (squareEquiv K ι t) := by
  induction t with
  | zero => simp
  | tmul x y => simp [QuantumInvariant.kronecker_mulVec_pure]
  | add x y hx hy => simp only [map_add, hx, hy, Matrix.mulVec_add]

end Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K] (s : Kˣ)
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-- The action of the quantum group on the tensor square of the module `ρ` through the coproduct
with `Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i`. -/
noncomputable def squareRep : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K]
    Module.End K ((ι → K) ⊗[K] (ι → K)) :=
  letI := Uq.bialgebraCop K (s ^ C.index) (RootDatum.rootLattice C)
  Hopf.tensorRep (columnRep ρ) (columnRep ρ)

/-- The action on the tensor square, computed from a value of the coproduct. -/
theorem squareRep_apply {a : Uq K (s ^ C.index) (RootDatum.rootLattice C)}
    {u : Uq K (s ^ C.index) (RootDatum.rootLattice C) ⊗[K]
      Uq K (s ^ C.index) (RootDatum.rootLattice C)}
    (h : (Uq.bialgebraCop K (s ^ C.index) (RootDatum.rootLattice C)).comul a = u) :
    squareRep C s ρ a = Module.endTensorEndAlgHom (R := K) (S := K) (A := K) (M := ι → K)
      (N := ι → K) (Algebra.TensorProduct.map (columnRep ρ) (columnRep ρ) u) :=
  congrArg (fun u => Module.endTensorEndAlgHom (R := K) (S := K) (A := K) (M := ι → K)
    (N := ι → K) (Algebra.TensorProduct.map (columnRep ρ) (columnRep ρ) u)) h

/-- The generators `E_i` act on the tensor square by the matrices `QuantumGroup.tensorE`. -/
theorem squareEquiv_squareRep_E (i : I) (t : (ι → K) ⊗[K] (ι → K)) :
    squareEquiv K ι (squareRep C s ρ (Uq.E K _ _ i) t) =
      (tensorE C s ρ i).mulVec (squareEquiv K ι t) := by
  rw [squareRep_apply C s ρ (Uq.lift_E ..), map_add, map_add, LinearMap.add_apply, map_add,
    tensorE, Matrix.add_mulVec, ← map_one ρ]
  exact congrArg₂ _ (squareEquiv_map _ _ t) (squareEquiv_map _ _ t)

/-- The generators `F_i` act on the tensor square by the matrices `QuantumGroup.tensorF`. -/
theorem squareEquiv_squareRep_F (i : I) (t : (ι → K) ⊗[K] (ι → K)) :
    squareEquiv K ι (squareRep C s ρ (Uq.F K _ _ i) t) =
      (tensorF C s ρ i).mulVec (squareEquiv K ι t) := by
  rw [squareRep_apply C s ρ (Uq.lift_F ..), map_add, map_add, LinearMap.add_apply, map_add,
    tensorF, Matrix.add_mulVec, ← map_one ρ]
  exact congrArg₂ _ (squareEquiv_map _ _ t) (squareEquiv_map _ _ t)

/-- The elements `K_γ` act on the tensor square by the matrices `QuantumGroup.tensorK`. -/
theorem squareEquiv_squareRep_K (γ : I →₀ ℤ) (t : (ι → K) ⊗[K] (ι → K)) :
    squareEquiv K ι (squareRep C s ρ (Uq.K K _ _ γ) t) =
      (tensorK C s ρ γ).mulVec (squareEquiv K ι t) := by
  rw [squareRep_apply C s ρ (Uq.lift_K ..)]
  exact squareEquiv_map _ _ t

/-- The weight spaces of an action on the tensor square for which the `K_γ` act by the matrices
`QuantumGroup.tensorK`. -/
theorem map_weightSpace_of_K
    (σ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Module.End K ((ι → K) ⊗[K] (ι → K)))
    (hσ : ∀ γ t, squareEquiv K ι (σ (Uq.K K _ _ γ) t) =
      (tensorK C s ρ γ).mulVec (squareEquiv K ι t)) (θ : I → ℤ) :
    (weightSpace (s ^ C.index) (RootDatum.rootLattice C) (RepModule σ) (C.weight θ)).map
      ((RepModule.of σ).symm.trans (squareEquiv K ι)).toLinearMap =
        tensorWeightVectors C s ρ θ := by
  ext t
  rw [Submodule.mem_map_equiv, mem_weightSpace_rootLattice_iff]
  refine forall_congr' fun i => ?_
  have h : C.weight θ (Finsupp.single i 1) = C.d i * θ i := by simp [CartanDatum.weight]
  set e := (RepModule.of σ).symm.trans (squareEquiv K ι)
  have hK : e (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1) • e.symm t) =
      (tensorK C s ρ (Finsupp.single i 1)).mulVec t :=
    (hσ _ _).trans (congrArg _ ((squareEquiv K ι).apply_symm_apply t))
  rw [← e.injective.eq_iff, hK, map_smul e (_ : K), e.apply_symm_apply, h]

/-- **Weight spaces of the tensor square.** The vectors `QuantumGroup.tensorWeightVectors` of total
weight `θ` are the weight space `QuantumGroup.weightSpace` of weight `θ` of the tensor square of the
module, with the action through the coproduct. -/
theorem map_weightSpace (θ : I → ℤ) :
    (weightSpace (s ^ C.index) (RootDatum.rootLattice C) (RepModule (squareRep C s ρ))
      (C.weight θ)).map
        ((RepModule.of (squareRep C s ρ)).symm.trans (squareEquiv K ι)).toLinearMap =
          tensorWeightVectors C s ρ θ :=
  map_weightSpace_of_K C s ρ _ (squareEquiv_squareRep_K C s ρ) θ

/-- The same for the action `Hopf.tensorRep` through the opposite coproduct, which has the same
values at the `K_γ`. -/
theorem map_weightSpace_tensorRep (θ : I → ℤ) :
    (weightSpace (s ^ C.index) (RootDatum.rootLattice C)
      (RepModule (Hopf.tensorRep (columnRep ρ) (columnRep ρ))) (C.weight θ)).map
        ((RepModule.of (Hopf.tensorRep (columnRep ρ) (columnRep ρ))).symm.trans
          (squareEquiv K ι)).toLinearMap = tensorWeightVectors C s ρ θ :=
  map_weightSpace_of_K C s ρ _ (fun γ t => by
    rw [Hopf.tensorRep_of_isGroupLikeElem _ _ (Uq.isGroupLikeElem_K γ)]
    exact squareEquiv_map _ _ t) θ

end Published.Links.TensorSquareWeight
