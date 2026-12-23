/-
The bimodules of crossed red strands, and the derived functor of uncrossed ones.
-/
import Canon.FoamCategories.Webster.Crossing
import Canon.Lemmas.FloerLinks.Webster.Moves.BraidingProductIso
import Canon.Lemmas.FoamCategories.Webster.BraidingOne
import Canon.Lemmas.FoamCategories.Webster.FreeTensor
import Canon.Lemmas.FoamCategories.Webster.TensorIdentity

/-!
# Functors of crossed red strands

The graded bimodule `B_w` is the one for degrees in units of `1 / D` with any `D`, for `D` the
determinant. The bimodule `B_1` of diagrams without crossings of red strands is free on the straight
strands over the algebra, so the derived tensor product with it is the identity.

## Main results

* `FurtherTheory.Webster.braidingBimodule_eq`: the two graded bimodules agree.
* `FurtherTheory.Webster.isDerivedTensor_braidingOne`: the derived tensor product with `B_1`.
-/

universe u v

open CategoryTheory

noncomputable section

namespace FurtherTheory.Webster

open KLR KLR.CupCap QuantumGroup FoamCat.Webster
open FloerLinks.Webster (braidingGradedBimodule)
open WStendhalDiagram (rawOne toSpan_of)

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ) [NeZero D]
  {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials C Q)] {l : ℕ} (lam : Fin l → I → ℕ) (ν : Multiset I)

variable {C D} in
/-- The bimodule `B_w` with degrees in units of `1 / D`, for `D` the determinant or not. -/
theorem braidingBimodule_eq (hD : (D : ℤ) = C.index) (w : Equiv.Perm (Fin l)) :
    braidingBimodule C hD Q lam w ν = braidingGradedBimodule C D Q lam w ν := by
  have h : (fun z : ℤ => (braidingPiece C Q lam w ν (z / D)).toAddSubgroup) =
      fun z => (BraidingBimodule.degreePiece Q lam w ν
        (fun x => x.2.2.pairDegree (scaledDatum C D) (redPair C D lam)) z).toAddSubgroup :=
    funext fun z => congrArg Submodule.toAddSubgroup (braidingPiece_eq hD Q z)
  unfold braidingBimodule braidingGradedBimodule
  congr 1

/-- `B_1` as a bimodule over one block on both sides. -/
abbrev braidingOne :
    RightGradedModuleCat.GradedBimodule (grading C Q D lam ν) (grading C Q D lam ν) ℤ :=
  braidingGradedBimodule C D Q lam 1 ν

/-- The straight strands have degree `0`. -/
theorem braidingOneUnit_mem_deg :
    (braidingOneUnit Q lam ν : (braidingOne C D Q lam ν).carrier) ∈
      (braidingOne C D Q lam ν).deg 0 := by
  show braidingOneUnit Q lam ν ∈ BraidingBimodule.degreePiece Q lam 1 ν
    (fun x => WStendhalDiagram.pairDegree (scaledDatum C D) (redPair C D lam) x.2.2) 0
  rw [braidingOneUnit, rawOne, map_sum]
  show BraidingBimodule.mk Q lam 1 ν (LocalWQuotient.mk (∑ a, _)) ∈ _
  rw [map_sum, map_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  have hr : WStendhalDiagram.IsReducedFor (1 : Equiv.Perm (Fin l))
      ([] : List (WStendhalDiagram.Piece lam ν)) := isReducedFor_one fun _ h => by simp at h
  rw [toSpan_of (show WStendhalDiagram.IsStack [] a a from rfl) hr]
  exact Submodule.subset_span ⟨_, rfl, rfl⟩

/-- **Derived tensoring with `B_1` is the identity.** -/
theorem isDerivedTensor_braidingOne :
    IsDerivedTensor (braidingOne C D Q lam ν) (𝟭 (ScaledDerivedCategory C Q D lam ν)) := by
  let P := braidingOne C D Q lam ν
  have hfin : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q lam ν) P.carrier) := by
    have := TensorProductAlgebra.finite_of_parameters (Fact.out : IsParameterPolynomials C Q) lam ν
    let u : BraidingBimodule Q lam 1 ν := braidingOneUnit Q lam ν
    exact Module.Finite.of_surjective
      ({ toFun := fun a => (a • u : BraidingBimodule Q lam 1 ν)
         map_add' := fun a b => add_smul a b u
         map_smul' := fun r a =>
           (congrArg (fun x : TensorProductAlgebra Q lam ν => x • u) (Algebra.smul_def r a)).trans
             (BraidingBimodule.top_mul_smul _ a u) } :
        TensorProductAlgebra Q lam ν →ₗ[k] RestrictScalars k (TensorProductAlgebra Q lam ν)
          P.carrier) smul_braidingOneUnit_surjective
  refine isDerivedTensor_id P (finiteFreeTensorIso (TensorProductAlgebra.flipHom Q lam)
    (unop_flipHom_mem C Q D) (TensorProductAlgebra.flip_flip Q lam) P
    (u₀ := braidingOneUnit Q lam ν) (braidingOneUnit_mem_deg C D Q lam ν)
    (braidingOneEquiv (Q := Q) (lam := lam) (ν := ν)).symm.toLinearMap
    (fun p => (braidingOneEquiv (Q := Q) (lam := lam) (ν := ν)).apply_symm_apply p) ?_
    op_smul_braidingOneUnit)
  exact (braidingOneEquiv_symm_apply _).trans braidingOneVal_unit

end FurtherTheory.Webster

end
