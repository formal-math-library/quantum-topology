import Canon.Lemmas.DerivedGeometry.PointCohomology.Evaluation
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.FurtherNotions.WeaklyAffine.DGCategory

/-!
# Sheaves on affine prestacks are modules

When dg algebras model animated algebras, the identity is a strongly initial dg point of an affine
prestack, and evaluation there makes the sheaves the DG category of modules.  On the point the
ground ring is strongly initial, and the sheaves are the symmetric monoidal infinity-category of
complexes.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.1.

## Main results

* `FurtherNotions.isModulesAtIdentity_spec`
* `FurtherNotions.isVectAtGround_point`
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace FurtherNotions

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- When dg algebras model animated algebras, sheaves on `Spec R` are the DG category of modules
over `R`. -/
theorem isModulesAtIdentity_spec (hT : IsEquivalence (toAnimated k)) (R : (DGAlgebra k) _⦋0⦌) :
    IsModulesAtIdentity R := by
  have := animatedAlgebras.quasicategory k
  have hR : IsStronglyInitial (Spec.dgIdentityPoint R) := isStronglyInitial_dgPoint_of_point hT _
    (HomInitial.isStronglyInitial_identity ((toAnimated k).app _ R))
  have he := isEquivalence_underlyingEvaluation_of_isStronglyInitial _ hR
  obtain ⟨_, _, -⟩ := id he
  obtain ⟨S, rfl⟩ := exists_algebraVertex_eq R
  have : Quasicategory (underlying (modTensorCategory S).proj : SSet.{u + 1}) := he.2.1
  exact isDGCategoryByBaseChange_sheaves (he.isPresentable_iff.2
    (PerfectModules.compactlyGenerated_modTensorCategory S).1.isPresentable) hR

variable (k) in
/-- Sheaves on the point are the symmetric monoidal infinity-category of complexes. -/
theorem isVectAtGround_point : IsVectAtGround k :=
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  ⟨evaluation (point k) (groundPoint k),
    isSymMonFunctor_evaluation hq (point k) (groundPoint k), isVectAtGround hq.1⟩

end FurtherNotions
