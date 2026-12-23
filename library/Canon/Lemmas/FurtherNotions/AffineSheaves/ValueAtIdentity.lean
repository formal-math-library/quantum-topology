/-
Sheaves on an affine prestack are modules by their values at the identity.
-/
import Canon.Lemmas.DerivedGeometry.SheafModule.AffinePullback
import Canon.Lemmas.FurtherNotions.AffineSheaves.Modules
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Sheaves on an affine prestack are modules by their values at the identity

The sheaves on `Spec R` are the DG category of modules over `R`.  The equivalence may be taken to be
the value of a sheaf at the identity of `Spec R`.  This is a symmetric monoidal functor, and the
pullback of complexes from the point becomes their base change to `R`.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.1.

## Main results

* `FurtherNotions.isModulesAtIdentity_and_isSymMonFunctor_evaluation`
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace FurtherNotions

attribute [local instance] quasicategory_dgAlgebra

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **The sheaves on `Spec R` are the modules over `R`, by their values at the identity.**  The
value at the identity of `Spec R` is an equivalence of the sheaves with the modules over `R`; it
takes the tensor product of sheaves to that of modules, and the pullback of complexes from the point
to their base change along an edge from the ground ring to `R`. -/
theorem isModulesAtIdentity_and_isSymMonFunctor_evaluation (R : (DGAlgebra k) _⦋0⦌) :
    IsModulesAtIdentity R ∧
      IsEquivalence (evaluation (Spec ((toAnimated k).app _ R)) (Spec.dgIdentityPoint R)) ∧
      IsSymMonFunctor (qcohProj (Spec ((toAnimated k).app _ R))) (modProj R)
        (evaluation (Spec ((toAnimated k).app _ R)) (Spec.dgIdentityPoint R)) ∧
      ∃ (e : SSet.Edge (algebraVertex (groundSemifree k)) R) (F : (Vect k : SSet.{u + 1}) ⟶ Mod R),
        IsAssociatedFunctor (moduleFamilyToAlgebra k) e F ∧
          IsSymMonFunctor (vectProj k) (modProj R) F ∧
          AreNaturallyEquivalentOver (modProj R) (evaluation (point k) (groundPoint k) ≫ F)
            (Prestack.pullback (toPoint (Spec ((toAnimated k).app _ R))) ≫
              evaluation (Spec ((toAnimated k).app _ R)) (Spec.dgIdentityPoint R)) := by
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  refine ⟨isModulesAtIdentity_spec hT R, isModulesAtIdentity hq.1 hT R,
    isSymMonFunctor_evaluation hq (Spec ((toAnimated k).app _ R)) (Spec.dgIdentityPoint R), ?_⟩
  exact exists_pullback_evaluation_baseChange (toPoint (Spec ((toAnimated k).app _ R)))
    isStronglyInitial_groundPoint (Spec.dgIdentityPoint R)

end FurtherNotions
