import Canon.Bridge.Proofs.TensorCat.Center
import Canon.Other.Proofs.Category.Center.Ribbon
import Canon.QuantumInvariant.Dichromatic.DoubleTwist

/-!
# The twist of the Drinfeld centre of a pivotal category

Let `C` be a rigid monoidal category with a pivotal structure.  Some proofs use the balancing
`Canon.DrinfeldCenter.balancing` of the Drinfeld centre of `C`.  The official twist of a braided
category with a pivotal structure is `TensorCat.pivotalTwist`, and on the centre with its induced
pivotal structure the two are equal.  For the vector spaces graded by a group this is the twist
`Dichromatic.doubleTwist` of the quantum double.

## Main results

* `Published3.Links.balancing_eq_pivotalTwist`: the two twists of the centre of `C` agree.
* `Published3.Links.balancing_eq_doubleTwist`: the case of graded vector spaces.
-/

noncomputable section

universe v u

open CategoryTheory MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace Published3.Links

/-- **The twist of a Drinfeld centre.**  For every pivotal structure on a rigid monoidal category
`C`, the balancing of the centre that the proofs use is the official twist of the pivotal structure
that the centre inherits from `C`. -/
theorem balancing_eq_pivotalTwist {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] [PivotalCategoryB C] (X : DrinfeldCenter C) :
    (@Canon.DrinfeldCenter.balancing C _ _ _ (PivotalCategoryB.toOther C) X).hom =
      (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).hom.app X := by
  let _ := PivotalCategoryB.toOther C
  have h : (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).hom.app X ≫
      drinfeldMorphism X = (pivotalIso X).hom := by
    simp [pivotalTwist]
  refine (cancel_mono (drinfeldMorphism X)).1 (Eq.trans (DrinfeldCenter.hom_ext ?_) h.symm)
  refine ((DrinfeldCenter.forget C).map_comp (X := X) (Y := X)
    (Canon.DrinfeldCenter.balancing (C := C) X).hom (drinfeldMorphism X)).trans ?_
  rw [DrinfeldCenter.forget_map_drinfeldMorphism_eq_other]
  exact congrArg (fun t => t.f) (Canon.DrinfeldCenter.balancing_comp_drinfeldMorphism (C := C) X)

/-- **The twist of the quantum double.**  On the centre of the vector spaces graded by a group `G`,
with their canonical pivotal structure, the balancing that the proofs use is the official twist
`Dichromatic.doubleTwist`. -/
theorem balancing_eq_doubleTwist (k : Type) [Field k] (G : Type v) [Group G]
    (X : DrinfeldCenter (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))) :
    (@Canon.DrinfeldCenter.balancing _ _ _ _ (PivotalCategoryB.toOther _) X).hom =
      (Dichromatic.doubleTwist k G).hom.app X :=
  balancing_eq_pivotalTwist X

end Published3.Links
