import Canon.Lemmas.RibbonGraph.RigidStructure
import Canon.Lemmas.RibbonGraph.StructureUnique

/-!
# The braiding and the twist of ribbon diagrams

The proofs build the tensor product, the braiding, the duals and the twist of the category of
coloured ribbon diagrams over the square from diagrams of moving blocks. The official notion
`RibbonGraphB.RibbonCat.IsCrossingTwist` is a condition on such a structure. It holds for the
structure of the proofs and for no other one, so that the braidings, their inverses and the twists
of every structure which satisfies the condition are those of the proofs.

## Main results

* `Published2.Links.RibbonGraph.isCrossingTwist_iff`: exactly the structure of the proofs satisfies
  the official condition.
* `Published2.Links.RibbonGraph.braiding_hom_eq`, `Published2.Links.RibbonGraph.braiding_inv_eq`:
  the braidings and their inverses agree.
* `Published2.Links.RibbonGraph.twist_eq`: the twists agree.
-/

universe w v u

open CategoryTheory MonoidalCategory RibbonGraphB

noncomputable section

namespace Published2.Links.RibbonGraph

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]
  {M : MonoidalCategory (RibbonCat k C)} {Br : @BraidedCategory (RibbonCat k C) _ M}
  {Rg : @RightRigidCategory (RibbonCat k C) _ M} {ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)}

/-- **The structure of crossing and twisting ribbons is the one of the proofs.** A tensor product, a
braiding, duals and a twist of the category of coloured ribbon diagrams over the square satisfy the
official condition exactly when they are the tensor product, the braiding, the duals and the twist
which the proofs build. -/
theorem isCrossingTwist_iff :
    RibbonCat.IsCrossingTwist M Br Rg ϑ ↔
      M = RibbonCat.monoidalCategory k C ∧ HEq Br (RibbonCat.braidedCategory k C) ∧
        HEq Rg (RibbonCat.rightRigidCategory k C) ∧ ϑ = RibbonCat.twistIso k C := by
  refine ⟨fun h => RibbonCat.isCrossingTwist_eq h (RibbonCat.isCrossingTwist k C), ?_⟩
  rintro ⟨rfl, h, h', rfl⟩
  obtain rfl := eq_of_heq h
  obtain rfl := eq_of_heq h'
  exact RibbonCat.isCrossingTwist k C

/-- **The braidings agree.** The braiding of two objects, in every structure of crossing and
twisting ribbons, is the class of the diagram of crossing ribbons of the proofs. -/
theorem braiding_hom_eq (h : RibbonCat.IsCrossingTwist M Br Rg ϑ) (A B : Boundary C) :
    HEq (@BraidedCategory.braiding _ _ M Br A B).hom (RibbonCat.braidHom k A B) := by
  obtain ⟨rfl, hb, -⟩ := isCrossingTwist_iff.1 h
  obtain rfl := eq_of_heq hb
  rfl

/-- **The inverse braidings agree.** The inverse of the braiding of two objects, in every structure
of crossing and twisting ribbons, is the class of the opposite crossing of the proofs. -/
theorem braiding_inv_eq (h : RibbonCat.IsCrossingTwist M Br Rg ϑ) (A B : Boundary C) :
    HEq (@BraidedCategory.braiding _ _ M Br A B).inv (RibbonCat.braidInvHom k A B) := by
  obtain ⟨rfl, hb, -⟩ := isCrossingTwist_iff.1 h
  obtain rfl := eq_of_heq hb
  rfl

/-- **The twists agree.** The twist, in every structure of crossing and twisting ribbons, is the
natural automorphism of the proofs. -/
theorem twist_eq (h : RibbonCat.IsCrossingTwist M Br Rg ϑ) : ϑ = RibbonCat.twistIso k C :=
  (isCrossingTwist_iff.1 h).2.2.2

end Published2.Links.RibbonGraph
