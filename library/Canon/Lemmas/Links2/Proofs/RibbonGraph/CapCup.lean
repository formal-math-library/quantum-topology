/-
The cap and the cup of an object of the category of ribbon diagrams are its duality morphisms.
-/
import Canon.Lemmas.Links2.Proofs.RibbonGraph.CrossingTwist

/-!
# The cap and the cup of ribbon diagrams

The official notion `RibbonGraphB.RibbonCat.IsCrossingTwist` describes the tensor product, the
braiding, the duals and the twist of the category of coloured ribbon diagrams over the square.  In
every such structure the coevaluation of an object is the cap `RibbonGraphB.RibbonCat.capHom` of the
proofs, and the evaluation is their cup `RibbonGraphB.RibbonCat.cupHom`.

## Main results

* `Published2.Links.RibbonGraph.coevaluation_eq`: the coevaluation is the cap.
* `Published2.Links.RibbonGraph.evaluation_eq`: the evaluation is the cup.
-/

universe w v u

open CategoryTheory MonoidalCategory RibbonGraphB

noncomputable section

namespace Published2.Links.RibbonGraph

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]
  {M : MonoidalCategory (RibbonCat k C)} {Br : @BraidedCategory (RibbonCat k C) _ M}
  {Rg : @RightRigidCategory (RibbonCat k C) _ M} {ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)}

/-- **The coevaluation is the cap.** In every structure of crossing and twisting ribbons, the
coevaluation of an object is the class of the diagram of arcs on the top face. -/
theorem coevaluation_eq (h : RibbonCat.IsCrossingTwist M Br Rg ϑ) (P : RibbonCat k C) :
    HEq (η_ P Pᘁ) (RibbonCat.capHom k P) := by
  obtain ⟨rfl, -, hr, -⟩ := isCrossingTwist_iff.1 h
  obtain rfl := eq_of_heq hr
  rfl

/-- **The evaluation is the cup.** In every structure of crossing and twisting ribbons, the
evaluation of an object is the class of the diagram of arcs on the bottom face. -/
theorem evaluation_eq (h : RibbonCat.IsCrossingTwist M Br Rg ϑ) (P : RibbonCat k C) :
    HEq (ε_ P Pᘁ) (RibbonCat.cupHom k P) := by
  obtain ⟨rfl, -, hr, -⟩ := isCrossingTwist_iff.1 h
  obtain rfl := eq_of_heq hr
  rfl

end Published2.Links.RibbonGraph
