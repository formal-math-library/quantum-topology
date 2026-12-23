/-
The value of the trivial circle under a functor on framed tangles that preserves the twist.
-/
import Canon.Homfly.SkeinCategory
import Canon.Lemmas.Tangle.Ribbon.FTRibbon
import Canon.Lemmas.Tangle.Ribbon.Twist
import Canon.Lemmas.TensorCat.Equivalence.Ribbon

/-!
# The trivial circle

The trivial circle of framed tangles is the dimension of the upward strand for the twist of the
framed tangles, so a braided functor that preserves the twists carries it to the dimension of the
image of that strand, which may be computed with any object isomorphic to it.

## Main results

* `Homfly.circle_eq_ribbonDim`: the circle as a dimension.
* `Homfly.map_circle`: its image.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal TangleB

universe v u

namespace Homfly

/-- **The trivial circle is the dimension of the upward strand.** -/
theorem circle_eq_ribbonDim : circle = TensorCat.ribbonDim FT.twist (FT.of [false]) := by
  let _ : ExactPairing (FT.of [false]) (FT.of [true]) := FT.strandPairing false
  have h := congrArg FT.classFunctor.map (RibbonCat.cap'_eq false)
  rw [Functor.map_comp, Functor.map_comp] at h
  erw [FT.classFunctor_map_cap', FT.classFunctor_map_whiskerRight, FT.classFunctor_map_twistPt,
    FT.classFunctor_map_braiding_hom [false] [true], FT.classFunctor_map_cap] at h
  rw [TensorCat.ribbonDim,
    TensorCat.ribbonTrace_eq_of_exactPairing FT.twist (FT.of [false]) (FT.of [true]),
    Category.id_comp, FT.twist_hom_app, FT.twistHom_singleton]
  exact congrArg (fun g => (FT.strandPairing false).coevaluation' ≫ g) h

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The dimension may be computed with an isomorphic object and any of its right duals. -/
theorem ribbonDim_of_iso (θ : 𝟭 C ≅ 𝟭 C) {X Y : C} (e : X ≅ Y) (Y' : C) [ExactPairing Y Y'] :
    TensorCat.ribbonDim θ X = η_ Y Y' ≫ θ.hom.app Y ▷ Y' ≫ (β_ Y Y').hom ≫ ε_ Y Y' := by
  let _ : ExactPairing X Y' := exactPairingCongrLeft e
  rw [TensorCat.ribbonDim, TensorCat.ribbonTrace_eq_of_exactPairing θ X Y', Category.id_comp]
  change (η_ Y Y' ≫ e.inv ▷ Y') ≫ θ.hom.app X ▷ Y' ≫ (β_ X Y').hom ≫ (Y' ◁ e.hom ≫ ε_ Y Y') = _
  have h : e.inv ≫ θ.hom.app X = θ.hom.app Y ≫ e.inv := θ.hom.naturality e.inv
  rw [Category.assoc, ← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc]
  dsimp only [Functor.id_obj]
  rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    e.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- **The image of the trivial circle.** -/
theorem map_circle (F : FT ⥤ C) [F.Braided] (θ : 𝟭 C ≅ 𝟭 C)
    (hF : TensorCat.PreservesTwist F FT.twist θ) {Y : C} (e : F.obj (FT.of [false]) ≅ Y) (Y' : C)
    [ExactPairing Y Y'] :
    F.map circle = Functor.OplaxMonoidal.η F ≫
      (η_ Y Y' ≫ θ.hom.app Y ▷ Y' ≫ (β_ Y Y').hom ≫ ε_ Y Y') ≫ Functor.LaxMonoidal.ε F := by
  rw [← ribbonDim_of_iso θ e Y', TensorCat.ribbonDim_map F hF, circle_eq_ribbonDim]
  simp only [Category.assoc, Functor.Monoidal.η_ε, Category.comp_id,
    Functor.Monoidal.η_ε_assoc]

end Homfly
