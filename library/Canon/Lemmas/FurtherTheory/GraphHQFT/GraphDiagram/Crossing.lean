import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphDiagram.Conj
import Canon.Lemmas.TensorCat.GCrossed.TrivialComponent

/-!
# Crossings of an object with a row

* `FurtherTheory.GraphHQFT.GraphDiagram.crossingIso_naturality_left`,
  `FurtherTheory.GraphHQFT.GraphDiagram.crossingIso_naturality_right`: morphisms slide through
  crossings.
* `FurtherTheory.GraphHQFT.GraphDiagram.μ_map_crossingIso`: the action carries crossings to
  crossings.
-/

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.GraphDiagram

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  [RightRigidCategory C]

/-- A crossing is a crossed braiding followed by the comparison for the row. -/
theorem crossingIso_hom {g : G} {A : C} (hA : S.grading.component g A) (Y : Row S) :
    (crossingIso hA Y).hom = (S.braiding g A hA _).hom ≫ (moveIso g Y).inv ▷ A :=
  rfl

/-- The comparisons for a row and two names of one element. -/
theorem moveIso_congr {g g' : G} (h : g = g') (Y : Row S) :
    eqToHom (congrArg (fun m => (rowFunctor S).obj ((moveRow S m).obj Y)) h) ≫ (moveIso g' Y).hom =
      (moveIso g Y).hom ≫
        eqToHom (congrArg (fun m => (S.action.F m).obj ((rowFunctor S).obj Y)) h) := by
  subst h
  simp

/-- The crossings for two names of one degree. -/
theorem crossingIso_comp_eqToHom {g g' : G} (h : g = g') {A : C} (hA : S.grading.component g A)
    (hA' : S.grading.component g' A) (Y : Row S) :
    (crossingIso hA Y).hom ≫
        eqToHom (congrArg (fun m => (rowFunctor S).obj ((moveRow S m).obj Y)) h) ▷ A =
      (crossingIso hA' Y).hom := by
  subst h
  simp

/-- A morphism slides in front of a row. -/
theorem crossingIso_naturality_left {g : G} {A B : C} (hA : S.grading.component g A)
    (hB : S.grading.component g B) (f : A ⟶ B) (Y : Row S) :
    f ▷ (rowFunctor S).obj Y ≫ (crossingIso hB Y).hom =
      (crossingIso hA Y).hom ≫ (rowFunctor S).obj ((moveRow S g).obj Y) ◁ f := by
  rw [crossingIso_hom, crossingIso_hom, reassoc_of% S.braiding_naturality_left g hA hB f,
    whisker_exchange, Category.assoc]

/-- A morphism of rows slides behind an object and becomes its image under the action. -/
theorem crossingIso_naturality_right {g : G} {A : C} (hA : S.grading.component g A) {Y Y' : Row S}
    {f : (rowFunctor S).obj Y ⟶ (rowFunctor S).obj Y'}
    {f' : (rowFunctor S).obj ((moveRow S g).obj Y) ⟶ (rowFunctor S).obj ((moveRow S g).obj Y')}
    (h : f' ≫ (moveIso g Y').hom = (moveIso g Y).hom ≫ (S.action.F g).map f) :
    A ◁ f ≫ (crossingIso hA Y').hom = (crossingIso hA Y).hom ≫ f' ▷ A := by
  have h' : (S.action.F g).map f ≫ (moveIso g Y').inv = (moveIso g Y).inv ≫ f' := by
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  rw [crossingIso_hom, crossingIso_hom, reassoc_of% S.braiding_naturality_right g A hA f,
    ← comp_whiskerRight, h']
  simp

/-- The comparisons for a row moved by `h` and then by `g`, and by `g` and then by
`g * h * g⁻¹`. -/
theorem moveIso_inv_comp (g h : G) (Y : Row S) :
    (S.action.F (g * h * g⁻¹)).map (moveIso g Y).inv ≫ (moveIso (g * h * g⁻¹)
        ((moveRow S g).obj Y)).inv ≫
          eqToHom (congrArg (rowFunctor S).obj (((moveRow_moveRow (g * h * g⁻¹) g Y).trans
            (congrArg (fun m => (moveRow S m).obj Y) (inv_mul_cancel_right (g * h) g))).trans
              (moveRow_moveRow g h Y).symm)) ≫ (moveIso g ((moveRow S h).obj Y)).hom =
      ((S.action.γ (g * h * g⁻¹) g).hom.app ((rowFunctor S).obj Y) ≫
        eqToHom (congrArg (fun m => (S.action.F m).obj ((rowFunctor S).obj Y))
          (inv_mul_cancel_right (g * h) g))) ≫
        (S.action.γ g h).inv.app ((rowFunctor S).obj Y) ≫
          (S.action.F g).map (moveIso h Y).inv := by
  have h₁ := moveIso_moveRow (S := S) g h Y
  have h₂ := moveIso_moveRow (S := S) (g * h * g⁻¹) g Y
  have h₃ := moveIso_congr (S := S) (inv_mul_cancel_right (g * h) g) Y
  rw [← cancel_mono ((S.action.F g).map (moveIso h Y).hom ≫
    (S.action.γ g h).hom.app ((rowFunctor S).obj Y))]
  simp only [Category.assoc]
  rw [h₁, ← cancel_epi ((moveIso (g * h * g⁻¹) ((moveRow S g).obj Y)).hom ≫
    (S.action.F (g * h * g⁻¹)).map (moveIso g Y).hom)]
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_assoc, Iso.inv_hom_id_app,
    Category.comp_id]
  rw [reassoc_of% h₂, ← h₃]
  simp

/-- The functor of `g` carries a crossing to the crossing of the images. -/
theorem μ_map_crossingIso (g : G) {h : G} {A : C} (hA : S.grading.component h A) (Y : Row S) :
    μ (S.action.F g) A _ ≫ (S.action.F g).map (crossingIso hA Y).hom =
      (S.action.F g).obj A ◁ (moveIso g Y).inv ≫
        (crossingIso (S.map_component g h A hA) ((moveRow S g).obj Y)).hom ≫
          (eqToHom (congrArg (rowFunctor S).obj (((moveRow_moveRow (g * h * g⁻¹) g Y).trans
            (congrArg (fun m => (moveRow S m).obj Y) (inv_mul_cancel_right (g * h) g))).trans
              (moveRow_moveRow g h Y).symm)) ≫ (moveIso g ((moveRow S h).obj Y)).hom) ▷
                (S.action.F g).obj A ≫ μ (S.action.F g) _ A := by
  have ha := S.braiding_action g h A hA ((rowFunctor S).obj Y)
  have hn := S.braiding_naturality_right (g * h * g⁻¹) _ (S.map_component g h A hA)
    (moveIso g Y).inv
  have hm := moveIso_inv_comp (S := S) g h Y
  have ha' : μ (S.action.F g) A _ ≫ (S.action.F g).map (S.braiding h A hA _).hom =
      (S.braiding (g * h * g⁻¹) ((S.action.F g).obj A) (S.map_component g h A hA) _).hom ≫
        (((S.action.γ (g * h * g⁻¹) g).hom.app _ ≫ eqToHom (congrArg (fun m =>
          (S.action.F m).obj ((rowFunctor S).obj Y)) (inv_mul_cancel_right (g * h) g))) ≫
            (S.action.γ g h).inv.app _) ▷ (S.action.F g).obj A ≫ μ (S.action.F g) _ A := by
    rw [← cancel_mono (δ (S.action.F g) _ A ≫ (S.action.γ g h).hom.app _ ▷ _)]
    simp only [Category.assoc]
    rw [ha]
    simp
  rw [crossingIso_hom, crossingIso_hom, Functor.map_comp, reassoc_of% ha', Category.assoc,
    reassoc_of% hn, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, hm]
  simp

end FurtherTheory.GraphHQFT.GraphDiagram

end
