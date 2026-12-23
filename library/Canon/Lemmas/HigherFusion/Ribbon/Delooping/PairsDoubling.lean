import Canon.Lemmas.HigherFusion.Ribbon.Delooping.Additive
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.RibbonPairs
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Every object is a retract of a ribbon pair

Two copies of an object, exchanged with the automorphism that unwinds its evaluation on one of
them, have an automorphism whose square unwinds the evaluation.  So in the enlargement of a
braided category with duals every object of the category is a retract of a ribbon pair, although
the category may have no ribbon pairs but the unit.

## Main results

* `HigherFusion.exists_root_unwinds`: the automorphism of the two copies.
* `HigherFusion.Enlargement.exists_ribbonPair_retract`: the retractions.
* `HigherFusion.Enlargement.unwinds_of_retract`: the retractions detect what unwinds.
-/

open CategoryTheory MonoidalCategory Limits

attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon CategoryTheory.Mat_.embeddingFunctorMonoidal
  CategoryTheory.Mat_.embeddingBraided

noncomputable section

universe v u

namespace HigherFusion

open Pivotal (monodromy monodromy_naturality_left monodromy_naturality_right)

/-- Two copies of `X` have an automorphism whose square is the one that unwinds `X` on each. -/
theorem exists_root_unwinds {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] [BraidedCategory C] {X Z : C} [HasRightDual X] [HasRightDual Z]
    {i j : X ⟶ Z} {p q : Z ⟶ X} (hip : i ≫ p = 𝟙 X) (hjq : j ≫ q = 𝟙 X) (hiq : i ≫ q = 0)
    (hjp : j ≫ p = 0) (hsum : p ≫ i + q ≫ j = 𝟙 Z) {w : X ≅ X} (hw : Unwinds X Xᘁ w.hom) :
    ∃ t : Z ≅ Z, Unwinds Z Zᘁ (t.hom ≫ t.hom) := by
  let t : Z ≅ Z :=
    { hom := p ≫ j + q ≫ w.hom ≫ i
      inv := q ≫ i + p ≫ w.inv ≫ j
      hom_inv_id := by
        simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, reassoc_of% hjq,
          reassoc_of% hiq, reassoc_of% hjp, reassoc_of% hip, zero_comp, comp_zero, add_zero,
          zero_add, Iso.hom_inv_id_assoc]
        exact hsum
      inv_hom_id := by
        simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, reassoc_of% hjq,
          reassoc_of% hiq, reassoc_of% hjp, reassoc_of% hip, zero_comp, comp_zero, add_zero,
          zero_add, Iso.inv_hom_id_assoc]
        exact (add_comm _ _).trans hsum }
  have hi : i ≫ t.hom ≫ t.hom = w.hom ≫ i := by
    simp [t, reassoc_of% hip, reassoc_of% hiq, reassoc_of% hjp, reassoc_of% hjq]
  have hj : j ≫ t.hom ≫ t.hom = w.hom ≫ j := by
    simp [t, reassoc_of% hip, reassoc_of% hiq, reassoc_of% hjp, reassoc_of% hjq]
  refine ⟨t, ?_⟩
  have key : ∀ k : X ⟶ Z, k ≫ t.hom ≫ t.hom = w.hom ≫ k →
      Zᘁ ◁ k ≫ Zᘁ ◁ (t.hom ≫ t.hom) ≫ monodromy Zᘁ Z ≫ ε_ Z Zᘁ = Zᘁ ◁ k ≫ ε_ Z Zᘁ := by
    intro k hk
    rw [← whiskerLeft_comp_assoc, hk, whiskerLeft_comp_assoc,
      reassoc_of% monodromy_naturality_right, ← rightAdjointMate_comp_evaluation,
      ← reassoc_of% monodromy_naturality_left (kᘁ) X, whisker_exchange_assoc, hw]
  unfold Unwinds
  rw [← cancel_epi (Zᘁ ◁ 𝟙 Z)]
  simp only [← hsum, MonoidalPreadditive.whiskerLeft_add, whiskerLeft_comp, Preadditive.add_comp,
    Category.assoc]
  have e₁ := key i hi
  have e₂ := key j hj
  simp only [whiskerLeft_comp, Category.assoc] at e₁ e₂
  rw [e₁, e₂]

/-- The two members of a family of two, as retracts. -/
theorem exists_two_summands {D : Type u} [Category.{v} D] [Preadditive D] (f : Fin 2 → D) :
    ∃ (i : (Mat_.embedding D).obj (f 0) ⟶ Mat_.mk (Fin 2) f)
      (j : (Mat_.embedding D).obj (f 1) ⟶ Mat_.mk (Fin 2) f)
      (p : Mat_.mk (Fin 2) f ⟶ (Mat_.embedding D).obj (f 0))
      (q : Mat_.mk (Fin 2) f ⟶ (Mat_.embedding D).obj (f 1)),
      i ≫ p = 𝟙 _ ∧ j ≫ q = 𝟙 _ ∧ i ≫ q = 0 ∧ j ≫ p = 0 ∧ p ≫ i + q ≫ j = 𝟙 _ := by
  let F : Fin 2 → Mat_ D := fun k => (Mat_.embedding D).obj (f k)
  let e : Mat_.mk (Fin 2) f ≅ ⨁ F := (Mat_.mk (Fin 2) f).isoBiproductEmbedding
  refine ⟨biproduct.ι F 0 ≫ e.inv, biproduct.ι F 1 ≫ e.inv, e.hom ≫ biproduct.π F 0,
    e.hom ≫ biproduct.π F 1, ?_, ?_, ?_, ?_, ?_⟩
  · simp [biproduct.ι_π_self F 0, F]
  · simp [biproduct.ι_π_self F 1, F]
  · simp [biproduct.ι_π_ne F (show (0 : Fin 2) ≠ 1 by decide)]
  · simp [biproduct.ι_π_ne F (show (1 : Fin 2) ≠ 0 by decide)]
  · have h := congrArg (fun g => e.hom ≫ g ≫ e.inv)
      ((Fin.sum_univ_two (fun k => biproduct.π F k ≫ biproduct.ι F k)).symm.trans biproduct.total)
    simpa using h

namespace Enlargement

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- An endomorphism of the enlargement unwinds as soon as it does in the matrices. -/
theorem unwinds_of_toMat {z : Enlargement C} {r : z ⟶ z}
    (h : Unwinds (FamilyExpr.eval z) (FamilyExpr.eval z)ᘁ r.hom) : Unwinds z zᘁ r :=
  InducedCategory.hom_ext h

/-- **Every object is a retract of a ribbon pair in the enlargement**, so that what unwinds its
evaluation is carried to the square of the automorphism. -/
theorem exists_ribbonPair_retract (x : C) :
    ∃ (a : RibbonPair (Enlargement C)) (i : (incl C).obj x ⟶ a.obj)
      (p : a.obj ⟶ (incl C).obj x), i ≫ p = 𝟙 _ := by
  let M : Mat_ (FreeAb C) := FamilyExpr.eval (FamilyExpr.family ![x, x])
  let X : Mat_ (FreeAb C) := (Mat_.embedding (FreeAb C)).obj ⟨x⟩
  obtain ⟨i, j, p, q, hip, hjq, hiq, hjp, hsum⟩ :=
    exists_two_summands fun k : Fin 2 => (⟨![x, x] k⟩ : FreeAb C)
  obtain ⟨w, hw⟩ := exists_unwinds X Xᘁ
  obtain ⟨t, ht⟩ := exists_root_unwinds (X := X) (Z := M) (i := i) (j := j) (p := p) (q := q)
    hip hjq hiq hjp hsum hw
  exact ⟨⟨FamilyExpr.family ![x, x], InducedCategory.isoMk t, unwinds_of_toMat ht⟩,
    InducedCategory.homMk i, InducedCategory.homMk p, InducedCategory.hom_ext hip⟩

/-- An endomorphism of an object that the inclusion in a ribbon pair carries to the square of
its automorphism unwinds the evaluation. -/
theorem unwinds_of_retract {x : C} {a : RibbonPair (Enlargement C)}
    {i : (incl C).obj x ⟶ a.obj} {p : a.obj ⟶ (incl C).obj x} (hi : i ≫ p = 𝟙 _) {s : x ⟶ x}
    (hs : (incl C).map s ≫ i = i ≫ a.twist.hom ≫ a.twist.hom) : Unwinds x xᘁ s :=
  Unwinds.of_map (incl C)
    (@Unwinds.congr _ _ _ _ ((incl C).obj x) ((incl C).obj xᘁ) _
      (Functor.Monoidal.mapExactPairing (incl C) x xᘁ) _ _
      (Unwinds.of_splitMono hi a.unwinds hs))

end Enlargement

end HigherFusion

end
