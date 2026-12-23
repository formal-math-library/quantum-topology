/-
Conjugation by endomorphisms of the objects of a linear Gray category.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Summand.Inclusion

/-!
# Conjugation by endomorphisms

Endomorphisms `κ i` of the objects of a linear Gray category may commute strictly with all
morphisms up to an automorphism `σ`: `κ ⊗ α = σ α ⊗ κ`.  Then they do so in the linear Gray category
of summands.

* `FurtherProofs.GrayCategories.Conjugates D κ σ`: this property.
* `FurtherProofs.GrayCategories.Conjugates.summand`: it passes to summands.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k] {ι : Type}

/-- Endomorphisms `κ i` of the objects *conjugate* as the strict functor `σ` does if tensoring with
them on the left is `σ`, followed by tensoring with them on the right. -/
def Conjugates (D : LinearGrayCat.{w, u} k ι) (κ : ∀ i, D.hom i i) (σ : D ⟶ D) : Prop :=
  ∀ {i j : ι} {x y : D.hom i j} {f g : x ⟶ y} (α : f ⟶ g),
    cell (((D.left (κ i)).map x y).map α) =
      cell (((D.right (κ j)).map _ _).map (((σ.fn i j).map x y).map α))

variable {D : LinearGrayCat.{w, u} k ι} {κ : ∀ i, D.hom i i} {σ : D ⟶ D}

theorem Conjugates.cell_boxMap (h : Conjugates D κ σ) {i j : ι} {x y : D.hom i j} {f g : x ⟶ y}
    (α : f ⟶ g) : cell ((toBox D).map (𝟙 (𝟙 (κ i))) α) =
      cell ((toBox D).map (((σ.fn i j).map x y).map α) (𝟙 (𝟙 (κ j)))) :=
  (cell_id_boxMap _ _).trans ((h α).trans (cell_boxMap_id _ _).symm)

/-- Conjugation passes to summands. -/
theorem Conjugates.summand (h : Conjugates D κ σ) :
    Conjugates (Summand.functor.obj D) (fun i => Summand.whole (κ i)) (Summand.functor.map σ) :=
  fun _ => TwoCatCore.cell_of_total (Summand.total_eq (h.cell_boxMap _) (h.cell_boxMap _)
    (h.cell_boxMap _) (h.cell_boxMap _) (h.cell_boxMap _))

end FurtherProofs.GrayCategories
