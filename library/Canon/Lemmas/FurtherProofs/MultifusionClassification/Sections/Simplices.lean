import Canon.HigherFusion.FusionTwo.Classification.Superspace
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Kan.ActionPresheaf
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Kan.MapSpace
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Involutive
import Mathlib.CategoryTheory.Elements

/-!
# The category of simplices of a superspace

The simplices of a superspace are the objects of a category on which `ℤ/2` acts freely: a morphism
is a simplicial operator together with a change of the simplex by signs at its vertices. Signs at
the vertices act through their differences, and equal signs at all vertices give the involution.

## Main definitions

* `SignedSimplex`: the category of simplicial operators with signs at the vertices.
* `Simplices X`: the category of simplices of a presheaf `X` on the simplicial operators with
  simplices of `Bℤ/2`, such as a superspace.
* `simplicesInvolution X`: its involution.
* `simplices`: the functor that sends a presheaf to the category of its simplices.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherFusion

namespace FurtherProofs.MultifusionClassification

/-- The objects of the simplex category, as objects of the category of simplicial operators with
signs at the vertices. -/
structure SignedSimplex where
  /-- The object of the simplex category. -/
  of : SimplexCategory

namespace SignedSimplex

/-- The differences of signs at the vertices. -/
def differences {n : ℕ} (p : Fin (n + 1) → Parity.{u}) : ComposableArrows ParityCat.{u} n where
  obj _ := SingleObj.star _
  map {i j} _ := (p j * p i : Parity)
  map_id i := Parity.mul_self (p i)
  map_comp {i j k} _ _ := by
    change p k * p i = (p k * p j) * (p j * p i)
    rw [mul_assoc, ← mul_assoc (p j), Parity.mul_self, one_mul]

instance : Category.{u} SignedSimplex where
  Hom m n := (Fin (m.of.len + 1) → Parity.{u}) × (m.of ⟶ n.of)
  id m := (1, 𝟙 m.of)
  comp f g := (f.1 * g.1 ∘ f.2.toOrderHom, f.2 ≫ g.2)
  id_comp f := Prod.ext (one_mul _) (Category.id_comp f.2)
  comp_id f := Prod.ext (mul_one _) (Category.comp_id f.2)
  assoc f g h := Prod.ext (mul_assoc _ _ _) (Category.assoc f.2 g.2 h.2)

/-- Signs at the vertices act through their differences. -/
def toAction : SignedSimplex ⥤ ActionSimplex BZTwo.{u}.X where
  obj n := ⟨n.of⟩
  map f := (differences f.1, f.2)
  map_id n := Prod.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun i j _ => by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact one_mul (1 : Parity)) rfl
  map_comp f g := Prod.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun i j _ => by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact mul_mul_mul_comm (f.1 j) _ (f.1 i) _) rfl

end SignedSimplex

variable (X : (ActionSimplex BZTwo.{u}.X)ᵒᵖ ⥤ Type u)

/-- The category of simplices of a presheaf on the simplicial operators with simplices of
`Bℤ/2`, such as a superspace. -/
abbrev Simplices : Type u := (SignedSimplex.toAction.op ⋙ X).Elements

/-- The same sign at all vertices. -/
def SignedSimplex.constant (n : SignedSimplex) (z : Parity.{u}) : n ⟶ n := (fun _ => z, 𝟙 n.of)

theorem SignedSimplex.toAction_constant (n : SignedSimplex) (z : Parity.{u}) :
    toAction.map (n.constant z) = 𝟙 _ :=
  Prod.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun i j _ => by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact Parity.mul_self z) rfl

/-- The involution of the category of simplices. -/
noncomputable def simplicesInvolution : IdInvolution (Simplices X) where
  app x := ⟨(x.1.unop.constant Parity.odd).op,
    (ConcreteCategory.congr_hom (congrArg (fun f => X.map f.op)
      (x.1.unop.toAction_constant _)) x.2).trans (X.map_id_apply _ x.2)⟩
  naturality f := Subtype.ext (Quiver.Hom.unop_inj
    (Prod.ext (mul_comm _ f.1.unop.1) ((Category.id_comp _).trans (Category.comp_id _).symm)))
  square _ := Subtype.ext (Quiver.Hom.unop_inj
    (Prod.ext (funext fun _ => Parity.mul_self _) (Category.comp_id _)))

/-- The categories of simplices, with their involutions. -/
noncomputable def simplices : ((ActionSimplex BZTwo.{u}.X)ᵒᵖ ⥤ Type u) ⥤ InvolutiveCat.{u} where
  obj X := { carrier := Simplices X, involution := simplicesInvolution X }
  map f := ⟨CategoryOfElements.map (Functor.whiskerLeft _ f), fun _ => rfl⟩

end FurtherProofs.MultifusionClassification
