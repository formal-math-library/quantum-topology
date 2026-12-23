import Canon.HigherFusion.FusionTwo.ModuleTwoCategory
import Canon.Lemmas.StatementNotions.CentralTransformation
import Canon.StatementNotions.PseudonaturalEquivalence

/-!
# The componentwise action on a product of two module 2-categories

* `HigherFusion.SumAction.act`: the action on pairs.
* `HigherFusion.SumAction.data`: with its associativity and unit equivalences, whose components are
  the pairs of components.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]

namespace SumAction

/-- The componentwise action. -/
@[reducible] def act (P : C × M ⥤ᵖ M) (Q : C × N ⥤ᵖ N) : C × (M × N) ⥤ᵖ M × N where
  obj x := (P.obj (x.1, x.2.1), Q.obj (x.1, x.2.2))
  map f := P.map (f.1 ×ₘ f.2.1) ×ₘ Q.map (f.1 ×ₘ f.2.2)
  map₂ η := P.map₂ (η.1 ×ₘ η.2.1) ×ₘ Q.map₂ (η.1 ×ₘ η.2.2)
  map₂_id _ := Prod.ext (P.map₂_id _) (Q.map₂_id _)
  map₂_comp {_ _ f g h} η θ := Prod.ext
    (P.map₂_comp (f := f.1 ×ₘ f.2.1) (g := g.1 ×ₘ g.2.1) (h := h.1 ×ₘ h.2.1) (η.1 ×ₘ η.2.1)
      (θ.1 ×ₘ θ.2.1))
    (Q.map₂_comp (f := f.1 ×ₘ f.2.2) (g := g.1 ×ₘ g.2.2) (h := h.1 ×ₘ h.2.2) (η.1 ×ₘ η.2.2)
      (θ.1 ×ₘ θ.2.2))
  mapId _ := Iso.prod (P.mapId _) (Q.mapId _)
  mapComp f g := Iso.prod (P.mapComp (f.1 ×ₘ f.2.1) (g.1 ×ₘ g.2.1))
    (Q.mapComp (f.1 ×ₘ f.2.2) (g.1 ×ₘ g.2.2))
  map₂_whisker_left f h h' η := Prod.ext
    (P.map₂_whisker_left (f.1 ×ₘ f.2.1) (g := h.1 ×ₘ h.2.1) (h := h'.1 ×ₘ h'.2.1) (η.1 ×ₘ η.2.1))
    (Q.map₂_whisker_left (f.1 ×ₘ f.2.2) (g := h.1 ×ₘ h.2.2) (h := h'.1 ×ₘ h'.2.2) (η.1 ×ₘ η.2.2))
  map₂_whisker_right {_ _ _ f f'} η h := Prod.ext
    (P.map₂_whisker_right (f := f.1 ×ₘ f.2.1) (g := f'.1 ×ₘ f'.2.1) (η.1 ×ₘ η.2.1) (h.1 ×ₘ h.2.1))
    (Q.map₂_whisker_right (f := f.1 ×ₘ f.2.2) (g := f'.1 ×ₘ f'.2.2) (η.1 ×ₘ η.2.2) (h.1 ×ₘ h.2.2))
  map₂_associator f g h := Prod.ext
    (P.map₂_associator (f.1 ×ₘ f.2.1) (g.1 ×ₘ g.2.1) (h.1 ×ₘ h.2.1))
    (Q.map₂_associator (f.1 ×ₘ f.2.2) (g.1 ×ₘ g.2.2) (h.1 ×ₘ h.2.2))
  map₂_left_unitor f := Prod.ext (P.map₂_left_unitor (f.1 ×ₘ f.2.1))
    (Q.map₂_left_unitor (f.1 ×ₘ f.2.2))
  map₂_right_unitor f := Prod.ext (P.map₂_right_unitor (f.1 ×ₘ f.2.1))
    (Q.map₂_right_unitor (f.1 ×ₘ f.2.2))

variable (A : ModuleTwoCategory MC M) (B : ModuleTwoCategory MC N)

set_option backward.isDefEq.respectTransparency false in
/-- The associativity transformation. -/
def assocHom : (MC.tensor.prod (Pseudofunctor.id (M × N))).comp (act A.act B.act) ⟶
    (Prod.reassoc C C (M × N)).toPseudofunctor.comp
      (((Pseudofunctor.id C).prod (act A.act B.act)).comp (act A.act B.act)) where
  app x := A.assoc.hom.app (x.1, x.2.1) ×ₘ B.assoc.hom.app (x.1, x.2.2)
  naturality {x y} f := Iso.prod
    (A.assoc.hom.naturality (a := (x.1, x.2.1)) (b := (y.1, y.2.1)) (f.1 ×ₘ f.2.1))
    (B.assoc.hom.naturality (a := (x.1, x.2.2)) (b := (y.1, y.2.2)) (f.1 ×ₘ f.2.2))
  naturality_naturality {x y f g} η := Prod.ext
    (A.assoc.hom.naturality_naturality (a := (x.1, x.2.1)) (b := (y.1, y.2.1))
      (f := f.1 ×ₘ f.2.1) (g := g.1 ×ₘ g.2.1) (η.1 ×ₘ η.2.1))
    (B.assoc.hom.naturality_naturality (a := (x.1, x.2.2)) (b := (y.1, y.2.2))
      (f := f.1 ×ₘ f.2.2) (g := g.1 ×ₘ g.2.2) (η.1 ×ₘ η.2.2))
  naturality_id x := Prod.ext (A.assoc.hom.naturality_id (x.1, x.2.1))
    (B.assoc.hom.naturality_id (x.1, x.2.2))
  naturality_comp {x y z} f g := Prod.ext
    (A.assoc.hom.naturality_comp (a := (x.1, x.2.1)) (b := (y.1, y.2.1)) (c := (z.1, z.2.1))
      (f.1 ×ₘ f.2.1) (g.1 ×ₘ g.2.1))
    (B.assoc.hom.naturality_comp (a := (x.1, x.2.2)) (b := (y.1, y.2.2)) (c := (z.1, z.2.2))
      (f.1 ×ₘ f.2.2) (g.1 ×ₘ g.2.2))


set_option backward.isDefEq.respectTransparency false in
/-- The unit transformation. -/
def unitHom : (Prod.sectR MC.tensorUnit.unit (M × N)).toPseudofunctor.comp (act A.act B.act) ⟶
    Pseudofunctor.id (M × N) where
  app x := A.unit.hom.app x.1 ×ₘ B.unit.hom.app x.2
  naturality f := Iso.prod (A.unit.hom.naturality f.1) (B.unit.hom.naturality f.2)
  naturality_naturality η := Prod.ext (A.unit.hom.naturality_naturality η.1)
    (B.unit.hom.naturality_naturality η.2)
  naturality_id x := Prod.ext (A.unit.hom.naturality_id x.1) (B.unit.hom.naturality_id x.2)
  naturality_comp f g := Prod.ext (A.unit.hom.naturality_comp f.1 g.1)
    (B.unit.hom.naturality_comp f.2 g.2)


/-- A pair of equivalences is an equivalence. -/
def prodEquivalence {a b : M} {c d : N} (e : a ≌ b) (e' : c ≌ d) :
    Bicategory.Equivalence (a, c) (b, d) :=
  .mkOfAdjointifyCounit (f := e.hom ×ₘ e'.hom) (g := e.inv ×ₘ e'.inv) (Iso.prod e.unit e'.unit)
    (Iso.prod e.counit e'.counit)

open StatementNotions.CentralTransformation in
/-- The component of an equivalence of pseudofunctors. -/
def equivalenceApp {X : Type*} [Bicategory X] {F G : X ⥤ᵖ M} (e : F ≌ G) (x : X) :
    F.obj x ≌ G.obj x :=
  .mkOfAdjointifyCounit (appIso e.unit x) (appIso e.counit x)

set_option backward.isDefEq.respectTransparency false in
/-- The components of the associativity transformation are equivalences. -/
theorem assocHom_isEquivalence :
    Pseudofunctor.StrongTrans.IsPseudonaturalEquivalence (assocHom A B) := fun x =>
  ⟨prodEquivalence (equivalenceApp A.assoc (x.1, x.2.1)) (equivalenceApp B.assoc (x.1, x.2.2)), rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The components of the unit transformation are equivalences. -/
theorem unitHom_isEquivalence :
    Pseudofunctor.StrongTrans.IsPseudonaturalEquivalence (unitHom A B) := fun x =>
  ⟨prodEquivalence (equivalenceApp A.unit x.1) (equivalenceApp B.unit x.2), rfl⟩

/-- The componentwise action with its associativity and unit. -/
noncomputable def data : ActionData MC (M × N) where
  act := act A.act B.act
  assoc := StatementNotions.equivalenceOfTrans (assocHom A B) (assocHom_isEquivalence A B)
  unit := StatementNotions.equivalenceOfTrans (unitHom A B) (unitHom_isEquivalence A B)

end SumAction

end HigherFusion
