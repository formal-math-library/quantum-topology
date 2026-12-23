/-
The copowers by coded vector spaces and the copowers by modules.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Copower
import Canon.Published3.CategoryTheory.Copower

/-!
# Copowers by coded vector spaces

The proofs multiply the objects of a linear category by the objects `V` of a small category that is
equivalent to the finite-dimensional vector spaces.  The vector space of `V` is `Elem V`, that of
the morphisms from the unit to `V`, and the product is the official copower by this space.

## Main results

* `Published3.Links.CodedCopower.exists_copower`: the objects.
* `Published3.Links.CodedCopower.desc_eq`: the morphisms out of them.
* `Published3.Links.CodedCopower.exists_iso_ofFamily`: the functors of two variables.
-/

noncomputable section

namespace Published3.Links.CodedCopower

open CategoryTheory Canon.UnitVect

universe w

variable {k : Type w} [Field k] {C : Type w} [Category.{w} C] [Abelian C] [Linear k C]

/-- A copower of the proofs as an official one, by the vector space of the elements. -/
def official (c : Canon.UnitVect.Copower k C) (V : (code k).Obj) (X : C) :
    Published3.Copower k (Elem V) X where
  obj := c.obj V X
  ι := c.ι V X
  bijective_comp := c.bijective V X

variable (c : Canon.UnitVect.Copower k C)

/-- **The copower** of the proofs is an official one. -/
theorem exists_copower (V : (code k).Obj) (X : C) :
    ∃ (d : Published3.Copower k (Elem V) X) (h : d.obj = c.obj V X),
      ∀ v, d.ι v ≫ eqToHom h = c.ι V X v :=
  ⟨official c V X, rfl, fun _ => Category.comp_id _⟩

/-- **The morphism out of a copower** given by a linear family is the official one. -/
theorem desc_eq {V : (code k).Obj} {X Z : C} (l : Elem V →ₗ[k] (X ⟶ Z)) :
    c.desc l = (official c V X).desc l :=
  c.hom_ext fun v => (c.ι_desc l v).trans ((official c V X).ι_comp_desc l v).symm

variable (k) in
/-- The vector spaces of the elements, as a functor. -/
def elements : (code k).Obj ⥤ FGModuleCat.{w} k where
  obj V := FGModuleCat.of k (Elem V)
  map f := FGModuleCat.ofHom (Linear.rightComp k _ f)
  map_id V := by
    ext v
    exact Category.comp_id v
  map_comp f g := by
    ext v
    exact (Category.assoc v f g).symm

/-- The copowers of the proofs are, as a functor of two variables, the official ones by the vector
spaces of the elements.  The isomorphism respects the universal families. -/
theorem exists_iso (d : ∀ (V : FGModuleCat.{w} k) (X : C), Published3.Copower k V.obj X) :
    ∃ e : c.act ≅ elements k ⋙ copowerFunctor d, ∀ V X v,
      c.ι V X v ≫ (e.hom.app V).app X = (d ((elements k).obj V) X).ι v := by
  let D (V : (code k).Obj) (X : C) : Published3.Copower k (Elem V) X := d ((elements k).obj V) X
  let e (V : (code k).Obj) (X : C) : c.obj V X ≅ (D V X).obj :=
    { hom := c.desc (D V X).ι
      inv := (D V X).desc (c.ι V X)
      hom_inv_id := c.hom_ext fun v => by rw [c.ι_desc_assoc, Copower.ι_comp_desc, Category.comp_id]
      inv_hom_id := Copower.hom_ext _ fun v => by
        rw [Copower.ι_comp_desc_assoc, c.ι_desc, Category.comp_id] }
  have h1 (V : (code k).Obj) {X Y : C} (g : X ⟶ Y) : (c.act.obj V).map g ≫ (e V Y).hom =
      (e V X).hom ≫ (D V X).desc ((Linear.leftComp k _ g).comp (D V Y).ι) :=
    c.hom_ext fun v => by
      rw [c.ι_right_assoc, c.ι_desc, c.ι_desc_assoc, Copower.ι_comp_desc]
      rfl
  have h2 {V W : (code k).Obj} (f : V ⟶ W) (X : C) : (c.act.map f).app X ≫ (e W X).hom =
      (e V X).hom ≫ (D V X).desc ((D W X).ι.comp (Linear.rightComp k _ f)) :=
    c.hom_ext fun v => by
      rw [c.ι_left_assoc, c.ι_desc, c.ι_desc_assoc, Copower.ι_comp_desc]
      rfl
  exact ⟨NatIso.ofComponents (fun V => NatIso.ofComponents (e V) (h1 V))
    fun f => NatTrans.ext (funext (h2 f)), fun V X v => c.ι_desc _ v⟩

/-- **The copower functor** that the proofs build from universal families is the official one. -/
theorem exists_iso_ofFamily (obj : (code k).Obj → C → C) (ι : ∀ V X, Elem V →ₗ[k] (X ⟶ obj V X))
    (h : ∀ V X Z, Function.Bijective fun g : obj V X ⟶ Z ↦ Linear.rightComp k X g ∘ₗ ι V X)
    (d : ∀ (V : FGModuleCat.{w} k) (X : C), Published3.Copower k V.obj X) :
    ∃ e : (Copower.ofFamily obj ι h).act ≅ elements k ⋙ copowerFunctor d, ∀ V X v,
      ι V X v ≫ (e.hom.app V).app X = (d ((elements k).obj V) X).ι v :=
  exists_iso _ d

end Published3.Links.CodedCopower

end
