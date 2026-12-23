import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Types.Basic

/-!
# Pseudosections of a diagram of categories over a diagram of sets

For a diagram `P` of sets and a diagram `K` of categories on the same category, a pseudosection
assigns an object of `K d` to every element of `P d` and an isomorphism at every arrow, compatibly
with composition.  For groupoid values these are the coherent transformations from the discrete
spaces of `P` to the nerves of `K`.

## Main definitions

* `HigherFusion.PseudoSection P K`: the category of pseudosections.
* `HigherFusion.PseudoSection.precomp`: restriction along a map of the diagrams of sets.
* `HigherFusion.PseudoSection.eval`: the value at an element.
-/

universe w v u

open CategoryTheory

namespace HigherFusion

variable {D : Type} [SmallCategory D]

/-- An object over every element, with isomorphisms along the arrows. -/
structure PseudoSection (P : D ⥤ Type w) (K : D ⥤ Cat.{v, u}) where
  /-- The object over an element. -/
  obj : ∀ {d : D}, P.obj d → K.obj d
  /-- The isomorphism along an arrow. -/
  iso : ∀ {d d' : D} (f : d ⟶ d') (x : P.obj d),
    (K.map f).toFunctor.obj (obj x) ≅ obj (P.map f x)
  /-- Along an identity it is the identity. -/
  iso_id : ∀ {d : D} (x : P.obj d), (iso (𝟙 d) x).hom =
    eqToHom (by simp)
  /-- Along a composite it is the composite. -/
  iso_comp : ∀ {d d' d'' : D} (f : d ⟶ d') (g : d' ⟶ d'') (x : P.obj d),
    (iso (f ≫ g) x).hom = eqToHom (by simp) ≫ (K.map g).toFunctor.map (iso f x).hom ≫
      (iso g (P.map f x)).hom ≫ eqToHom (by simp)

namespace PseudoSection

variable {P Q : D ⥤ Type w} {K : D ⥤ Cat.{v, u}}

/-- A morphism of pseudosections: a morphism over every element, natural along the arrows. -/
@[ext]
structure Hom (φ ψ : PseudoSection P K) where
  /-- The morphism over an element. -/
  app : ∀ {d : D} (x : P.obj d), φ.obj x ⟶ ψ.obj x
  /-- It commutes with the isomorphisms along arrows. -/
  naturality : ∀ {d d' : D} (f : d ⟶ d') (x : P.obj d),
    (φ.iso f x).hom ≫ app (P.map f x) = (K.map f).toFunctor.map (app x) ≫ (ψ.iso f x).hom

/-- The category of pseudosections. -/
instance category : Category (PseudoSection P K) where
  Hom := Hom
  id φ := { app := fun _ => 𝟙 _, naturality := fun _ _ => by simp }
  comp f g :=
    { app := fun x => f.app x ≫ g.app x
      naturality := fun u x => by
        rw [← Category.assoc, f.naturality, Category.assoc, g.naturality, Functor.map_comp,
          Category.assoc] }
  id_comp f := Hom.ext (funext fun _ => funext fun _ => Category.id_comp _)
  comp_id f := Hom.ext (funext fun _ => funext fun _ => Category.comp_id _)
  assoc f g h := Hom.ext (funext fun _ => funext fun _ => Category.assoc _ _ _)

/-- Two morphisms of pseudosections with the same components are equal. -/
@[ext]
theorem hom_ext {φ ψ : PseudoSection P K} {f g : φ ⟶ ψ}
    (h : ∀ {d : D} (x : P.obj d), f.app x = g.app x) : f = g :=
  Hom.ext (funext fun _ => funext fun x => h x)

/-- The value at an element, as a functor. -/
def eval {d : D} (x : P.obj d) : PseudoSection P K ⥤ K.obj d where
  obj φ := φ.obj x
  map f := f.app x
  map_id _ := rfl
  map_comp _ _ := rfl

/-- An equality of elements moves through the isomorphisms along arrows. -/
theorem iso_congr (φ : PseudoSection P K) {d d' : D} (f : d ⟶ d') {x y : P.obj d} (h : x = y) :
    (φ.iso f x).hom = eqToHom (by rw [h]) ≫ (φ.iso f y).hom ≫ eqToHom (by rw [h]) := by
  subst h
  simp

/-- Restriction of pseudosections along a map of the diagrams of sets. -/
def precomp (α : Q ⟶ P) : PseudoSection P K ⥤ PseudoSection Q K where
  obj φ :=
    { obj := fun x => φ.obj (α.app _ x)
      iso := fun f x => φ.iso f (α.app _ x) ≪≫
        eqToIso (congrArg φ.obj (NatTrans.naturality_apply α f x).symm)
      iso_id := fun x => by simp [φ.iso_id]
      iso_comp := fun f g x => by
        simp only [Iso.trans_hom, eqToIso.hom, φ.iso_comp, Functor.map_comp, eqToHom_map,
          Category.assoc]
        have h : P.map f (α.app _ x) = α.app _ (Q.map f x) :=
          (NatTrans.naturality_apply α f x).symm
        rw [φ.iso_congr g h]
        simp only [Category.assoc, eqToHom_trans] }
  map f :=
    { app := fun x => f.app (α.app _ x)
      naturality := fun u x => by
        have := f.naturality u (α.app _ x)
        simp only [Iso.trans_hom, eqToIso.hom, Category.assoc]
        rw [reassoc_of% this.symm]
        congr 1
        exact (eqToHom_naturality (fun y => f.app y) (NatTrans.naturality_apply α u x).symm).symm }

end PseudoSection

end HigherFusion
