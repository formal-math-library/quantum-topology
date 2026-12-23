import Canon.HigherCat.Gamma
import Canon.Lemmas.HigherCat.IsoNerveArrows
import Canon.Lemmas.HigherCat.OneFoldSegal
import Canon.Lemmas.HigherCat.WeakEquivalence
import Mathlib.CategoryTheory.Category.Cat

/-!
# Functors from Segal's category to categories and their classification diagrams

A functor `G` from Segal's category `Γ` to the category of categories gives a functor from `Γ`
to 1-uple simplicial spaces by taking classification diagrams: `HigherCat.gammaNerve G`. When
`G` satisfies Segal's condition, that is, when the functor from `G⟨m⟩` to the `m`-fold power of
`G⟨1⟩` induced by the Segal maps is an equivalence of categories for every `m`, the category
`G⟨1⟩` is symmetric monoidal and `gammaNerve G` is the symmetric monoidal complete Segal space
it presents. This file has the constructions and the two facts about nerves that the Segal
condition of `gammaNerve G` rests on.

## Main definitions

* `HigherCat.isoNerveMap F`: the map of classification diagrams induced by a functor.
* `HigherCat.isoNerveFunctor`: the classification diagram as a functor.
* `HigherCat.gammaNerve G`: the functor from `Γ` to 1-uple simplicial spaces of a functor from
  `Γ` to categories.
* `HigherCat.isoNervePoint a`, `HigherCat.isoNerveObj x`: the bijection between the objects of
  a category and the points of the level `(0, 0)` of its classification diagram.

## Main statements

* `HigherCat.isWeakEquivalence_pi_lift_nerveMap`: functors that together form an equivalence
  to a product of categories induce a weak homotopy equivalence to the product of the nerves.
* `HigherCat.isEquivalence_pi_core_whiskeringRight`: such functors also form an equivalence
  on the groupoids of diagrams of a given shape.
-/

universe v u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat

section IsoNerveMap

variable {C D E : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} E]

/-- The map of classification diagrams induced by a functor: a chain of arrows and the
isomorphisms between chains are sent to their images. -/
def isoNerveMap (F : C ⥤ D) : isoNerve C ⟶ isoNerve D where
  app n := nerveMap ((Functor.whiskeringRight (Fin (n.unop.len + 1)) C D).obj F).core
  naturality _ _ _ := rfl

/-- The identity functor induces the identity map of classification diagrams. -/
theorem isoNerveMap_id : isoNerveMap (𝟭 C) = 𝟙 (isoNerve C) := rfl

/-- A composite of functors induces the composite of the induced maps of classification
diagrams. -/
theorem isoNerveMap_comp (F : C ⥤ D) (G : D ⥤ E) :
    isoNerveMap (F ⋙ G) = isoNerveMap F ≫ isoNerveMap G := rfl

end IsoNerveMap

/-- The classification diagram as a functor from the category of categories to simplicial
spaces. -/
def isoNerveFunctor : Cat.{v, u} ⥤ SimplicialObject SSet.{max u v} where
  obj C := isoNerve C
  map F := isoNerveMap F.toFunctor
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor from Segal's category `Γ` to 1-uple simplicial spaces given by a functor `G`
from `Γ` to categories: its value at `⟨m⟩` is the classification diagram of the category
`G⟨m⟩`. -/
def gammaNerve (G : SegalGamma ⥤ Cat.{v, u}) : SegalGamma ⥤ NUpleSimplicialSpace.{max u v} 1 :=
  G ⋙ isoNerveFunctor ⋙ NUpleSimplicialSpace.ofSimplicial

section Points

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- The point of the classification diagram of a category given by an object: the chain of no
arrows on that object, a vertex of the nerve of the groupoid of such chains. -/
def isoNervePoint (a : C) : ((isoNerve C) _⦋0⦌) _⦋0⦌ :=
  ((isoNerveIncl C).app (op ⦋0⦌)).app (op ⦋0⦌) (ComposableArrows.mk₀ a)

/-- The object of a category underlying a point of its classification diagram. -/
def isoNerveObj (x : ((isoNerve C) _⦋0⦌) _⦋0⦌) : C :=
  (x.obj 0).of.obj 0

/-- The object underlying the point given by an object `a` is `a`. -/
theorem isoNerveObj_isoNervePoint (a : C) : isoNerveObj (isoNervePoint a) = a := rfl

/-- Every point of the classification diagram is the point given by its underlying object. -/
theorem isoNervePoint_isoNerveObj (x : ((isoNerve C) _⦋0⦌) _⦋0⦌) :
    isoNervePoint (isoNerveObj x) = x := by
  refine ComposableArrows.ext₀ ?_
  change Core.mk (ComposableArrows.mk₀ ((x.obj 0).of.obj 0)) = x.obj 0
  have h : ComposableArrows.mk₀ ((x.obj 0).of.obj 0) = (x.obj 0).of := ComposableArrows.ext₀ rfl
  rw [h]

/-- Different objects give different points of the classification diagram. -/
theorem isoNervePoint_injective : Function.Injective (isoNervePoint (C := C)) :=
  fun _ _ h => congrArg isoNerveObj h

/-- The map of classification diagrams induced by a functor sends the point of an object to the
point of its image. -/
theorem isoNerveMap_app_isoNervePoint (F : C ⥤ D) (a : C) :
    ((isoNerveMap F).app (op ⦋0⦌)).app (op ⦋0⦌) (isoNervePoint a) = isoNervePoint (F.obj a) := by
  refine ComposableArrows.ext₀ ?_
  change Core.mk (ComposableArrows.mk₀ a ⋙ F) = Core.mk (ComposableArrows.mk₀ (F.obj a))
  have h : ComposableArrows.mk₀ a ⋙ F = ComposableArrows.mk₀ (F.obj a) := ComposableArrows.ext₀ rfl
  rw [h]

end Points

section NervePi

variable {ι : Type} (H : ι → Type u) [∀ i, Category.{v} (H i)]

/-- The nerve of a product of categories, with the maps induced by the projections, is the
product of the nerves: a chain of arrows of the product is a family of chains. -/
def nervePiIsLimit :
    IsLimit (Fan.mk (nerve (∀ i, H i)) fun i => nerveMap (Pi.eval H i)) :=
  Fan.IsLimit.mk _
    (fun s =>
      { app := fun k => ↾fun x =>
          (Functor.pi' fun i => ((s.proj i).app k x : Fin (k.unop.len + 1) ⥤ H i) :
            Fin (k.unop.len + 1) ⥤ ∀ i, H i)
        naturality := fun k l f => by
          ext x
          refine Functor.pi_ext _ _ fun i => ?_
          exact congrArg (fun φ => φ x) ((s.proj i).naturality f) })
    (fun s i => by
      ext k x
      rfl)
    (fun s m hm => by
      ext k x
      refine Functor.pi_ext _ _ fun i => ?_
      exact congrArg (fun φ : s.pt ⟶ nerve (H i) => φ.app k x) (hm i))

variable {H} in
/-- Functors from a category `A` that together form an equivalence from `A` to a product of
categories induce a weak homotopy equivalence from the nerve of `A` to the product of the
nerves. -/
theorem isWeakEquivalence_pi_lift_nerveMap {A : Type u} [Category.{v} A] (F : ∀ i, A ⥤ H i)
    (hF : (Functor.pi' F).IsEquivalence) :
    IsWeakEquivalence (Pi.lift fun i => nerveMap (F i)) := by
  have e : Pi.lift (fun i => nerveMap (F i)) =
      nerveMap (Functor.pi' F) ≫
        ((nervePiIsLimit H).conePointUniqueUpToIso (limit.isLimit _)).hom := by
    apply Limits.Pi.hom_ext
    intro i
    rw [Pi.lift_π, Category.assoc]
    erw [IsLimit.conePointUniqueUpToIso_hom_comp]
    rfl
  rw [e]
  exact (isWeakEquivalence_nerveMap_of_isEquivalence _).comp (isWeakEquivalence_of_isIso _)

end NervePi

section CorePi

variable {ι : Type} {A : Type u} [Category.{v} A] {H : ι → Type u} [∀ i, Category.{v} (H i)]

/-- Functors `S i` from a category `A` that together form an equivalence from `A` to a product
of categories also form an equivalence from the groupoid of diagrams of shape `J` in `A` and
their isomorphisms to the product of the groupoids of diagrams of shape `J` in the factors. -/
theorem isEquivalence_pi_core_whiskeringRight (J : Type) [SmallCategory J] (S : ∀ i, A ⥤ H i)
    (hS : (Functor.pi' S).IsEquivalence) :
    (Functor.pi' fun i =>
      ((Functor.whiskeringRight J A (H i)).obj (S i)).core).IsEquivalence where
  faithful :=
    { map_injective := fun {X Y} f g h => by
        apply Core.hom_ext
        ext j
        apply (Functor.pi' S).map_injective
        funext i
        exact congrArg (fun φ : ((Functor.whiskeringRight J A (H i)).obj (S i)).core.obj X ⟶
          ((Functor.whiskeringRight J A (H i)).obj (S i)).core.obj Y => φ.iso.hom.app j)
          (congrFun h i) }
  full :=
    { map_surjective := fun {X Y} g => by
        let T := Functor.pi' S
        let e : ∀ j : J, X.of.obj j ≅ Y.of.obj j := fun j =>
          T.preimageIso (Pi.isoMk fun i => (g i).iso.app j)
        have he : ∀ (j : J) (i : ι), (S i).map (e j).hom = (g i).iso.hom.app j := fun j i =>
          congrFun (T.map_preimage (Pi.isoMk fun i => (g i).iso.app j).hom) i
        refine ⟨⟨NatIso.ofComponents e fun {j j'} u => ?_⟩, funext fun i => ?_⟩
        · apply T.map_injective
          funext i
          change (S i).map (X.of.map u ≫ (e j').hom) = (S i).map ((e j).hom ≫ Y.of.map u)
          rw [Functor.map_comp, Functor.map_comp, he, he]
          exact (g i).iso.hom.naturality u
        · apply Core.hom_ext
          ext j
          exact he j i }
  essSurj :=
    { mem_essImage := fun Z => by
        let T := Functor.pi' S
        let Z' : J ⥤ ∀ i, H i := Functor.pi' fun i => (Z i).of
        refine ⟨Core.mk (Z' ⋙ T.inv), ⟨Pi.isoMk fun i => ?_⟩⟩
        exact (Groupoid.isoEquivHom _ _).symm
          ⟨Functor.isoWhiskerRight (Functor.isoWhiskerLeft Z' T.asEquivalence.counitIso)
            (Pi.eval H i)⟩ }

end CorePi

end HigherCat
