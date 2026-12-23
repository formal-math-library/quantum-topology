import Canon.Lemmas.HigherCat.GammaNerve
import Canon.Lemmas.HigherCat.OrderedMonoidNerve

/-!
# Monomorphisms of functors from Segal's category

A natural transformation of functors from Segal's category `Γ` to n-uple simplicial spaces is
a monomorphism exactly when it is injective on the simplices of every level, and an
epimorphism is surjective on them. Maps that the tests of dualizable objects use are
monomorphisms: the map induced by an injective monotone homomorphism of preordered
commutative monoids, every map out of the constant functor on a point, and the map of
classification diagrams induced by a faithful functor that is injective on objects.

## Main statements

* `HigherCat.mono_iff_injective_app`: monomorphisms are the levelwise injective maps.
* `HigherCat.surjective_app_of_epi`: epimorphisms are levelwise surjective.
* `HigherCat.mono_orderedGamma_map`, `HigherCat.mono_of_subsingleton`,
  `HigherCat.isoNerveMap_app_app_injective`: the examples.
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {n : ℕ}

/-- A natural transformation of functors from Segal's category to n-uple simplicial spaces is
a monomorphism exactly when each of its components is injective on the simplices of every
level. -/
theorem mono_iff_injective_app {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : A ⟶ B) :
    Mono F ↔ ∀ (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ) (l : SimplexCategoryᵒᵖ),
      Function.Injective (((F.app m).app k).app l) := by
  constructor
  · intro h m k l
    have : Mono (F.app m) := (NatTrans.mono_iff_mono_app F).1 inferInstance m
    have : Mono ((F.app m).app k) := (NatTrans.mono_iff_mono_app (F.app m)).1 inferInstance k
    have : Mono (((F.app m).app k).app l) :=
      (NatTrans.mono_iff_mono_app ((F.app m).app k)).1 inferInstance l
    exact (mono_iff_injective _).1 inferInstance
  · intro h
    refine (NatTrans.mono_iff_mono_app F).2 fun m => ?_
    refine (NatTrans.mono_iff_mono_app (F.app m)).2 fun k => ?_
    refine (NatTrans.mono_iff_mono_app ((F.app m).app k)).2 fun l => ?_
    exact (mono_iff_injective _).2 (h m k l)

/-- An epimorphism of functors from Segal's category to n-uple simplicial spaces is surjective
on the simplices of every level. -/
theorem surjective_app_of_epi {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : A ⟶ B)
    [Epi F] (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ) (l : SimplexCategoryᵒᵖ) :
    Function.Surjective (((F.app m).app k).app l) := by
  have : Epi (F.app m) := (NatTrans.epi_iff_epi_app F).1 inferInstance m
  have : Epi ((F.app m).app k) := (NatTrans.epi_iff_epi_app (F.app m)).1 inferInstance k
  have : Epi (((F.app m).app k).app l) :=
    (NatTrans.epi_iff_epi_app ((F.app m).app k)).1 inferInstance l
  exact (epi_iff_surjective _).1 inferInstance

section Ordered

variable {M N : Type u} [CommMonoid M] [CommMonoid N] [Preorder M] [Preorder N]

/-- An injective monotone homomorphism of monoids is injective on chains. -/
theorem MonoidChain.mapHom_injective (f : N →* M) (hf : Monotone f)
    (hinj : Function.Injective f) (m : ℕ) :
    Function.Injective (MonoidChain.mapHom f hf m) := fun _ _ h =>
  Subtype.ext (funext fun i => funext fun j =>
    hinj (congrFun (congrFun (congrArg Subtype.val h) i) j))

variable [MulLeftMono M] [MulLeftMono N]

/-- An injective monotone homomorphism of preordered commutative monoids induces a
monomorphism of their functors from Segal's category: the source is a symmetric monoidal
subcategory of the target. -/
theorem mono_orderedGamma_map (f : N →* M) (hf : Monotone f) (hinj : Function.Injective f) :
    Mono (orderedGamma.map f hf) := by
  rw [mono_iff_injective_app]
  intro m k l c c' h
  exact OrderHom.ext _ _ (funext fun i => MonoidChain.mapHom_injective f hf hinj m
    (congrArg (fun t : Fin ((k.unop 0).len + 1) →o MonoidChain M m => t i) h))

end Ordered

/-- A natural transformation out of a functor from Segal's category all of whose levels have
at most one simplex in each degree is a monomorphism: every natural transformation out of the
trivial symmetric monoidal category, the constant functor on a point, is one. -/
theorem mono_of_subsingleton {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : A ⟶ B)
    (h : ∀ (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ) (l : SimplexCategoryᵒᵖ),
      Subsingleton (((A.obj m).obj k).obj l)) : Mono F :=
  (mono_iff_injective_app F).2 fun m k l _ _ _ => (h m k l).elim _ _

section Post

universe v₁ u₁ v₂ u₂ v₃ u₃

variable {J : Type u₁} [Category.{v₁} J] {C : Type u₂} [Category.{v₂} C] {D : Type u₃}
  [Category.{v₃} D]

/-- Composition with a faithful functor that is injective on objects is injective on
functors. -/
theorem comp_right_injective_of_injective_obj (F : C ⥤ D) (hobj : Function.Injective F.obj)
    [F.Faithful] : Function.Injective fun G : J ⥤ C => G ⋙ F := by
  intro G G' h
  have hobj' : ∀ j, G.obj j = G'.obj j := fun j => hobj (Functor.congr_obj h j)
  refine CategoryTheory.Functor.ext hobj' fun j j' f => ?_
  apply F.map_injective
  have h1 := Functor.congr_hom h f
  simp only [Functor.comp_map] at h1
  rw [h1, F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]

/-- The functor induced on the groupoids of isomorphisms by a functor that is injective on
objects is injective on objects. -/
theorem core_obj_injective (F : C ⥤ D) (hobj : Function.Injective F.obj) :
    Function.Injective F.core.obj := by
  intro x y h
  have h1 : F.obj x.of = F.obj y.of := congrArg Core.of h
  cases x
  cases y
  exact congrArg Core.mk (hobj h1)

/-- The functor induced on the groupoids of isomorphisms by a faithful functor is faithful. -/
theorem faithful_core (F : C ⥤ D) [F.Faithful] : F.core.Faithful where
  map_injective {x y} f g h := by
    have h1 : F.map f.iso.hom = F.map g.iso.hom := congrArg (fun t => t.iso.hom) h
    cases f
    cases g
    exact congrArg _ (Iso.ext (F.map_injective h1))

end Post

/-- The map of classification diagrams induced by a faithful functor that is injective on
objects is injective on the simplices of every level. -/
theorem isoNerveMap_app_app_injective {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) (hobj : Function.Injective F.obj) [F.Faithful] (a l : SimplexCategoryᵒᵖ) :
    Function.Injective (((isoNerveMap F).app a).app l) := by
  have h1 : Function.Injective
      ((Functor.whiskeringRight (Fin (a.unop.len + 1)) C D).obj F).obj :=
    comp_right_injective_of_injective_obj F hobj
  have := faithful_core ((Functor.whiskeringRight (Fin (a.unop.len + 1)) C D).obj F)
  exact comp_right_injective_of_injective_obj
    ((Functor.whiskeringRight (Fin (a.unop.len + 1)) C D).obj F).core (core_obj_injective _ h1)

end HigherCat
