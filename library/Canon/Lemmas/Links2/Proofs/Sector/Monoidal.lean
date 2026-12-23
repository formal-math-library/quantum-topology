import Canon.Lemmas.Links2.Proofs.Sector.AmplifiedEnd
import Canon.Lemmas.Sector.Monoidal
import Canon.Published2.Sector.Monoidal

/-!
# The monoidal categories of sectors and of amplified endomorphisms

The sectors of an algebra, `Subfactor.Sect`, are its amplified endomorphisms, and their morphisms
are the intertwiners. This gives an equivalence of categories, which carries the products of
morphisms and the associativity and unit isomorphisms of sectors to those of amplified
endomorphisms.

## Main definition

* `Published2.Links.Sector.functor`: the equivalence of the two monoidal categories.
-/

open CategoryTheory MonoidalCategory Subfactor

namespace Published2.Links.Sector

universe w u

variable {k : Type w} [CommRing k] {N : Type u} [Ring N] [Algebra k N]

variable (k N) in
/-- The functor from the sectors of an algebra to its amplified endomorphisms. -/
noncomputable def functor : Sect k N ⥤ AmplifiedEnd k N where
  obj := equiv k N
  map {X Y} f := homEquiv X Y f

instance : (functor k N).Faithful where
  map_injective {X Y} _ _ h := (homEquiv X Y).injective h

instance : (functor k N).Full where
  map_surjective {X Y} t := (homEquiv X Y).surjective t

instance : (functor k N).EssSurj where
  mem_essImage ρ := ⟨(equiv k N).symm ρ, ⟨Iso.refl ρ⟩⟩

/-- The category of sectors is equivalent to that of amplified endomorphisms. -/
instance : (functor k N).IsEquivalence where

/-- The product of two morphisms of sectors is their product as intertwiners. -/
theorem functor_map_tensorHom {X X' Y Y' : Sect k N} (f : X ⟶ X') (g : Y ⟶ Y') :
    (functor k N).map (Sect.tensorHom f g) = (functor k N).map f ⊗ₘ (functor k N).map g :=
  rfl

/-- The associativity isomorphism of sectors is that of amplified endomorphisms. -/
theorem functor_map_associator (X Y Z : Sect k N) :
    (functor k N).map (Sect.associator X Y Z).hom =
      (α_ ((functor k N).obj X) ((functor k N).obj Y) ((functor k N).obj Z)).hom :=
  rfl

/-- The left unit isomorphism of sectors is that of amplified endomorphisms. -/
theorem functor_map_leftUnitor (X : Sect k N) :
    (functor k N).map (Sect.leftUnitor X).hom = (λ_ ((functor k N).obj X)).hom :=
  rfl

/-- The right unit isomorphism of sectors is that of amplified endomorphisms. -/
theorem functor_map_rightUnitor (X : Sect k N) :
    (functor k N).map (Sect.rightUnitor X).hom = (ρ_ ((functor k N).obj X)).hom :=
  rfl

end Published2.Links.Sector
