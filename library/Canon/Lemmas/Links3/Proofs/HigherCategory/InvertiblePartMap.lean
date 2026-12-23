import Canon.Lemmas.Links3.Proofs.HigherCategory.InvertiblePart
import Canon.Published3.SegalSpace.Core

/-!
# Maps of invertible parts

A map of simplicial spaces induces a map of their invertible parts.  For simplicial spaces whose
levels are Kan complexes, as those of Segal spaces are, this is the official map of the groupoids
above the objects.

## Main results

* `Published3.Links.InvertiblePartMap.groupoidMap_eq`: the two maps agree under all isomorphisms
  over the simplicial spaces.
* `Published3.Links.InvertiblePartMap.exists_iso_groupoidMap`: there are such isomorphisms.
-/

open CategoryTheory Simplicial Opposite
open HigherCat NUpleSimplicialSpace

universe u

namespace Published3.Links.InvertiblePartMap

variable {Z W : Canon.SimplicialSpace.{u}}

/-- The groupoid above the `k`-morphisms is a part of the n-uple simplicial space. -/
theorem mono_inclusion {n : ℕ} (k : ℕ) (X : NUpleSimplicialSpace.{u} n) :
    Mono (groupoidAbove.inclusion k X) :=
  have : ∀ m, Mono ((groupoidAbove.inclusion k X).app m) := fun m =>
    inferInstanceAs (Mono (groupoidAbove.level k X m).ι)
  NatTrans.mono_of_mono_app _

/-- **Maps of invertible parts** are the official maps of groupoids, for any isomorphisms of the two
versions over the simplicial spaces. -/
theorem groupoidMap_eq (F : Z ⟶ W)
    {e : ofSimplicial.obj Z.invertiblePart ≅ groupoidAbove 0 (ofSimplicial.obj Z)}
    (he : e.hom ≫ groupoidAbove.inclusion 0 (ofSimplicial.obj Z) =
      ofSimplicial.map Z.invertiblePartι)
    {e' : ofSimplicial.obj W.invertiblePart ≅ groupoidAbove 0 (ofSimplicial.obj W)}
    (he' : e'.hom ≫ groupoidAbove.inclusion 0 (ofSimplicial.obj W) =
      ofSimplicial.map W.invertiblePartι) :
    e.hom ≫ SegalSpace.groupoidMap 0 (ofSimplicial.map F) =
      ofSimplicial.map (Canon.SimplicialSpace.invertiblePartMap F) ≫ e'.hom := by
  have h : SegalSpace.groupoidMap 0 (ofSimplicial.map F) ≫ groupoidAbove.inclusion 0 _ =
      groupoidAbove.inclusion 0 _ ≫ ofSimplicial.map F :=
    rfl
  have := mono_inclusion 0 (ofSimplicial.obj W)
  rw [← cancel_mono (groupoidAbove.inclusion 0 (ofSimplicial.obj W)), Category.assoc, h,
    Category.assoc, he', ← Functor.map_comp, Canon.SimplicialSpace.invertiblePartMap_ι,
    reassoc_of% he, ← Functor.map_comp]

/-- If the levels are Kan complexes, there are isomorphisms under which the two maps agree. -/
theorem exists_iso_groupoidMap (hZ : ∀ m : ℕ, SSet.KanComplex (Z _⦋m⦌))
    (hW : ∀ m : ℕ, SSet.KanComplex (W _⦋m⦌)) (F : Z ⟶ W) :
    ∃ (e : ofSimplicial.obj Z.invertiblePart ≅ groupoidAbove 0 (ofSimplicial.obj Z))
      (e' : ofSimplicial.obj W.invertiblePart ≅ groupoidAbove 0 (ofSimplicial.obj W)),
      e.hom ≫ SegalSpace.groupoidMap 0 (ofSimplicial.map F) =
        ofSimplicial.map (Canon.SimplicialSpace.invertiblePartMap F) ≫ e'.hom :=
  let ⟨e, he⟩ := InvertiblePart.exists_iso hZ
  let ⟨e', he'⟩ := InvertiblePart.exists_iso hW
  ⟨e, e', groupoidMap_eq F he he'⟩

end Published3.Links.InvertiblePartMap
