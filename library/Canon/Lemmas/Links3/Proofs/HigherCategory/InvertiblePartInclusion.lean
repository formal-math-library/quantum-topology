import Canon.Lemmas.Links3.Proofs.HigherCategory.InvertiblePart
import Canon.Published3.SegalSpace.Core

/-!
# The inclusion of the invertible part

The invertible part of a simplicial space `Z` whose levels are Kan complexes is the groupoid above
the objects of `Z`, as an n-uple simplicial space with one direction.  There is exactly one
isomorphism between the two that is compatible with their inclusions in `Z`.

## Main results

* `Published3.Links.InvertiblePartInclusion.existsUnique_iso`
-/

open CategoryTheory Simplicial
open HigherCat NUpleSimplicialSpace
open Published3.SegalSpace (groupoidι)

universe u

namespace Published3.Links.InvertiblePartInclusion

variable {Z : Canon.SimplicialSpace.{u}}

/-- **The inclusions agree**: one isomorphism, and no other, from the invertible part to the
groupoid above the objects takes the inclusion of the one to that of the other. -/
theorem existsUnique_iso (hZ : ∀ m : ℕ, SSet.KanComplex (Z _⦋m⦌)) :
    ∃! e : ofSimplicial.obj Z.invertiblePart ≅ groupoidAbove 0 (ofSimplicial.obj Z),
      e.hom ≫ groupoidι 0 (ofSimplicial.obj Z) = ofSimplicial.map Z.invertiblePartι := by
  obtain ⟨e, he⟩ := InvertiblePart.exists_iso hZ
  refine ⟨e, he, fun e' he' => Iso.ext ?_⟩
  have : Mono (groupoidι 0 (ofSimplicial.obj Z)) :=
    have : ∀ K, Mono ((groupoidι 0 (ofSimplicial.obj Z)).app K) := fun K =>
      inferInstanceAs (Mono (groupoidAbove.level 0 (ofSimplicial.obj Z) K).ι)
    NatTrans.mono_of_mono_app _
  exact (cancel_mono (groupoidι 0 (ofSimplicial.obj Z))).1 (he'.trans he.symm)

end Published3.Links.InvertiblePartInclusion
