import Canon.Lemmas.InfinityCat.CoherentFullReplacement
import Canon.Lemmas.InfinityCat.FullyFaithfulOntoFull
import Canon.Lemmas.InfinityCat.PrLDuality.NerveTrivialFibration

/-!
# Simplicial functors that are isomorphisms on mapping objects

Let a simplicial functor be an isomorphism on mapping objects.  On coherent nerves it is a trivial
fibration onto the full part on its values, so it is fully faithful.  No fibrancy is needed.

## Main result

* `CoherentNerve.isFullyFaithful_mapOfEnriched_of_isIso`
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory Opposite SSet

namespace CoherentNerve

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D]

theorem toFullPart_ofFullPart (P : ObjectProperty D) : toFullPart P ≫ ofFullPart P = 𝟙 _ := by
  ext d S
  exact EnrichedFunctor.ext _ (fun _ => rfl) fun i j =>
    (Category.comp_id _).trans (Category.comp_id _)

/-- A simplicial functor whose values have a property, as a functor to the full part. -/
def liftFull {P : ObjectProperty D} (G : EnrichedFunctor SSet.{v} C D) (hP : ∀ X, P (G.obj X)) :
    EnrichedFunctor SSet.{v} C P.FullSubcategory where
  obj X := ⟨G.obj X, hP X⟩
  map X Y := G.map X Y
  map_id X := G.map_id X
  map_comp X Y Z := G.map_comp X Y Z

/-- A simplicial functor that is an isomorphism on mapping objects is fully faithful on coherent
nerves. -/
theorem isFullyFaithful_mapOfEnriched_of_isIso [Quasicategory (SimplicialNerve D)]
    (G : EnrichedFunctor SSet.{v} C D) (hG : ∀ X Y, IsIso (G.map X Y)) :
    InfinityCat.IsFullyFaithful (mapOfEnriched G) := by
  let P : ObjectProperty D := fun d => ∃ X, G.obj X = d
  let G' : EnrichedFunctor SSet.{v} C P.FullSubcategory := liftFull G fun X => ⟨X, rfl⟩
  have : IsIso (toFullPart P) := ⟨ofFullPart P, toFullPart_ofFullPart P, ofFullPart_toFullPart P⟩
  have hG' : (MorphismProperty.monomorphisms SSet.{max u v}).rlp (mapOfEnriched G') :=
    rlp_monomorphisms_mapOfEnriched G' (fun ⟨_, X, h⟩ => ⟨X, by subst h; rfl⟩)
      fun X Y => have : IsIso (G'.map X Y) := hG X Y; MorphismProperty.rlp_of_isIso _ _
  refine InfinityCat.isFullyFaithful_of_lifting (mapOfEnriched G' ≫ toFullPart P) ?_
    fun i _ =>
      have := hG' i (MorphismProperty.monomorphisms.infer_property i)
      HasLiftingProperty.of_comp_right (toFullPart P) (mapOfEnriched G') i
  ext d S
  exact enrichedFunctor_ext_of_sigma fun _ _ _ _ => rfl

end CoherentNerve
