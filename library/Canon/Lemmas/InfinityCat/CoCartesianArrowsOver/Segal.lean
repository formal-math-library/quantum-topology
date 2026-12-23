import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Transport
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.LanglandsTheory.Family.RestrictionPieces

/-!
# The Segal condition for families of coCartesian arrows

Let `p : X ⟶ S` be a coCartesian fibration and `g : W ⟶ S^Δ[1]` a family of arrows of the base.  If
an object over the start of an arrow is determined by its transport along the arrow and by that
along an edge out of the start, then a coCartesian arrow is determined by its end and by its
transport along the edge.

## Main results

* `InfinityCat.coCartesianArrowsOver.exists_isEquivalence_lift_finishAt`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.coCartesianArrowsOver

variable {X S W : SSet.{u}} {p : X ⟶ S} {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj S}

/-- The end of a coCartesian arrow and its transport along an edge of parameters are jointly an
equivalence as soon as the two transports of its start are. -/
theorem exists_isEquivalence_lift_finishAt [Quasicategory S] [Quasicategory W]
    (hp : IsCoCartesianFibration p) {w w' : W _⦋0⦌} (e : Edge w w')
    {G : (fibre p ((g ≫ arrowEnd S 0).app _ w) : SSet.{u}) ⟶ fibre p ((g ≫ arrowEnd S 1).app _ w)}
    {H : (fibre p ((g ≫ arrowEnd S 0).app _ w) : SSet.{u}) ⟶ fibre p ((g ≫ arrowEnd S 0).app _ w')}
    (hG : IsAssociatedFunctor p (edgeAt g w) G)
    (hH : IsAssociatedFunctor p (e.map (g ≫ arrowEnd S 0)) H) (hE : IsEquivalence (lift G H)) :
    ∃ F, IsAssociatedFunctor (proj p g) e F ∧ IsEquivalence (lift (finishAt p g w) F) := by
  have := hp.1
  have := quasicategory_fibre p ((g ≫ arrowEnd S 1).app _ w)
  have hs := fun k => isEquivalence_startFibre (f := g) hp k
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration
    (isCoCartesianFibration_proj (g := g) hp) e
  refine ⟨F, hF, (LanglandsTheory.isEquivalence_tensorHom (isEquivalence_of_isIso (𝟙 _))
    (hs w')).of_comp_right (((hs w).comp hE).of_areNaturallyEquivalent ?_)⟩
  rw [lift_map, Category.comp_id, comp_lift]
  exact (areNaturallyEquivalent_start_comp hp _ hG).prod_lift
    (areNaturallyEquivalent_comp_start hp hF hH)

end InfinityCat.coCartesianArrowsOver
