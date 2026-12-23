import Canon.Lemmas.InfinityCat.MonoidNerveEdges
import Canon.Lemmas.InfinityCat.OrderedElementsLift
import Canon.Lemmas.InfinityCat.OrderedMonoidModule
import Canon.Lemmas.InfinityCat.TensorPairingExistence.ModuleArrows

/-!
# The coCartesian edges of an ordered commutative monoid as a module over itself

In an ordered commutative monoid as a module over itself the coCartesian edges over a map of marked
sets go from a family to its image under the map.

## Main results

* `InfinityCat.OrderedMonoidModule.exists_pushed`: the ends of a natural coCartesian edge.
* `InfinityCat.OrderedMonoidModule.map_last`: a map that sends no point to the marked one keeps the
  marked element.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.OrderedMonoidModule

variable {G : Type u} [CommMonoid G] [PartialOrder G] [MulLeftMono G]

/-- A natural family of edges that is coCartesian over the map `f` of marked sets at `y` goes there
from a family of elements to its image. -/
theorem exists_pushed {K : SSet.{u}}
    {ε : K ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve (OrderedElements (actionFunctor G)))} {y : K _⦋0⦌}
    (hε : IsCoCartesianEdge (toBase G) (ihomEdge (ε.app _ y)))
    {b c : MarkedFin.{u} Unit} {f : b ⟶ c}
    (hf : ihomEdge ((ε ≫ (ihom (Δ[1] : SSet.{u})).map (toBase G)).app _ y) =
      ComposableArrows.mk₁ f) :
    ∃ v : (actionFunctor G).obj b,
      (ε ≫ arrowEnd _ 0).app _ y = nerveEquiv.symm ⟨b, v⟩ ∧
        (ε ≫ arrowEnd _ 1).app _ y = nerveEquiv.symm ⟨c, (actionFunctor G).map f v⟩ := by
  have hE := (ihomEdge_map_app (toBase G) (ε.app _ y)).symm.trans hf
  obtain ⟨⟨b', v⟩, ⟨c', v'⟩, g, hg⟩ := ComposableArrows.mk₁_surjective (ihomEdge (ε.app _ y))
  rw [hg] at hE hε
  replace hE := (nerveMap_app_mk₁ (OrderedElements.π (actionFunctor G)) g).symm.trans hE
  obtain rfl : b' = b := congrArg (fun s : ComposableArrows (MarkedFin Unit) 1 => s.obj 0) hE
  obtain rfl : c' = c := congrArg (fun s : ComposableArrows (MarkedFin Unit) 1 => s.obj 1) hE
  obtain rfl : g.1 = f :=
    eq_of_heq (congr_arg_heq (fun s : ComposableArrows (MarkedFin Unit) 1 => s.hom) hE)
  refine ⟨v, ((ihomEdge_δ ε y).1.symm.trans (congrArg _ hg)).trans (ComposableArrows.ext₀ rfl),
    ((ihomEdge_δ ε y).2.symm.trans (congrArg _ hg)).trans ?_⟩
  rw [(OrderedElements.isCoCartesianEdge_iff _ g).1 hε]
  exact ComposableArrows.ext₀ rfl

/-- A map that sends no point to the marked one keeps the marked element. -/
theorem map_last {m k : MarkedFin.{u} Unit} (f : m ⟶ k) (hf : ∀ i, f i ≠ MarkedPos.marked ())
    (w : (actionFunctor G).obj m) :
    (actionFunctor G).map f w (Fin.last k.card) = w (Fin.last m.card) := by
  change ∏ i with MarkedPos.keepMap f i = some (Fin.last k.card), w i = w (Fin.last m.card)
  refine Finset.prod_eq_single_of_mem (Fin.last m.card)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.lastCases_last⟩) fun i hi hne => ?_
  induction i using Fin.lastCases with
  | last => exact absurd rfl hne
  | cast i =>
    have hi' := (Finset.mem_filter.1 hi).2
    rw [MarkedPos.keepMap, Fin.lastCases_castSucc] at hi'
    rcases h : f i with _ | b | l
    · simp [h, MarkedPos.keep] at hi'
    · exact absurd h (hf i)
    · simp [h, MarkedPos.keep, Fin.ext_iff] at hi'
      omega

end InfinityCat.OrderedMonoidModule
