import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# CoCartesian edges for a composite

An edge that is coCartesian for a map and has a coCartesian image is coCartesian for the
composite (Lurie, *Higher topos theory*, Proposition 2.4.1.3 (3)).

## Main results

* `InfinityCat.IsCoCartesianEdge.comp_of_app`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {X Y Z : SSet.{u}} {p : X ⟶ Y} {q : Y ⟶ Z}

/-- An edge that is `p`-coCartesian with `q`-coCartesian image is `(p ≫ q)`-coCartesian. -/
theorem IsCoCartesianEdge.comp_of_app {e : X _⦋1⦌} (he : IsCoCartesianEdge p e)
    (hpe : IsCoCartesianEdge q (p.app _ e)) : IsCoCartesianEdge (p ≫ q) e := fun n σ₀ τ hσ hσe => by
  obtain ⟨τ', hτ', hτ'q⟩ := hpe n (σ₀ ≫ p) τ ((Category.assoc _ _ _).trans hσ)
    (congrArg (p.app _) hσe)
  obtain ⟨σ, hσ', hσp⟩ := he n σ₀ τ' hτ'.symm hσe
  exact ⟨σ, hσ', by rw [reassoc_of% hσp, hτ'q]⟩

end InfinityCat
