/-
A sutured manifold whose annuli are met has no toroidal sutures.
-/
import Canon.Lemmas.Sutured.SideSurface

/-!
# A sutured manifold whose annuli are met has no toroidal sutures
-/

open Set Function Filter Topology Real
open scoped Manifold ContDiff
open Sutured (SuturedManifold)

noncomputable section

namespace GaugeAnalysis.Closure

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {g : ℕ}

/-- If every boundary component meets an annulus there are no tori: a component through a torus
would be split by the tori and the rest of the boundary, two disjoint closed sets. -/
theorem tori_eq_empty_of_meets_annuli (hb : ∀ x ∈ (𝓡∂ 3).boundary M,
    (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty) : γ.tori = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have hxb : x ∈ (𝓡∂ 3).boundary M := γ.boundary_eq.superset (.inl (.inr hx))
  obtain ⟨w, hw, hwa⟩ := hb x hxb
  obtain ⟨v, -, hvt, (hvR | hva)⟩ := isPreconnected_closed_iff.1
    isPreconnected_connectedComponentIn γ.tori ((γ.rPlus ∪ γ.rMinus) ∪ γ.annuli) γ.isClosed_tori
    ((γ.isClosed_rPlus.union γ.isClosed_rMinus).union γ.isClosed_annuli)
    (fun v hv => by
      by_cases ht : v ∈ γ.tori
      · exact .inl ht
      · by_cases ha : v ∈ γ.annuli
        · exact .inr (.inr ha)
        · exact .inr (.inl (γ.mem_or_mem_of_mem_boundary (connectedComponentIn_subset _ _ hv) ha ht)))
    ⟨x, mem_connectedComponentIn hxb, hx⟩ ⟨w, hw, .inr hwa⟩
  · exact γ.disjoint_tori.ne_of_mem hvt hvR rfl
  · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hva
    exact (γ.disjoint_tori_collar i).ne_of_mem hvt (mem_range_self p) rfl

end GaugeAnalysis.Closure
