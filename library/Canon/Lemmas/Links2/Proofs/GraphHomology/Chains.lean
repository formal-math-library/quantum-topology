import Canon.Lemmas.Links2.GraphHomology.Map
import Canon.Lemmas.Links2.Proofs.GraphMap.FatGraph
import Canon.Lemmas.Surface.FatGraph.ChainCount

/-!
# Chains and cycles of fat graphs

The proofs on mapping classes compute with the rational chains of a fat graph.  These are the
official chains of its graph, with the same boundary, cycles and induced maps.

## Main results

* `Published2.Links.GraphHomology.chains_eq`, `Published2.Links.GraphHomology.cycles_eq`: the chains
  and the cycles.
* `Published2.Links.GraphHomology.coe_pathChain`: the chain of an edge path.
* `Published2.Links.GraphHomology.boundary_eq`: the boundary of a chain.
* `Published2.Links.GraphHomology.coe_chainMap`, `Published2.Links.GraphHomology.coe_cycleMap`: the
  induced maps.
* `Published2.Links.GraphHomology.lefschetzNumber_eq`: the Lefschetz number.
-/

open Finset Surface.FatGraph

namespace Published2.Links.GraphHomology

open FatGraphMap (graph graphMap)

variable {G H : Surface.FatGraph}

/-- **The chains agree.** -/
theorem chains_eq (G : Surface.FatGraph) : GraphHomology.chains ℚ (graph G) = G.chains :=
  Submodule.ext fun _ => ⟨fun h => h.2, fun h => ⟨Set.toFinite _, h⟩⟩

/-- **The chain of an edge path** counts how often the path runs along each dart. -/
theorem coe_pathChain (l : List G.Dart) :
    (GraphHomology.pathChain ℚ (graph G) l : G.Dart → ℚ) = flow l :=
  rfl

/-- **The boundaries agree**, for every chain. -/
theorem boundary_eq (c : GraphHomology.chains ℚ (graph G)) :
    GraphHomology.boundary ℚ (graph G) c = G.boundary c := by
  classical
  funext v
  have h : ∑ᶠ (e) (_ : (graph G).target e = v), c.1 e = ∑ e with G.tail (G.τ e) = v, c.1 e :=
    finsum_cond_eq_sum_of_cond_iff _ fun _ => by
      rw [mem_filter_univ]
      rfl
  refine h.trans (Eq.trans ?_ (sum_neg_distrib _))
  refine sum_equiv (Function.Involutive.toPerm G.τ G.τ_τ) (fun e => ?_) fun e _ => ?_
  · rw [mem_filter_univ, mem_filter_univ]
    rfl
  · exact (neg_eq_iff_eq_neg.2 (c.2.2 e)).symm

/-- **The cycles agree.** -/
theorem cycles_eq (G : Surface.FatGraph) : GraphHomology.cycles ℚ (graph G) = G.cycles := by
  ext c
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c.2.2, (boundary_eq c).symm.trans hc⟩
  · intro h
    have h' : c ∈ GraphHomology.chains ℚ (graph G) := chains_eq G ▸ h.1
    exact ⟨⟨c, h'⟩, (boundary_eq ⟨c, h'⟩).trans h.2, rfl⟩

/-- A chain is the sum of its edges. -/
theorem eq_sum_pathChain (c : GraphHomology.chains ℚ (graph G)) :
    c = ∑ d, ((1 / 2 : ℚ) * c.1 d) • GraphHomology.pathChain ℚ (graph G) [d] := by
  refine Subtype.ext ((eq_sum_flow c.2.2).trans ?_)
  rw [Submodule.coe_sum]
  rfl

/-- **The induced maps agree**, on every chain. -/
theorem coe_chainMap (g : WalkMap G H) (c : GraphHomology.chains ℚ (graph G)) :
    (GraphHomology.chainMap ℚ (graphMap g) c : H.Dart → ℚ) = g.chainMap c := by
  rw [eq_sum_pathChain c]
  simp only [map_sum, map_smul, GraphHomology.chainMap_pathChain, Submodule.coe_sum,
    Submodule.coe_smul, coe_pathChain, WalkMap.chainMap_flow, FatGraphMap.mapPath_graphMap]

/-- **The induced maps agree**, on every cycle. -/
theorem coe_cycleMap (g : WalkMap G G) (c : GraphHomology.cycles ℚ (graph G)) :
    (GraphHomology.cycleMap ℚ (graphMap g) c : G.Dart → ℚ) =
      g.cycleMap ⟨c, cycles_eq G ▸ c.2⟩ :=
  coe_chainMap g ⟨c, _⟩

/-- The images of the vertices agree. -/
theorem onVertex_graphMap (g : WalkMap G H) (v : G.Vertex) :
    (graphMap g).onVertex v = g.vertexImage v := by
  obtain ⟨d, rfl⟩ := Quotient.mk_surjective v
  exact (g.vertexImage_tail d).symm

/-- **The Lefschetz numbers agree.** -/
theorem lefschetzNumber_eq (g : WalkMap G G) :
    GraphHomology.lefschetzNumber ℚ (graphMap g) = g.hopfCount := by
  classical
  have h : LinearMap.trace ℚ _ (GraphHomology.chainMap ℚ (graphMap g)) =
      ∑ d, (1 / 2 : ℚ) * flow (g.word d) d := by
    rw [← g.trace_chainMap,
      ← LinearMap.trace_restrict_eq_of_forall_mem G.chains g.chainMap g.chainMap_mem,
      ← LinearMap.trace_conj' _ (LinearEquiv.ofEq _ _ (chains_eq G))]
    refine congrArg _ (LinearMap.ext fun c => Subtype.ext ?_)
    exact coe_chainMap g ⟨c, _⟩
  rw [GraphHomology.lefschetzNumber, WalkMap.hopfCount, h]
  congr 2
  exact Nat.subtype_card _ fun v => by rw [mem_filter_univ, onVertex_graphMap]

end Published2.Links.GraphHomology
