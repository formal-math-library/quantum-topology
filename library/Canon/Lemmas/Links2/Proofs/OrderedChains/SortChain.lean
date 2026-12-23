import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Tuples
import Canon.Published2.OrderedChains

/-!
# Sorted tuples and oriented simplices

The proof of invariance of the one-loop torsion sends a list of vertices to the increasing list,
with the sign of the permutation that sorts it, or to zero if a vertex is repeated. This is the
official map from the ordered to the simplicial chains of a simplicial complex, if a simplex is
written as the increasing list of its vertices.

## Main results

* `Published2.Links.OrderedChains.sortChain_single_vertex`: the value on one list.
* `Published2.Links.OrderedChains.sortChain_mapDomain_vertex`: the value on every chain.
-/

open Published2.OrderedChains SpineCalculus.Tuples

namespace Published2.Links.OrderedChains

universe u

variable {V : Type u} [LinearOrder V] {K : AbstractSimplicialComplex V} {q : ℕ}

/-- The sorted list of the proofs is the official oriented simplex of the list, for every list of
vertices of a simplex of any complex. -/
theorem sortChain_single_vertex (s : OrderedSimplex K q) :
    sortChain (q + 1) (Finsupp.single s.vertex 1) =
      Finsupp.mapDomain (fun t : K.Simplex q => ⇑t.vertex) (orientedSimplex ℤ s) := by
  classical
  by_cases h : Function.Injective s.vertex
  · let t : K.Simplex q :=
      ⟨Finset.univ.image s.vertex, s.mem, by
        rw [Finset.card_image_of_injective _ h, Finset.card_fin]⟩
    have ht : s.vertex ∘ Tuple.sort s.vertex = t.vertex := funext fun i =>
      (Finset.orderEmbOfFin_eq_of_strictMono t.card_eq
        (fun x => Finset.mem_image_of_mem s.vertex (Finset.mem_univ _))
        ((Tuple.monotone_sort s.vertex).strictMono_of_injective
          (h.comp (Tuple.sort s.vertex).injective)) i).symm
    rw [sortChain_single h (Tuple.monotone_sort _), orientedSimplex, dif_pos h,
      Finsupp.mapDomain_smul, Finsupp.mapDomain_single, ht]
  · rw [sortChain_single_of_not_injective h, orientedSimplex, dif_neg h, Finsupp.mapDomain_zero]

/-- **The sorting map of the proofs** is the official chain map from the ordered chains of a
simplicial complex to its simplicial chains with integral coefficients, for every complex and every
chain. -/
theorem sortChain_mapDomain_vertex (c : OrderedSimplex K q →₀ ℤ) :
    sortChain (q + 1) (Finsupp.mapDomain OrderedSimplex.vertex c) =
      Finsupp.mapDomain (fun t : K.Simplex q => ⇑t.vertex)
        (((toSimplicialChains K ℤ).f q).hom c) := by
  suffices h : sortChain (q + 1) ∘ₗ Finsupp.lmapDomain ℤ ℤ OrderedSimplex.vertex =
      Finsupp.lmapDomain ℤ ℤ (fun t : K.Simplex q => ⇑t.vertex) ∘ₗ
        Finsupp.linearCombination ℤ (orientedSimplex ℤ) from LinearMap.congr_fun h c
  refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
  simpa using sortChain_single_vertex s

end Published2.Links.OrderedChains
