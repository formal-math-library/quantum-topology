/-
Vertex bases of the lattice of a changemaker.
-/
import Canon.Lemmas.Greene.VertexBasis.Basis
import Canon.Lemmas.Links3.Changemaker.ChainVectors
import Canon.Published3.Changemaker.VertexBasis

/-!
# Vertex bases of the lattice of a changemaker

The lattice of the integer vectors orthogonal to a changemaker has a basis of standard vectors.  A
chain of vectors of this lattice is a vertex basis when the standard vectors are combinations of its
members.

## Main results

* `Published3.isVertexBasis_perp_iff`
* `Published3.vertexBasisClass_eq_weightSum`
-/

namespace Published3

open Matrix

variable {n : ℕ}

/-- Vertex bases of the lattice of a changemaker, in terms of its standard vectors. -/
theorem isVertexBasis_perp_iff {σ : Fin (n + 1) → ℤ} (h : Greene.IsChangemaker σ)
    (x : List (Fin (n + 1) → ℤ)) :
    IsVertexBasis (Greene.perp σ) x ↔ Greene.IsVertexBasis σ x := by
  constructor
  · intro hx
    refine ⟨(gram_eq_linearLattice_iff x).1 hx.gram_eq, fun v hv => ?_, fun a ha => ?_,
      fun j hj => ?_⟩
    · have h1 : v ∈ Greene.perp σ := hx.span_eq ▸ Submodule.subset_span hv
      exact h1
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha
      exact hx.two_le v hv
    · rw [hx.span_eq]
      exact h.standardVector_dotProduct hj
  · intro hx
    refine ⟨le_antisymm (Submodule.span_le.2 fun v hv => hx.orth v hv) fun v hv => ?_,
      fun v hv => hx.two_le _ (List.mem_map.2 ⟨v, hv, rfl⟩),
      (gram_eq_linearLattice_iff x).2 hx.chain⟩
    have h1 : v ∈ (Submodule.span ℤ (Set.range hx.vec)).map (Greene.perp σ).subtype :=
      ⟨⟨v, hv⟩, (hx.span_vec h).symm ▸ Submodule.mem_top, rfl⟩
    rw [Submodule.map_span] at h1
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact List.getElem_mem _

/-- The number of a vertex basis as a weighted sum of numerators. -/
theorem vertexBasisClass_eq_weightSum (x : List (Fin (n + 1) → ℤ)) :
    vertexBasisClass x = Greene.weightSum [] (Greene.decoration x) := by
  have hd : (Greene.decoration x).length = x.length := by simp [Greene.decoration]
  have key (i : ℕ) (hi : i < (Greene.decoration x).length) :
      (Greene.decoration x)[i].2 = x[i] 0 := by
    simp only [Greene.decoration, List.getElem_map]
    rw [Greene.dotProduct_unit _ (Nat.zero_le n)]
    rfl
  rw [Greene.weightSum_eq_sum, vertexBasisClass, ← Equiv.sum_comp (finCongr hd)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [continuant, chainPair_eq, Greene.map_fst_decoration, List.nil_append]
  exact congrArg _ (key i i.2).symm

end Published3
