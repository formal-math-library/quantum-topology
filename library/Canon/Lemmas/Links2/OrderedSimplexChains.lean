/-
The boundary of a simplex of an ordered simplicial complex.
-/
import Canon.AlgebraicTopology.SimplicialComplex.ChainComplex
import Canon.Lemmas.Links2.OrderedComplex
import Canon.Published2.OrderedSimplex.Chains

/-!
# The boundary of a simplex of an ordered simplicial complex

## Main results

* `Published2.OrderedSimplex.chainComplex_d_single`: the boundary of a simplex is the alternating
  sum of its faces.
* `Published2.OrderedSimplex.simplexEquiv`: the simplices of a complex with totally ordered
  vertices.
-/

universe u v

namespace Published2.OrderedSimplex

section General

variable {V : Type u} (K : OrderedSimplicialComplex V) (R : Type v) [Ring R]

/-- The boundary of a simplex is the alternating sum of its faces. -/
theorem chainComplex_d_single {n : ℕ} (σ : K.OrderedSimplex (n + 1)) :
    ((chainComplex K R).d (n + 1) n).hom (Finsupp.single σ (1 : R)) =
      ∑ i : Fin (n + 2), ((-1) ^ (i : ℕ) : ℤ) • Finsupp.single (face σ i) (1 : R) :=
  (congrArg (fun f => f.hom (Finsupp.single σ (1 : R))) (ChainComplex.of_d
    (fun n => ModuleCat.of R (K.OrderedSimplex n →₀ R)) _ n)).trans
      ((Finsupp.linearCombination_single R 1 σ).trans (one_smul R _))

end General

section LinearOrder

variable {V : Type u} [LinearOrder V] (K : AbstractSimplicialComplex V)

/-- The ordered simplices of a complex with totally ordered vertices are its simplices. -/
noncomputable def simplexEquiv (n : ℕ) :
    (OrderedComplex.ofLinearOrder K.toPreAbstractSimplicialComplex).OrderedSimplex n ≃
      K.Simplex n where
  toFun σ :=
    { vertices := vertices σ
      mem := by
        obtain ⟨s, hs, hσ⟩ := σ.2.2
        refine (K.isRelLowerSet_faces hs).2 (fun v hv => ?_) ⟨σ.1 0, ?_⟩
        · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hv
          exact hσ i
        · exact Finset.mem_map.2 ⟨0, Finset.mem_univ _, rfl⟩
      card_eq := (Finset.card_map _).trans (Finset.card_fin _) }
  invFun s := ⟨s.vertex, fun i j hij => ⟨s.vertex.strictMono hij, s.vertices, s.mem,
    s.vertex_mem i, s.vertex_mem j⟩, s.vertices, s.mem, s.vertex_mem⟩
  left_inv σ := Subtype.ext (Eq.symm (by
    refine Finset.orderEmbOfFin_unique _ (fun i => Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩) ?_
    exact fun i j hij => (σ.2.1 i j hij).1))
  right_inv s := AbstractSimplicialComplex.Simplex.ext (by
    refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hv
      exact s.vertex_mem i
    · exact (s.card_eq.trans ((Finset.card_map _).trans (Finset.card_fin _)).symm).le)

/-- The vertices of an ordered simplex are those of its set of vertices in increasing order. -/
theorem simplexEquiv_vertex {n : ℕ}
    (σ : (OrderedComplex.ofLinearOrder K.toPreAbstractSimplicialComplex).OrderedSimplex n)
    (i : Fin (n + 1)) : (simplexEquiv K n σ).vertex i = σ.1 i :=
  congrFun (congrArg Subtype.val ((simplexEquiv K n).symm_apply_apply σ)) i

/-- The faces of an ordered simplex are obtained by deleting a vertex. -/
theorem simplexEquiv_face {n : ℕ}
    (σ : (OrderedComplex.ofLinearOrder K.toPreAbstractSimplicialComplex).OrderedSimplex (n + 1))
    (i : Fin (n + 2)) :
    simplexEquiv K n (face σ i) = (simplexEquiv K (n + 1) σ).deleteVertex i := by
  refine AbstractSimplicialComplex.Simplex.ext (Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_)
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hv
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_map.2 ⟨i.succAbove j, Finset.mem_univ _, rfl⟩⟩
    rw [simplexEquiv_vertex]
    exact fun h => Fin.succAbove_ne i j (injective σ h)
  · rw [(simplexEquiv K n (face σ i)).card_eq, ((simplexEquiv K (n + 1) σ).deleteVertex i).card_eq]

end LinearOrder

end Published2.OrderedSimplex
