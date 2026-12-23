import Canon.Lemmas.HigherCat.AlgUpleTrivial

/-!
# Vertices of the uple space of composite algebras

A composite algebra of shape `I` is the value of a constant chain, so it gives a vertex of each
level `(I, [m])` of an uple space embedded as the uple space of composite algebras.

## Main results

* `HigherCat.exists_vertex_of_isComposite`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

namespace HigherCat

/-- A composite algebra gives a vertex in each level of its shape, the constant chain at it. -/
theorem exists_vertex_of_isComposite {n : ℕ} {C : SSet.{u}} (p : C ⟶ NDelta.{u} n)
    {Y : NUpleSimplicialSpace.{u} (n + 1)} {ι : Y ⟶ (algAmbient n).obj C}
    (h : IsAlgEmbedding p ι) (K : Fin (n + 1) → SimplexCategory)
    (M : NDelta.over.{u} ((initFunctor n).obj K) ⟶ C)
    (hM : DeltaAlg.IsComposite p ((initFunctor n).obj K) M) :
    ∃ y : (Y.obj (op K)) _⦋0⦌,
      (ι.app (op K)).app _ y = homVertexEquiv _ _ (SSet.const (homVertexEquiv _ _ M)) := by
  let m : (compositeAlg p ((initFunctor n).obj K) : SSet.{u}) _⦋0⦌ :=
    ⟨_, (homVertexEquiv_mem_compositeAlg_iff p _ M).2 hM⟩
  have hz : homVertexEquiv (stdSimplex.{u}.obj (K (Fin.last n))) _ (SSet.const m) ∈
      (core ((ihom (stdSimplex.{u}.obj (K (Fin.last n)))).obj
        (compositeAlg p ((initFunctor n).obj K) : SSet.{u}))).obj (op ⦋0⦌) :=
    vertex_mem_core _ _
  have hmem : homVertexEquiv _ _ (SSet.const (homVertexEquiv _ _ M)) ∈
      (Subcomplex.range (ι.app (op K))).obj (op ⦋0⦌) := by
    rw [(h K).2]
    exact ⟨⟨_, hz⟩, rfl⟩
  exact hmem

end HigherCat
