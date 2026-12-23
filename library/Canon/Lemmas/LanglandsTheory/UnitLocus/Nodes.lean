import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint.Gerbe

/-!
# The nodes of a point of the Beilinson–Drinfeld Grassmannian

Over an identity of operations there is one modification, so every node is a restriction of the
start or of the end, and one of both is punctured wherever it looks.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main results

* `LanglandsTheory.UnitLocus.startNode_or_endNode_le`: every node restricts from the start or end.
* `LanglandsTheory.UnitLocus.offPoints_le_of_le`: a node of both restricts from that off the points.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  FactorisationOperation

namespace LanglandsTheory.UnitLocus

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {m : ℕ}

/-- The start restricts to every node without modifications, the end to every one with all. -/
theorem startNode_or_endNode_le (A : RootedGrassmannianPoint k H X m)
    (n : ChainNode A.point.chain.operation) :
    (ChainPoint.startNode A.isHecke).around Set.univ ≤ n ∨
      (ChainPoint.endNode A.isHecke).around Set.univ ≤ n := by
  have : Subsingleton (Fin A.point.chain.operation.src.index.card) := by
    rw [A.operation_eq]
    exact inferInstanceAs (Subsingleton (Fin 1))
  rcases n.inputs.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · exact Or.inl ⟨Set.subset_univ _, fun _ hj => hj.elim,
      fun b hb => absurd (iff_of_false (fun h' => h'.elim) (h ▸ fun h' => h'.elim)) hb⟩
  · exact Or.inr ⟨Set.subset_univ _, fun _ hj => hj.elim, fun b hb => absurd
      (iff_of_true (n.inputs_subset (Subsingleton.elim a b ▸ ha)) (Subsingleton.elim a b ▸ ha)) hb⟩

/-- A node to which the start and the end restrict is punctured wherever it looks. -/
theorem offPoints_le_of_le (A : RootedGrassmannianPoint k H X m)
    (n : ChainNode A.point.chain.operation)
    (h₀ : (ChainPoint.startNode A.isHecke).around Set.univ ≤ n)
    (h₁ : (ChainPoint.endNode A.isHecke).around Set.univ ≤ n) :
    (ChainPoint.endNode A.isHecke).offPoints Set.univ ≤ n := by
  refine ⟨Set.subset_univ _, fun j _ hj => ?_, h₁.2.2⟩
  obtain ⟨a, ha, l, hk, hl⟩ := A.point.chain.operation.hom.exists_eq_label _ A.isHecke j
  have hr : Reaches A.point.chain.operation a j := ⟨ha, l, hl⟩
  by_cases hn : a ∈ n.inputs
  · exact h₀.2.2 a (fun h => (h.2 hn).elim) j hr hj
  · exact h₁.2.2 a (fun h => hn (h.1 ⟨hk, ha⟩)) j hr hj

end LanglandsTheory.UnitLocus

end
