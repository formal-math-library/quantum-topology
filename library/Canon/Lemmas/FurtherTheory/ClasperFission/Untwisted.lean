/-
The fission of a graph clasper without half twists.
-/
import Canon.FiniteTypeFoundations.FiniteType.Realisation
import Canon.Lemmas.FurtherTheory.ClasperFission.InnerEdge

/-!
# Fission without half twists

If no edge of a graph clasper is half-twisted, nor is an edge of the Y-graphs into which it splits.

## Main results

* `FurtherTheory.ClasperFission.exists_untwisted`: the charts of the Y-graphs and the balls of the
  edges that are cut.
-/

open Set Clasper FiniteTypeFoundations
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.ClasperFission

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M} {n : ℕ}

/-- The charts of the Y-graphs into which a clasper without half twists splits, and the balls of the
edges that are cut. -/
theorem exists_untwisted [T2Space M] {C : GraphClasper o γ} {node : Fin n ≃ Fin C.numNodes}
    {ends : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes × Fin 3 ≃ Fin C.numEdges × Bool}
    {χ : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes → ℝ × ℂ → M}
    {S : Fin n → GraphClasper o γ} (h : IsFissionFamily C node ends (fun _ => false) χ S) :
    ∃ (ends' : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes × Fin 3 ≃
        Fin (S v).numEdges × Bool)
      (ψ : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes → ℝ × ℂ → M)
      (leafAt : ∀ v, Fin 3 → Fin (S v).numLeaves) (φ : Fin C.numEdges → Space → M),
      (∀ v, IsAtlas o γ (S v).leaf (S v).diskLeaf (S v).node (S v).edge (ends' v) (fun _ => false)
        (ψ v)) ∧
      (∀ v i u, (ends' v (.inl (leafAt v i))).1 = (ends' v (.inr (.inr (u, i)))).1) ∧
      (∀ v i l, (ends (.inr (.inr (node v, i)))).1 = (ends (.inl l)).1 →
        EqOn (ψ v (.inl (leafAt v i))) (χ (.inl l)) stdAnnulus) ∧
      {e | ∀ b, ∃ x, ends (.inr (.inr x)) = (e, b)}.PairwiseDisjoint (fun e => range (φ e)) ∧
      ∀ e, (∀ b, ∃ x, ends (.inr (.inr x)) = (e, b)) → IsLocalDiffeomorph (𝓡 3) I ∞ (φ e) ∧
        Function.Injective (φ e) ∧ (Manifold.Orientation.euclidean 3).Preserves o (φ e) ∧
        C.carrier ∩ range (φ e) = φ e '' fissionBand ∧ φ e '' fissionBand ⊆ C.edge e ∧
        ∀ v i b, ends (.inr (.inr (node v, i))) = (e, b) → (S v).leaf (leafAt v i) ⊆ range (φ e) ∧
          ∀ t : ℝ, ψ v (.inl (leafAt v i)) (0, Complex.exp (t * Complex.I)) =
              φ e (hopfCircle b 1 t) ∧
            ψ v (.inl (leafAt v i)) (0, (3 / 2 : ℝ) * Complex.exp (t * Complex.I)) =
              φ e (hopfCircle b (11 / 10) t) := by
  obtain ⟨h0, -, hY, -, ends', twist', ψ, leafAt, φ, hψ, hs, -, hl, hφ, -, hA⟩ := h
  have ht : ∀ v, twist' v = fun _ => false := fun v => by
    refine twist_eq_false (hY v) (hψ v) (hs v) fun i => ?_
    set a := ends (.inr (.inr (node v, i))) with ha
    rcases hy : ends.symm (a.1, !a.2) with l | d | y <;> rw [Equiv.symm_apply_eq] at hy
    · exact (hl v i l (congrArg Prod.fst hy :)).2
    · exact (Fin.cast h0 d).elim0
    · refine ((hA a.1 fun b => ?_).2.2.2.2.2.2.2 v i a.2 rfl).1.trans (Bool.and_false _)
      rcases Bool.eq_or_eq_not b a.2 with rfl | rfl
      exacts [⟨_, rfl⟩, ⟨y, hy.symm⟩]
  refine ⟨ends', ψ, leafAt, φ, fun v => ht v ▸ hψ v, hs, fun v i l h => (hl v i l h).1, hφ,
    fun e he => ?_⟩
  obtain ⟨h1, h2, h3, -, h4, h5, -, h6⟩ := hA e he
  exact ⟨h1, h2, h3, h4, h5, fun v i b hb => (h6 v i b hb).2⟩

end FurtherTheory.ClasperFission

end
