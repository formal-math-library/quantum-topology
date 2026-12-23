import Canon.Lemmas.Links2.Proofs.Clasper.StandardYGraph
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.YGraphClasper

/-!
# Y-graphs given by embeddings of a handlebody

The proofs give a Y-graph by an embedding of the standard handlebody of genus three, which carries
the standard clasper with one node and three leaves to a graph clasper,
`Canon.IsYGraph.toGraphClasper`.  This clasper gives an official Y-graph inside the embedded
handlebody, with the same framed link.

## Main results

* `Published2.Links.Clasper.region_toGraphClasper_subset`: the clasper lies in the handlebody.
* `Published2.Links.Clasper.exists_isYGraph_toGraphClasper`: it gives an official Y-graph.
-/

open Set Canon.ClasperModels
open scoped Manifold ContDiff

namespace Published2.Links.Clasper

open _root_.Clasper

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The clasper of a Y-graph lies in the embedded handlebody. -/
theorem region_toGraphClasper_subset {o : Canon.ManifoldOrientation (𝓡 3) M}
    {f : EuclideanSpace ℝ (Fin 3) → M} (h : Canon.IsYGraph o f) :
    h.toGraphClasper.region ⊆ f '' Canon.yGraphDomain := by
  refine union_subset (iUnion_subset fun v => ?_) (iUnion_subset fun i => ?_)
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, Canon.IsYGraph.star_mem_scaledDomain.1 v p
      (Canon.Clasper.Constituent.region_subset_domain _ hp), rfl⟩
  · rintro _ ⟨p, -, rfl⟩
    exact ⟨_, Canon.IsYGraph.star_mem_scaledDomain.2 i p, rfl⟩

/-- **Y-graphs given by embeddings.**  The clasper of a Y-graph in the sense of the proofs gives an
official Y-graph in the embedded handlebody.  An orientation-preserving diffeomorphism that is the
identity off the handlebody carries the framed link of the official Y-graph onto that of the
clasper. -/
theorem exists_isYGraph_toGraphClasper [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
    {f : EuclideanSpace ℝ (Fin 3) → M} (h : Canon.IsYGraph o.toOther f) :
    ∃ (G : GraphClasper o (∅ : Set M)) (U : Set M)
      (τ : Fin G.numEdges × Bool → Circle × ℂ → M) (D : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
      (e : Fin G.numEdges × Bool ≃ Fin h.toGraphClasper.numEdges × Bool),
      G.IsYGraph ∧ U ⊆ f '' Canon.yGraphDomain ∧
        G.IsSurgeryTube U (fun i => Canon.solidTorusCover (τ i)) ∧ (∀ i, range (τ i) ⊆ U) ∧
        (∀ x ∉ f '' Canon.yGraphDomain, D x = x) ∧
        Canon.IsOrientationPreserving o.toOther o.toOther D ∧
        h.toGraphClasper.IsCarriedLink D e τ := by
  have hk : ∀ v : Fin 4, h.toGraphClasper.kind v = .node ↔ v = 0 := fun v => by
    change starKind (fun _ => .leaf) v = .node ↔ v = 0
    refine Fin.cases ?_ (fun j => ?_) v <;> simp [starKind]
  have hd : ∀ v : Fin 4, h.toGraphClasper.kind v ≠ .diskLeaf := fun v => by
    change starKind (fun _ => .leaf) v ≠ .diskLeaf
    refine Fin.cases ?_ (fun j => ?_) v <;> simp [starKind]
  have hc : ∀ v w : Fin 4, h.toGraphClasper.InSameComponent v w := star_component (fun _ => .leaf)
    (by simp)
  obtain ⟨G, U, τ, D, e, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_isYGraph h.toGraphClasper ⟨Nat.succ_pos 3, hc⟩
      ⟨hd, fun v => ⟨(0 : Fin 4), hc v 0, (hk 0).2 rfl⟩⟩
      ((Nat.card_congr (Equiv.subtypeEquivRight hk)).trans Nat.card_unique) rfl
  exact ⟨G, U, τ, D, e, h1, h2.trans (region_toGraphClasper_subset h), h3, h4,
    fun x hx => h5 x fun hx' => hx (region_toGraphClasper_subset h hx'), h6, h7⟩

end Published2.Links.Clasper
