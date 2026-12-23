/-
Star charts of the Y-graphs into which fission splits one clasper.
-/
import Canon.Clasper.Graph
import Canon.FiniteTypeFoundations.Cobordism.Surface
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.OrientedManifold

/-!
# Star charts of the Y-graphs of a fission

Fission cuts a connected clasper with leaves and nodes at the edges between its nodes.  Each node is
left with three edges that end at leaves.  These are old ones, or two new ones for each cut edge.

## Main definitions

* `FurtherTheorems.LMOFunctor.IsCutAtlas`: where the leaves of the Y-graphs lie.
-/

open Set Metric Topology Clasper FiniteTypeFoundations
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.LMOFunctor

/-- The Y-graphs `S v`, with star charts `χ` without twists and with the leaf `leafAt v i` at the slot
`i` of the node of `S v`, are **cut** with the loops `k` out of a clasper with the incidences `ends₀`
and the star charts `χ₀`, one of them for each node `v`.

* The leaf at a slot whose edge ends at the leaf `l` of the clasper has the core of `l`, and its
  parallel slides to that of `l` in the chart of `l`, off the core.
* The leaves at the two ends of an edge between nodes have the two loops `k` as cores in an oriented
  copy of space, and each of them bounds a disc near the clasper off the cores of all other leaves. -/
structure IsCutAtlas (k : Bool → Circle → Space) {W : Manifold.OrientedManifold.{0} (𝓡 3)}
    {nl nd nn ne : ℕ} (ends₀ : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool)
    (χ₀ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → W.carrier)
    (S : Fin nn → GraphClasper W.orientation (∅ : Set W.carrier))
    (ends : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes × Fin 3 ≃
      Fin (S v).numEdges × Bool)
    (χ : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes → ℝ × ℂ →
      W.carrier)
    (leafAt : ∀ v, Fin 3 → Fin (S v).numLeaves) : Prop where
  isAtlas : ∀ v, IsAtlas W.orientation ∅ (S v).leaf (S v).diskLeaf (S v).node (S v).edge
    (ends v) (fun _ => false) (χ v)
  bijective_leafAt : ∀ v, Function.Bijective (leafAt v)
  ends_leafAt : ∀ v i u, (ends v (Sum.inl (leafAt v i))).1 = (ends v (Sum.inr (Sum.inr (u, i)))).1
  core_leaf : ∀ v i l, (ends₀ (Sum.inr (Sum.inr (v, i)))).1 = (ends₀ (Sum.inl l)).1 →
    ∀ z : Circle, χ v (Sum.inl (leafAt v i)) (0, (z : ℂ)) = χ₀ (Sum.inl l) (0, (z : ℂ))
  parallel_leaf : ∀ v i l, (ends₀ (Sum.inr (Sum.inr (v, i)))).1 = (ends₀ (Sum.inl l)).1 →
    ∃ H : ℝ → Circle → W.carrier,
      ContinuousOn (fun p : ℝ × Circle => H p.1 p.2) (Icc 0 1 ×ˢ univ) ∧
      (∀ z : Circle, H 0 z = χ v (Sum.inl (leafAt v i)) (0, ((101 / 100 : ℝ) : ℂ) * z)) ∧
      (∀ z : Circle, H 1 z = χ₀ (Sum.inl l) (0, ((101 / 100 : ℝ) : ℂ) * z)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, ∃ q ∈ leafDomain, ¬(q.1 = 0 ∧ ‖q.2‖ = 1) ∧
        H t z = χ₀ (Sum.inl l) q
  core_edge : ∀ a b, a ≠ b → (ends₀ (Sum.inr (Sum.inr a))).1 = (ends₀ (Sum.inr (Sum.inr b))).1 →
    ∃ (φ : Space → W.carrier) (β : Bool),
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ ∧ Function.Injective φ ∧
      (haveI : IsManifold (𝓡 3) 1 W.carrier := IsManifold.of_le (n := ∞) (by simp);
        (Manifold.Orientation.euclidean 3).Preserves W.orientation φ) ∧
      ∀ z : Circle, χ a.1 (Sum.inl (leafAt a.1 a.2)) (0, (z : ℂ)) = φ (k β z) ∧
        χ b.1 (Sum.inl (leafAt b.1 b.2)) (0, (z : ℂ)) = φ (k (!β) z)
  disc_edge : ∀ a b, a ≠ b → (ends₀ (Sum.inr (Sum.inr a))).1 = (ends₀ (Sum.inr (Sum.inr b))).1 →
    ∃ d : C(closedBall (0 : ℂ) 1, W.carrier),
      (∀ z : Circle, d ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩ =
        χ a.1 (Sum.inl (leafAt a.1 a.2)) (0, (z : ℂ))) ∧
      (∀ w, d w ∈ ⋃ c, χ₀ c '' chartDomain c) ∧
      ∀ s, s ≠ a → s ≠ b → ∀ w (z : Circle), d w ≠ χ s.1 (Sum.inl (leafAt s.1 s.2)) (0, (z : ℂ))

end FurtherTheorems.LMOFunctor

end
