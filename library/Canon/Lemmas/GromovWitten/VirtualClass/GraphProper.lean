/-
The chart map of a graph is proper over the stable maps without branch points on a circle.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.BranchAnnulus
import Canon.Lemmas.GromovWitten.VirtualClass.Hausdorff

/-!
# The chart map of a graph is proper

The vertices of a graph have charts whose vectors belong to functions with branch points in the unit
disc.  Functions at all vertices give a stable map without branch points on the circle `|z| = 1`.
This defines a proper map to the space of such stable maps.

## Main results

* `GromovWitten.VertexChart.isCompact_preimage`
-/

open Set Topology
open Canon.Models.RiemannSphereOnePoint GromovWitten.FixedMaps
open scoped OnePoint

noncomputable section

namespace GromovWitten

/-- The preimage of a compact set of stable maps without branch points on the circle `|z| = 1` is
compact, for a continuous map that takes vectors at the vertices of a graph to stable maps with
their branch points, in the unit disc for `Sum.inl` and outside for `Sum.inr`. -/
theorem VertexChart.isCompact_preimage {α β : Type} [Finite α] [Finite β] {g' n' r : α ⊕ β → ℕ}
    {m : ℕ} (hm : 0 < m) (X : ∀ v, VertexChart (g' v) (n' v) m (r v)) {g d : ℕ} (hd : 0 < d)
    {G : {y : ∀ v, (X v).bundle.Total //
      ∀ v, y v ∈ (X v).zeros ∧ ∀ b ∈ (X v).branch (y v), ‖b‖ < 1} → StableMap.Moduli g 0 d}
    (hG : Continuous G) (hl : ∀ y v, ∀ b ∈ (X (.inl v)).branch (y.1 (.inl v)),
      (b : OnePoint ℂ) ∈ (G y).branchPoints) (hr : ∀ y v, ∀ b ∈ (X (.inr v)).branch (y.1 (.inr v)),
        sphereInv b ∈ (G y).branchPoints) {K : Set (StableMap.Moduli g 0 d)} (hK : IsCompact K)
    (h : ∀ f ∈ K, ∀ z : ℂ, ‖z‖ = 1 → (z : OnePoint ℂ) ∉ f.branchPoints) : IsCompact (G ⁻¹' K) := by
  have := StableMap.t2Space_stableMaps (g := g) (n := 0) hd
  obtain ⟨s, hs, hKs⟩ := StableMap.Moduli.exists_ring_of_isCompact hd hK h
  have hS : IsCompact {y : ∀ v, (X v).bundle.Total |
      ∀ v, y v ∈ {x ∈ (X v).zeros | ∀ b ∈ (X v).branch x, ‖b‖ ≤ max s 0}} := by
    have := isCompact_univ_pi fun v => (X v).isCompact_setOf_norm_branch_le hm (max s 0)
    simpa only [Set.pi, mem_univ, true_imp_iff] using this
  refine (Topology.IsInducing.subtypeVal.isCompact_preimage' hS fun y hy => ?_).of_isClosed_subset
    (hK.isClosed.preimage hG) fun y hy v => ⟨(y.2 v).1, fun b hb => le_max_iff.2 ?_⟩
  · exact ⟨⟨y, fun v => ⟨(hy v).1, fun b hb => ((hy v).2 b hb).trans_lt (max_lt hs one_pos)⟩⟩, rfl⟩
  rcases eq_or_ne b 0 with rfl | hb0
  · exact .inr norm_zero.le
  have hb1 : ¬ ‖b⁻¹‖ < s := fun h1 => (h1.trans hs).not_gt (by
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.2 hb0)).2 ((y.2 v).2 b hb))
  rcases v with v | v
  · exact .inl ((hKs _ hy b (hl y v b hb)).resolve_right hb1).le
  · have h1 := hr y v b hb
    rw [sphereInv_coe_of_ne hb0] at h1
    exact .inl (inv_inv b ▸ (hKs _ hy _ h1).resolve_left hb1).le

end GromovWitten
