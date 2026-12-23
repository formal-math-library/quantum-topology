/-
Centred triangles are preserved by isomorphisms of graphs.
-/
import Canon.Combinatorics.SimpleGraph.Hyperbolic

/-!
# Centred triangles under isomorphisms

* `SimpleGraph.IsCentredHyperbolic.of_iso`.
-/

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- An isomorphism preserves distances. -/
theorem Iso.dist_apply (e : G ≃g H) (hG : G.Connected) (x y : V) :
    H.dist (e x) (e y) = G.dist x y := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x y
    simpa [hp] using dist_le (p.map e.toHom)
  · obtain ⟨p, hp⟩ := ((e.connected_iff).1 hG).exists_walk_length_eq_dist (e x) (e y)
    have := dist_le ((p.map e.symm.toHom).copy (e.symm_apply_apply x) (e.symm_apply_apply y))
    simpa [hp] using this

/-- Centred hyperbolicity passes along an isomorphism of graphs. -/
theorem IsCentredHyperbolic.of_iso {k : ℝ} (h : G.IsCentredHyperbolic k) (e : G ≃g H) :
    H.IsCentredHyperbolic k := by
  obtain ⟨hG, hc⟩ := h
  have hH : H.Connected := e.connected_iff.1 hG
  refine ⟨hH, fun x y z p q r hp hq hr => ?_⟩
  have hd : ∀ a b, G.dist (e.symm a) (e.symm b) = H.dist a b := fun a b => by
    rw [← Iso.dist_apply e hG, e.apply_symm_apply, e.apply_symm_apply]
  obtain ⟨c, hu, hv, hw⟩ := hc _ _ _ (p.map e.symm.toHom) (q.map e.symm.toHom)
    (r.map e.symm.toHom) (by simp [hp, hd]) (by simp [hq, hd]) (by simp [hr, hd])
  have key : ∀ {a b} (w : H.Walk a b), (∃ v ∈ (w.map e.symm.toHom).support,
      (G.dist c v : ℝ) ≤ k) → ∃ v ∈ w.support, (H.dist (e c) v : ℝ) ≤ k := by
    rintro a b w ⟨v, hv, hcv⟩
    rw [Walk.support_map, List.mem_map] at hv
    obtain ⟨v', hv', rfl⟩ := hv
    refine ⟨v', hv', ?_⟩
    rw [← hd, e.symm_apply_apply]
    exact hcv
  exact ⟨e c, key p hu, key q hv, key r hw⟩

end SimpleGraph
