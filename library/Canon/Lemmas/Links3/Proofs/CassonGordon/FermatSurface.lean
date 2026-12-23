/-
The triangulated Fermat surface as the realisation of a simplicial complex.
-/
import Canon.Lemmas.CassonGordon.CyclicSurface.Basic
import Canon.Published3.SimplicialComplex.TripartiteSurface
import Canon.Triangulation.Basic

/-!
# The triangulated Fermat surface

The proofs about Casson–Gordon invariants build a closed surface from triangles with one vertex of
each of three colours, as a space of weights on the vertices.  It is the realisation of the official
simplicial complex, the triangular embedding of the complete tripartite graph.

## Main results

* `Published3.Links.FermatSurface.mem_stdRealization_iff`: the weights are the points of the
  realisation.
* `Published3.Links.FermatSurface.exists_homeomorph`: the two spaces are homeomorphic.
-/

open Knot.CassonGordon

namespace Published3.Links.FermatSurface

variable {N : ℕ} [NeZero N]

/-- **The points.**  Weights on the vertices of the official complex are a point of its realisation
exactly when they are the weights of a point of a triangle of the surface. -/
theorem mem_stdRealization_iff (x : Fin 3 × ZMod N → ℝ) :
    x ∈ (tripartiteSurface N).stdRealization ↔ ∃ p : CyclicSurface N, ∀ v, p.1 v.1 v.2 = x v := by
  simp only [AbstractSimplicialComplex.stdRealization, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, ⟨-, a, ha, hs⟩, ⟨hx, hx'⟩, h0⟩
    have hzero : ∀ k y, y ≠ a k → x (k, y) = 0 := fun k y hy => h0 _ fun h => hy (hs _ h)
    obtain ⟨t, ht⟩ : ∃ t : Triangle N, t.vertex = a := by
      simp only [Fin.sum_univ_three] at ha
      rcases ha with h | h
      · refine ⟨((a 0, a 1), false), funext fun k => ?_⟩
        fin_cases k
        · rfl
        · rfl
        · exact (sub_sub _ _ _).trans (sub_eq_of_eq_add' h.symm)
      · refine ⟨((a 0, a 1), true), funext fun k => ?_⟩
        fin_cases k
        · rfl
        · rfl
        · exact (sub_sub _ _ _).trans (sub_eq_of_eq_add' h.symm)
    have hsum : ∑ k, x (k, a k) = 1 := by
      rw [← hx', Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun k _ => (Finset.sum_eq_single (a k)
        (fun y _ hy => hzero k y hy) fun h => absurd (Finset.mem_univ _) h).symm
    refine ⟨CyclicSurface.point t ⟨fun k => x (k, a k), fun k => hx _, hsum⟩, fun ⟨k, y⟩ => ?_⟩
    change (if y = t.vertex k then x (k, a k) else 0) = x (k, y)
    rw [ht]
    split_ifs with h
    · rw [h]
    · exact (hzero k y h).symm
  · rintro ⟨⟨_, t, l, rfl⟩, h⟩
    obtain rfl : x = fun v => if v.2 = t.vertex v.1 then l.1 v.1 else 0 := funext fun v => (h v).symm
    refine ⟨Finset.univ.image fun k => (k, t.vertex k), ⟨Finset.univ_nonempty.image _, t.vertex, ?_,
      ?_⟩, ⟨fun v => ?_, ?_⟩, fun v hv => if_neg fun h => hv ?_⟩
    · rw [Triangle.sum_vertex, Triangle.level]
      cases t.2
      exacts [Or.inl rfl, Or.inr rfl]
    · intro v hv
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
      rfl
    · dsimp only
      split_ifs
      exacts [l.2.1 _, le_rfl]
    · rw [Fintype.sum_prod_type, ← l.2.2]
      exact Finset.sum_congr rfl fun k _ => (Finset.sum_ite_eq' _ _ _).trans
        (if_pos (Finset.mem_univ _))
    · exact Finset.mem_image.2 ⟨v.1, Finset.mem_univ _, Prod.ext rfl h.symm⟩

/-- **The surface.**  The surface of the proofs is the realisation of the official complex: the
weights of the vertices are the coordinates. -/
theorem exists_homeomorph : ∃ h : CyclicSurface N ≃ₜ (tripartiteSurface N).stdRealization,
    ∀ p v, (h p).1 v = p.1 v.1 v.2 := by
  refine ⟨{
    toFun := fun p => ⟨fun v => p.1 v.1 v.2, (mem_stdRealization_iff _).2 ⟨p, fun _ => rfl⟩⟩
    invFun := fun x => ⟨fun k y => x.1 (k, y), ?_⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := ?_
    continuous_invFun := ?_ }, fun _ _ => rfl⟩
  · obtain ⟨p, hp⟩ := (mem_stdRealization_iff x.1).1 x.2
    rw [← show p.1 = fun k y => x.1 (k, y) from funext fun k => funext fun y => hp (k, y)]
    exact p.2
  · exact Continuous.subtype_mk (continuous_pi fun v =>
      (continuous_apply v.2).comp ((continuous_apply v.1).comp continuous_subtype_val)) _
  · exact Continuous.subtype_mk (continuous_pi fun k => continuous_pi fun y =>
      continuous_pi_iff.1 continuous_subtype_val (k, y)) _

end Published3.Links.FermatSurface
