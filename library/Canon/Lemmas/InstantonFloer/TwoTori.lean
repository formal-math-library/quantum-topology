/-
A closed surface in a three-manifold that is not connected.
-/
import Canon.Lemmas.BorderedFloer.SolidTorusSphere
import Canon.Lemmas.InstantonFloer.TorusSlice

/-!
# Two tori side by side

A closed oriented surface that is transverse to a link need not be connected.

## Main result

* `InstantonFloer.TorusSlice.isTransverseSurface_sum`: two tori form a transverse surface.
-/

open Set Topology

namespace InstantonFloer.TorusSlice

/-- **Two tori** side by side, each a slice of its product with the line, form a closed oriented
surface which is transverse to the empty link; it is not connected. -/
theorem isTransverseSurface_sum :
    IsTransverseSurface
      (∅ : Set (ℝ × ((Fin 2 → AddCircle (1 : ℝ)) ⊕ (Fin 2 → AddCircle (1 : ℝ))))) {q | q.1 = 0} ∅ ∧
      ¬ IsPreconnected
        {q : ℝ × ((Fin 2 → AddCircle (1 : ℝ)) ⊕ (Fin 2 → AddCircle (1 : ℝ))) | q.1 = 0} := by
  obtain ⟨μ⟩ := nonempty_rOrientation_torus
  refine ⟨isTransverseSurface_of_homeomorph_prod (.refl _) .id rfl ?_
    (BorderedFloer.SolidTorus.nonempty_rOrientation_sum μ μ) ∅ ∅ (by simp), fun h => ?_⟩
  · rintro (τ | τ) <;> obtain ⟨ψ, hψ, u, hu⟩ := exists_isOpenEmbedding_plane τ
    exacts [⟨_, IsOpenEmbedding.inl.comp hψ, u, congrArg _ hu⟩,
      ⟨_, IsOpenEmbedding.inr.comp hψ, u, congrArg _ hu⟩]
  · have h1 := h.image Prod.snd continuous_snd.continuousOn
    have h2 : Prod.snd '' {q : ℝ × ((Fin 2 → AddCircle (1 : ℝ)) ⊕ (Fin 2 → AddCircle (1 : ℝ))) |
        q.1 = 0} = univ := eq_univ_of_forall fun τ => ⟨(0, τ), rfl, rfl⟩
    rw [h2] at h1
    have h3 := h1.subset_isClopen isClopen_range_inl ⟨Sum.inl 0, trivial, mem_range_self _⟩
    simpa using h3 (mem_univ (Sum.inr 0))

end InstantonFloer.TorusSlice
