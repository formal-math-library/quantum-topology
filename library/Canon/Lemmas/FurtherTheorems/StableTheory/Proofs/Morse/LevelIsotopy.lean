/-
The levels of a family of functions at a regular value.
-/
import Canon.Lemmas.Manifold.LevelFamily
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Morse.LevelMap

/-!
# Levels moved by a family of functions

If zero is a regular value of all functions of a smooth family on a compact manifold with boundary,
the zero sets of the first and of the last one are diffeomorphic, and the restrictions of a map of
the manifold to them are homotopic.

## Main results

* `FurtherTheorems.StableTheory.IsLevel.exists_diffeomorph_of_family`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB

noncomputable section

namespace FurtherTheorems.StableTheory.IsLevel

variable {m : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  [IsManifold (𝓡∂ (m + 1)) ∞ X] {o : Manifold.Orientation (𝓡∂ (m + 1)) X}
  {L L' : ClosedOrientedManifold m} {β : ℝ × L.carrier → X} {β' : ℝ × L'.carrier → X} {η η' : ℝ}

/-- **Levels in a family.**  The zero sets of the two ends of a family of functions with regular
value zero are diffeomorphic by a diffeomorphism homotopic to the identity. -/
theorem exists_diffeomorph_of_family [T2Space X] [CompactSpace X] {H : ℝ → X → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) 𝓘(ℝ, ℝ) ∞ (uncurry H))
    (hint : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H t x = 0 → (𝓡∂ (m + 1)).IsInteriorPoint x)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H t x = 0 → mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (H t) x ≠ 0)
    (h : IsLevel o (H 0) L β η) (h' : IsLevel o (H 1) L' β' η') {K : Type*} [TopologicalSpace K]
    (G : C(X, K)) :
    ∃ u : L.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ L'.carrier, L.orientation.Preserves L'.orientation u ∧
      (G.comp h.incl).Homotopic ((G.comp h'.incl).comp ⟨u, u.continuous⟩) := by
  obtain ⟨ψ, hψ, h0, -, hlev⟩ := Manifold.exists_diffeomorph_family_keeping_levels hH
    (isClosed_singleton (x := (0 : ℝ))) hint hreg
  have h1 := fun x => hlev 1 (right_mem_Icc.2 zero_le_one) 0 rfl x
  obtain ⟨u, huo, hu⟩ := h.exists_diffeomorph h' (ψ 1)
    (o.preserves_of_diffeomorph_family ψ hψ (Diffeomorph.ext h0) 1) (fun x => (h1 x).1)
    fun x => (h1 x).2.2
  refine ⟨u, huo, ⟨⟨⟨fun p => G (ψ p.1 (β (0, p.2))), ?_⟩, fun y => ?_, fun y => ?_⟩⟩⟩
  · exact G.continuous.comp (hψ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (h.continuous_incl.comp continuous_snd)))
  · exact congrArg G (h0 _)
  · exact congrArg G (hu y).symm

end FurtherTheorems.StableTheory.IsLevel
