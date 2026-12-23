import Canon.Other.Proofs.Manifold.InfiniteCyclicCover
import Canon.Topology.InfiniteCyclicCovering

/-!
# Infinite cyclic coverings: two versions that agree

A proof in the library describes an infinite cyclic covering with a generator `τ` of its covering
transformations by `Canon.IsInfiniteCyclicCover`, where `τ` preserves the fibres and its powers move
every point of a fibre onto every other.  This is the official notion `IsInfiniteCyclicCovering`.
-/

namespace Published3.Links.InfiniteCyclic

/-- A map `p` with a homeomorphism `τ` is an infinite cyclic cover in the sense of the proof if and
only if it is an infinite cyclic covering with generator `τ` in the official sense. -/
theorem isInfiniteCyclicCover_iff {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (p : E → X) (τ : E ≃ₜ E) :
    Canon.IsInfiniteCyclicCover p τ ↔ IsInfiniteCyclicCovering p τ := by
  constructor
  · intro h
    refine ⟨h.isCoveringMap, h.surjective, h.pathConnected, fun e e' => ⟨h.exists_pow e e', ?_⟩,
      h.free⟩
    rintro ⟨n, rfl⟩
    induction n generalizing e with
    | zero => rfl
    | succ n ih => exact (h.comp_eq e).symm.trans ((ih (τ e)).trans (by rw [zpow_add_one]; rfl))
    | pred n ih =>
      have hτ : p e = p (τ⁻¹ e) := by
        rw [← h.comp_eq (τ⁻¹ e)]
        exact congrArg p (τ.apply_symm_apply e).symm
      exact hτ.trans ((ih (τ⁻¹ e)).trans (by rw [zpow_sub_one]; rfl))
  · rintro ⟨hp, hs, hc, he, hf⟩
    exact ⟨hp, hs, hc, fun e => ((he e (τ e)).2 ⟨1, by simp⟩).symm, fun e e' => (he e e').1, hf⟩

end Published3.Links.InfiniteCyclic
