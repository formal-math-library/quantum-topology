/-
Nodes of Morse functions on closed four-manifolds.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Exists
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.Generic

/-!
# Every Morse function has a node

A pseudo-gradient of a Morse function on a closed four-manifold, in general position and adapted
at the critical points, has a node.  So every Morse function has a node, and, granted that the
nodes of one function are joined, so are those of nearby Morse members of a family.

## Main results

* `HandleCalculus.Cerf.exists_adapted_fieldNode`: a node of an adapted field;
* `HandleCalculus.Cerf.exists_isNodeOf`: every Morse function has a node;
* `HandleCalculus.Cerf.eventually_areNodesJoined_of_refl`: nearby Morse members are joined.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]

/-- Every Morse function on a closed four-manifold has a node of a pseudo-gradient adapted at
every critical point. -/
theorem exists_adapted_fieldNode {f : M → ℝ} (hf : IsMorseFunction (𝓡 4) f) :
    ∃ X φ, ∃ N : Node M, IsPseudoGradient f X ∧
      (∀ q, IsCriticalPoint (𝓡 4) f q → IsAdaptedAt f X q) ∧ IsFieldNode X φ N := by
  obtain ⟨X₀, hX₀⟩ := hf.exists_isPseudoGradient
  obtain ⟨X, hX, -, had, hlin, hno⟩ := exists_isPseudoGradient_generic_adapted hf hX₀
    isClosed_empty fun _ _ => notMem_empty _
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX.contMDiff_field
  obtain ⟨N, hN⟩ := exists_isFieldNode hX hf hφ hlin fun x p q i j hp hi hq hj =>
    hno φ hφ x p q i j hp hq (by omega)
  exact ⟨X, φ, N, hX, had, hN⟩

/-- Every Morse function on a closed four-manifold has a node. -/
theorem exists_isNodeOf {f : M → ℝ} (hf : IsMorseFunction (𝓡 4) f) :
    ∃ N : Node M, IsNodeOf f N :=
  let ⟨X, φ, N, hX, _, hN⟩ := exists_adapted_fieldNode hf
  ⟨N, X, φ, hX, hN⟩

/-- If any two nodes of one Morse function are joined, the nodes of nearby Morse members of a
family are joined. -/
theorem eventually_areNodesJoined_of_refl
    (hfix : ∀ g : M → ℝ, IsMorseFunction (𝓡 4) g → AreNodesJoined g g) {F : ℝ → M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (uncurry F)) {t₀ : ℝ}
    (hf : IsMorseFunction (𝓡 4) (F t₀)) : ∀ᶠ t in 𝓝 t₀, AreNodesJoined (F t₀) (F t) :=
  eventually_areNodesJoined (fun _ hg => exists_adapted_fieldNode hg) hfix hF hf

end HandleCalculus.Cerf

end
