import Canon.Export.Manifold.PseudoGradient
import Canon.Lemmas.Links2.Proofs.Morse.Adapted
import Canon.Other.Proofs.Manifold.Morse

/-!
# Morse functions

The proofs ask for a non-degenerate critical point that the function is twice continuously
differentiable and read its Hessian with full derivatives; the official notion takes derivatives
within the range of the model.  For smooth functions the two notions agree, and with them the two
notions of a Morse function.

## Main result

* `Published2.Links.Morse.isMorseFunction_iff`: the Morse functions are the same.
-/

open scoped Manifold ContDiff

namespace Published2.Links.Morse

/-- **The Morse functions are the same**: a real function on a smooth manifold without boundary is
a Morse function in the sense of the proofs exactly when it is one in the official sense. -/
theorem isMorseFunction_iff {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {f : M → ℝ} :
    Canon.IsMorseFunction (𝓡 n) f ↔ Export.Manifold.IsMorseFunction n f := by
  have key (h : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (p : M) :=
    isNondegenerateCriticalPoint_iff ((h p).of_le (by norm_cast))
  exact ⟨fun h => ⟨h.1, fun p hp => (key h.1 p).1 (h.2 p hp)⟩,
    fun h => ⟨h.1, fun p hp => (key h.1 p).2 (h.2 p hp)⟩⟩

end Published2.Links.Morse
