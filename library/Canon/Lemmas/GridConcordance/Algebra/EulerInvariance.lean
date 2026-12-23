/-
The Euler characteristic of the associated graded complex under filtered homotopy equivalences.
-/
import Canon.Lemmas.GridConcordance.Algebra.GradedPieceHomology

/-!
# Invariance of the Euler characteristic

Graded filtered homotopy equivalences preserve the graded Euler characteristic of the homology of
the associated graded complex.

## Main results

* `GridConcordance.gradedEulerChar_eq_of_homotopy`
-/

namespace GridConcordance

variable {K : Type*} [Field K] {M M' : Type*} [AddCommGroup M] [Module K M] [AddCommGroup M']
  [Module K M'] {G F : ℤ → Submodule K M} {d : M →ₗ[K] M} {G' F' : ℤ → Submodule K M'}
  {d' : M' →ₗ[K] M'}

/-- Graded filtered homotopy equivalences preserve the graded Euler characteristic of the
associated graded complex. -/
theorem gradedEulerChar_eq_of_homotopy (hd : ∀ m, ∀ x ∈ G m, d x ∈ G (m - 1))
    (hd' : ∀ m, ∀ x ∈ G' m, d' x ∈ G' (m - 1))
    (f : M →ₗ[K] M') (g : M' →ₗ[K] M) (k : M →ₗ[K] M) (k' : M' →ₗ[K] M')
    (hf : f ∘ₗ d = d' ∘ₗ f) (hg : g ∘ₗ d' = d ∘ₗ g)
    (hfG : ∀ m, ∀ x ∈ G m, f x ∈ G' m) (hgG : ∀ m, ∀ y ∈ G' m, g y ∈ G m)
    (hfF : ∀ a, ∀ x ∈ F a, f x ∈ F' a) (hgF : ∀ a, ∀ y ∈ F' a, g y ∈ F a)
    (hkG : ∀ m, ∀ x ∈ G m, k x ∈ G (m + 1)) (hkF : ∀ a, ∀ x ∈ F a, k x ∈ F a)
    (hkG' : ∀ m, ∀ y ∈ G' m, k' y ∈ G' (m + 1)) (hkF' : ∀ a, ∀ y ∈ F' a, k' y ∈ F' a)
    (hgf : g ∘ₗ f = LinearMap.id - d ∘ₗ k - k ∘ₗ d)
    (hfg : f ∘ₗ g = LinearMap.id - d' ∘ₗ k' - k' ∘ₗ d') :
    Module.gradedEulerChar K (fun m a => GradedPieceHomology G F d m a) =
      Module.gradedEulerChar K (fun m a => GradedPieceHomology G' F' d' m a) := by
  refine finsum_congr fun p => ?_
  obtain ⟨e⟩ := nonempty_gradedPieceHomology_equiv hd hd' f g k k' hf hg hfG hgG hfF hgF hkG hkF
    hkG' hkF' hgf hfg p.1 p.2
  rw [e.finrank_eq]

end GridConcordance
