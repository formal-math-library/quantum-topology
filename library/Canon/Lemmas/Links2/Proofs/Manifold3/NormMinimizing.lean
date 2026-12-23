/-
Surfaces of least complexity in their homology class, in the proofs and by the official norm.
-/
import Canon.Lemmas.Links2.Proofs.Manifold3.ThurstonNorm

/-!
# Norm-minimizing surfaces

The proofs call a surface in a closed orientable 3-manifold norm-minimizing for a second homology
class when it represents the class and its complexity is the Thurston norm of the class.  With the
official notions this says that the surface is locally flat, carries the class, and has the official
complexity `χ₋` equal to the official Thurston norm.

## Main results

* `Published2.Links.ThurstonNorm.isThurstonNormMinimizing_iff`: the equivalence.
-/

open AlgebraicTopology

namespace Published2.Links.ThurstonNorm

variable {W : Type} [TopologicalSpace W] {S : Set W} {α : singularHomology ℤ 2 W}

/-- A surface `S` minimizes the complexity in the homology class `α` in the sense of the proofs if
and only if the space is a closed orientable 3-manifold and `S` is a locally flat surface that
carries `α` and whose official complexity `χ₋` is the official Thurston norm of `α`. -/
theorem isThurstonNormMinimizing_iff :
    Canon.IsThurstonNormMinimizing S (otherHomologyEquiv 2 W α) ↔
      TopManifold.IsClosedManifold 3 W ∧ Nonempty (TopManifold.Orientation 3 W) ∧
        TopManifold.IsProperSubmanifold 3 2 S ∧ IsSurfaceClass S α ∧
          ∃ m : ℕ, Surface.HasChiMinus S m ∧ Manifold3.thurstonNorm α = m := by
  constructor
  · rintro ⟨hS, n, hn, hc⟩
    obtain ⟨hW, ho, m, rfl, hm⟩ := hasThurstonNorm_iff.1 hn
    obtain ⟨k, hk, hp, hα, hχ⟩ :=
      (isRepresentedBySurface_and_hasThurstonComplexity_iff hW ho).1 ⟨hS, hc⟩
    obtain rfl : m = k := by exact_mod_cast hk
    exact ⟨hW, ho, hp, hα, m, hχ, hm⟩
  · rintro ⟨hW, ho, hp, hα, m, hχ, hm⟩
    obtain ⟨hS, hc⟩ :=
      (isRepresentedBySurface_and_hasThurstonComplexity_iff hW ho).2 ⟨m, rfl, hp, hα, hχ⟩
    exact ⟨hS, m, hasThurstonNorm_iff.2 ⟨hW, ho, m, rfl, hm⟩, hc⟩

end Published2.Links.ThurstonNorm
