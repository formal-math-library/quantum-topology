/-
Cusp-parallel surfaces of the proofs and end-parallel surfaces of the library.
-/
import Canon.Other.Proofs.Manifold.ThreeManifold.EssentialTorus
import Canon.Published2.ThreeManifold.EndParallel

/-!
# Surfaces parallel to an end

`Canon.IsCuspParallel S` is the official `Published2.ThreeManifold.IsEndParallel S`, for all subsets
of all spaces: the half-line is the interval `[0, ∞)` in the one and the type of nonnegative real
numbers in the other.

## Main statement

* `Published2.Links.ThreeManifold.isCuspParallel_iff`: the equivalence.
-/

namespace Published2.Links.ThreeManifold

/-- The interval `[0, ∞)` and the type of nonnegative real numbers are one space. -/
def halfLineHomeomorph : Set.Ici (0 : ℝ) ≃ₜ NNReal where
  toFun t := ⟨t, t.2⟩
  invFun t := ⟨t, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := NNReal.continuous_coe.subtype_mk _

/-- A subset of a space is cusp parallel in the sense of the proofs exactly when it is parallel to
an end in the official sense. -/
theorem isCuspParallel_iff {M : Type*} [TopologicalSpace M] {S : Set M} :
    Canon.IsCuspParallel S ↔ Published2.ThreeManifold.IsEndParallel S := by
  let φ := (Homeomorph.refl S).prodCongr halfLineHomeomorph
  constructor
  · rintro ⟨h, hh, h0⟩
    exact ⟨_, hh.comp φ.symm.isClosedEmbedding, h0⟩
  · rintro ⟨e, he, h0⟩
    exact ⟨_, he.comp φ.isClosedEmbedding, h0⟩

end Published2.Links.ThreeManifold
