/-
Positive loops and diffeomorphisms.
-/
import Canon.CGP.DecoratedSurface

/-!
# The image of a positive loop under a diffeomorphism

* `CGP.IsPositiveLoopAround.image`: an orientation-preserving diffeomorphism carries positive loops
  around `x` to positive loops around the image of `x`.
-/

open scoped Manifold ContDiff
open BordismB

namespace CGP

/-- An orientation-preserving diffeomorphism `f` carries a positive loop around `x` in the
complement of `P` to a positive loop around `f x` in the complement of the image of `P`. -/
theorem IsPositiveLoopAround.image {S M : ClosedOrientedManifold 2}
    (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier) (hf : S.orientation.Preserves M.orientation f)
    {P : Set S.carrier} {Q : Set M.carrier} (hQ : f '' P = Q) {x : S.carrier} {y : ↥Pᶜ}
    {γ : Path y y} (h : IsPositiveLoopAround S P x γ) (φ : C(↥Pᶜ, ↥Qᶜ))
    (hφ : ∀ z, (φ z : M.carrier) = f z) :
    IsPositiveLoopAround M Q (f x) (γ.map φ.continuous) := by
  obtain ⟨e, he, hes, heo, he0, heP, heγ⟩ := h
  refine ⟨f ∘ e, f.toHomeomorph.isOpenEmbedding.comp he, f.contMDiff_toFun.comp hes,
    fun w => (hf (e w)).comp (heo w) (f.mdifferentiable (by simp) _)
      (hes.mdifferentiable (by simp) w), congrArg f he0, ?_, fun t => ?_⟩
  · rw [Set.image_comp, ← hQ, ← Set.image_inter (EquivLike.injective f), heP, Set.image_singleton]
  · exact (hφ (γ t)).trans (congrArg f (heγ t))

end CGP
