/-
The orientation of a composite of bordisms, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.Bordism.Comp
import Canon.Lemmas.Links2.Proofs.Bordism.Cylinder
import Canon.Published2.Bordism.GlueOrientation

/-!
# The orientation of a composite of bordisms

The composite of two bordisms has an orientation that agrees with those of the two pieces.  It is
the same in the proofs and officially, in every dimension.

## Main results

* `Published2.Links.Bordism.exists_preserves_compOrientation`
-/

open scoped Manifold ContDiff

namespace Published2.Links.Bordism

variable {m : ℕ} {X Y Z : Canon.ClosedOrientedManifold m} (W : Canon.Bordism X Y)
  (W' : Canon.Bordism Y Z)

/-- **The orientation of a composite.**  The manifolds glued in the proofs and officially are
diffeomorphic by a map which is the identity on the two pieces.  It carries the orientation
`Canon.Bordism.compOrientation`, with the sign `(-1) ^ m` of the two pieces, to the official one. -/
theorem exists_preserves_compOrientation :
    ∃ Φ : (W.gluing W').Space ≃ₘ^∞⟮Canon.collarModel m, 𝓡∂ (m + 1)⟯
        BordismB.GlueCarrier (official W) (official W'),
      (∀ w, Φ ((W.gluing W').inl w) = BordismB.glueInl _ _ (officialPoint W w)) ∧
      (∀ w, Φ ((W.gluing W').inr w) = BordismB.glueInr _ _ (officialPoint W' w)) ∧
      (signed m (Manifold.Orientation.ofOther (W.compOrientation W'))).Preserves
        (Published2.Bordism.glueOrientation (official W) (official W')) Φ := by
  have h := isGluing_official_comp W W'
  have h' := BordismB.isGluing_glue (official W) (official W')
  obtain ⟨ψ, hψ₁, hψ₂⟩ := h.exists_comparison h'
  have hloc := h.isLocalDiffeomorph_comparison h' hψ₁ hψ₂
  let Ψ := hloc.diffeomorphOfBijective (h.bijective_comparison h' hψ₁ hψ₂)
  refine ⟨(officialDiffeomorph (W.comp W')).trans Ψ, fun w => hψ₁ (officialPoint W w),
    fun w => hψ₂ (officialPoint W' w), fun x => ?_⟩
  exact (h.preserves_comparison h' hψ₁ hψ₂ _).comp (preserves_officialDiffeomorph (W.comp W') x)
    (Ψ.mdifferentiable (by simp) _) ((officialDiffeomorph (W.comp W')).mdifferentiable (by simp) _)

end Published2.Links.Bordism
