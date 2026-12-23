import Canon.Lemmas.Links2.Proofs.Manifold.CollarGluing
import Canon.Other.Proofs.Lemmas.Manifold.Glue.Reparam
import Canon.Published2.CollarGluing.Congr

/-!
# Reparametrising the seam of a glued manifold

If both collars of a gluing are those of another one, precomposed with a diffeomorphism `e` of the
seam, the proofs identify the two glued manifolds.  This is the official diffeomorphism glued from
the identities of the two pieces, with `e` on the seam, for all such pairs of gluings.

## Main results

* `Published2.Links.CollarReparam.preservesCollars`: the identities preserve the official collars.
* `Published2.Links.CollarReparam.diffeomorph_trans`: the two diffeomorphisms agree.
-/

open scoped Manifold ContDiff

namespace Published2.Links.CollarReparam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold J ∞ Y]
  {Y₀ : Type*} [TopologicalSpace Y₀] [ChartedSpace H Y₀] [IsManifold J ∞ Y₀]
  {W₁ : Type*} [TopologicalSpace W₁] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₁]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W₁]
  {W₂ : Type*} [TopologicalSpace W₂] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₂]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W₂]
  {G₀ : Canon.Manifold.CollarGluing J Y₀ W₁ W₂} {G : Canon.Manifold.CollarGluing J Y W₁ W₂}
  {e : Y₀ ≃ₘ^∞⟮J, J⟯ Y}

/-- If the collars of `G₀` are those of `G` reparametrised by `e`, the identities of the two pieces
preserve the official collars, with the map `e` of the seams. -/
theorem preservesCollars (h : Canon.Manifold.CollarGluing.IsReparam G₀ G e) :
    Published2.CollarGluing.PreservesCollars (CollarGluing.equiv G₀) (CollarGluing.equiv G)
      (Diffeomorph.refl (J.prod (𝓡∂ 1)) W₁ ∞) (Diffeomorph.refl (J.prod (𝓡∂ 1)) W₂ ∞) e :=
  ⟨fun _ ↦ .of_forall fun p ↦ h.collar₁_eq (p.2, p.1),
    fun _ ↦ .of_forall fun p ↦ h.collar₂_eq (p.2, p.1)⟩

/-- **The diffeomorphism of the proofs between two gluings with reparametrised collars is the
official one**, glued from the identities of the two pieces. -/
theorem diffeomorph_trans (h : Canon.Manifold.CollarGluing.IsReparam G₀ G e) :
    h.diffeomorph.trans (CollarGluing.diffeomorph G) =
      (CollarGluing.diffeomorph G₀).trans
        (Published2.CollarGluing.congr _ _ e (preservesCollars h)) :=
  Diffeomorph.ext fun p ↦ by rcases G₀.exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl

end Published2.Links.CollarReparam
