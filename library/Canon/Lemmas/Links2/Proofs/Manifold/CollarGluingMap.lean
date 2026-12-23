/-
Maps of manifolds glued along collars: the two notions agree.
-/
import Canon.Lemmas.Links2.Proofs.Manifold.CollarGluing
import Canon.Other.Proofs.Lemmas.Manifold.Glue.Congr
import Canon.Published2.CollarGluing.Congr

/-!
# Maps of manifolds glued along collars

The proofs glue two diffeomorphisms `φ` and `ψ` of manifolds with the same interface `Y` that agree
with the collars near `Y`.  These are the pairs that preserve the collars in the official sense with
the identity of `Y`, and the glued diffeomorphisms are the official ones, under the diffeomorphisms
`Published2.Links.CollarGluing.diffeomorph` of the glued manifolds.

## Main results

* `Published2.Links.CollarGluing.preservesCollars_iff`: the conditions agree.
* `Published2.Links.CollarGluing.diffeomorph_congrMap`: the glued maps agree.
* `Published2.Links.CollarGluing.congr_trans_diffeomorph`: the glued diffeomorphisms agree.
-/

open Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.CollarGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  [IsManifold J ∞ Y]
  {W₁ : Type*} [TopologicalSpace W₁] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₁]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W₁]
  {W₂ : Type*} [TopologicalSpace W₂] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₂]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W₂]
  {V₁ : Type*} [TopologicalSpace V₁] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) V₁]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ V₁]
  {V₂ : Type*} [TopologicalSpace V₂] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) V₂]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ V₂]
  {G : Canon.Manifold.CollarGluing J Y W₁ W₂} {G' : Canon.Manifold.CollarGluing J Y V₁ V₂}

/-- A property of the points of `Y × [0, ∞)` near `(y, 0)` is one of the points of `[0, ∞) × Y` near
`(0, y)`. -/
theorem eventually_swap_iff {y : Y} {P : Y × EuclideanHalfSpace 1 → Prop} :
    (∀ᶠ p in 𝓝 ((0 : EuclideanHalfSpace 1), y), P p.swap) ↔ ∀ᶠ p in 𝓝 (y, 0), P p := by
  rw [nhds_swap y 0]
  exact Iff.rfl

/-- **Preserving the collars.**  Two maps agree with the collars near the interface in the sense of
the proofs exactly when they preserve the official collars, with the identity of the interface. -/
theorem preservesCollars_iff {f : W₁ → V₁} {f' : W₂ → V₂} :
    CollarGluing.PreservesCollars (equiv G) (equiv G') f f' id ↔
      (∀ y, ∀ᶠ p in 𝓝 (y, 0), f (G.collar₁ p) = G'.collar₁ p) ∧
        ∀ y, ∀ᶠ p in 𝓝 (y, 0), f' (G.collar₂ p) = G'.collar₂ p :=
  ⟨fun h => ⟨fun y => eventually_swap_iff.1 (h.left y), fun y => eventually_swap_iff.1 (h.right y)⟩,
    fun h => ⟨fun y => eventually_swap_iff.2 (h.1 y), fun y => eventually_swap_iff.2 (h.2 y)⟩⟩

variable {φ : W₁ ≃ₘ^∞⟮J.prod (𝓡∂ 1), J.prod (𝓡∂ 1)⟯ V₁}
  {ψ : W₂ ≃ₘ^∞⟮J.prod (𝓡∂ 1), J.prod (𝓡∂ 1)⟯ V₂}
  (h₁ : ∀ y, ∀ᶠ p in 𝓝 (y, 0), φ (G.collar₁ p) = G'.collar₁ p)
  (h₂ : ∀ y, ∀ᶠ p in 𝓝 (y, 0), ψ (G.collar₂ p) = G'.collar₂ p)

/-- **Glued maps.** The map that the proofs glue from `φ` and `ψ` is the official one, under the
diffeomorphisms of the glued manifolds. -/
theorem diffeomorph_congrMap (p : G.Space) :
    diffeomorph G' (Canon.Manifold.CollarGluing.congrMap h₁ h₂ p) =
      CollarGluing.map (preservesCollars_iff.2 ⟨h₁, h₂⟩) (diffeomorph G p) := by
  rcases G.exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl

/-- **Glued diffeomorphisms.** The diffeomorphism that the proofs glue from `φ` and `ψ` is the
official one with the identity of the interface, under the diffeomorphisms of the glued
manifolds. -/
theorem congr_trans_diffeomorph :
    (Canon.Manifold.CollarGluing.congr h₁ h₂).trans (diffeomorph G') =
      (diffeomorph G).trans (CollarGluing.congr φ ψ (Diffeomorph.refl J Y ∞)
        (preservesCollars_iff.2 ⟨h₁, h₂⟩)) :=
  Diffeomorph.ext (diffeomorph_congrMap h₁ h₂)

end Published2.Links.CollarGluing
