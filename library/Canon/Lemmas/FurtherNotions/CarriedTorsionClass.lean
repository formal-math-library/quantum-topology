/-
Diffeomorphisms keep torsion of the first Chern class.
-/
import Canon.HeegaardFloer.TorsionStructure
import Canon.Lemmas.HeegaardFloer.ChernPairingPushforward

/-!
# Torsion of the first Chern class under diffeomorphisms

An orientation preserving diffeomorphism carries frames, fields and angular forms, and with them the
pairings of half the first Chern class.

## Main results

* `FurtherNotions.hasTorsionChernClass_of_isCarriedBy`: structures carried to torsion ones are torsion.
-/

open scoped Manifold ContDiff
open Set FloerAnalysis

namespace FurtherNotions

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {Y' : Type}
  [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'}
  {s : Manifold.VectorFieldClass (𝓡 3) Y} {s' : Manifold.VectorFieldClass (𝓡 3) Y'}

/-- **A structure that is carried to one with torsion first Chern class** by an orientation
preserving diffeomorphism has torsion first Chern class. -/
theorem hasTorsionChernClass_of_isCarriedBy (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ)
    (hs : IsCarriedBy Φ s s') (h : HasTorsionChernClass o' s') : HasTorsionChernClass o s := by
  intro e he u hu θ ho hus hsm hθ hθ1
  have hsm' : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, Manifold.pushField (𝓡 3) (𝓡 3) Φ u y⟩ : TangentBundle (𝓡 3) Y')) := by
    have h' := Manifold.contMDiffOn_pushField Φ.injective Φ.isLocalDiffeomorph isOpen_univ
      hsm.contMDiffOn
    rw [image_univ, Φ.surjective.range_eq] at h'
    exact contMDiffOn_univ.1 h'
  have he' := Manifold.isLocalFrameOn_pushFrame Φ he
  rw [← SeibergWitten.degree_pushforward Φ hΦ he he' (pushField_diffeomorph_apply Φ u) hsm hu.2.1
    hsm' (isRelativeVectorField_pushField Φ hu).2.1 hθ hθ1]
  exact h _ he' _ (isRelativeVectorField_pushField Φ hu) _
    (fun y => Manifold.orientation_pushFrame finrank_euclideanSpace_fin finrank_euclideanSpace_fin
      Φ hΦ he he' ho y)
    (mk_pushField_eq_of_isCarriedBy Φ hs hu hus) hsm' (hθ.comp Φ.symm.contMDiff) fun _ => hθ1 _

end FurtherNotions
