/-
Vector fields on the handlebodies at the sides of the triangle.
-/
import Canon.Lemmas.Manifold3.OpenHandlebody

/-!
# Fields at the sides of the triangle

The four-manifold of a Heegaard triple contains the product of the interval and the first
handlebody, and the two other handlebodies at its ends.  We consider vector fields of the three
handlebodies that agree on their common boundary surface.

## Main definitions

* `FloerAnalysis.TripleManifold.SideFields V`: vector fields of the three handlebodies.
* `FloerAnalysis.TripleManifold.IsSideFamily k φ`: a continuous family of such fields without zeros.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.TripleManifold

/-- Vector fields of three manifolds: of the first one for all times, and of the two others. -/
structure SideFields (V : Fin 3 → Type) [∀ i, TopologicalSpace (V i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (V i)] where
  /-- The fields of the first manifold. -/
  fst : unitInterval → ∀ y : V 0, TangentSpace (𝓡 3) y
  /-- The field of the second manifold. -/
  snd : ∀ y : V 1, TangentSpace (𝓡 3) y
  /-- The field of the third manifold. -/
  trd : ∀ y : V 2, TangentSpace (𝓡 3) y

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {V : Fin 3 → Type}
  [∀ i, TopologicalSpace (V i)] [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (V i)]
  [∀ i, IsManifold (𝓡 3) ∞ (V i)]

/-- A continuous family of fields on the parts of three open handlebodies at the times up to zero.
They have no zeros, and at the common boundary surface the fields of the second and the third
handlebody are those of the first one at the first and the last time, where the time of a handlebody
runs against that of the first one. -/
structure IsSideFamily (k : ∀ i, S × ℝ → V i) (φ : unitInterval → SideFields V) : Prop where
  /-- The fields of the first handlebody are continuous. -/
  continuousOn_fst : ContinuousOn (fun q : (unitInterval × unitInterval) × V 0 =>
    (⟨q.2, (φ q.1.1).fst q.1.2 q.2⟩ : TangentBundle (𝓡 3) (V 0)))
    (univ ×ˢ (k 0 '' (univ ×ˢ Ioi 0))ᶜ)
  /-- Those of the second handlebody are continuous. -/
  continuousOn_snd : ContinuousOn (fun q : unitInterval × V 1 =>
    (⟨q.2, (φ q.1).snd q.2⟩ : TangentBundle (𝓡 3) (V 1))) (univ ×ˢ (k 1 '' (univ ×ˢ Ioi 0))ᶜ)
  /-- Those of the third handlebody are continuous. -/
  continuousOn_trd : ContinuousOn (fun q : unitInterval × V 2 =>
    (⟨q.2, (φ q.1).trd q.2⟩ : TangentBundle (𝓡 3) (V 2))) (univ ×ˢ (k 2 '' (univ ×ˢ Ioi 0))ᶜ)
  /-- The fields of the first handlebody have no zeros. -/
  fst_ne_zero : ∀ s t, ∀ y ∈ (k 0 '' (univ ×ˢ Ioi 0))ᶜ, (φ s).fst t y ≠ 0
  /-- Those of the second handlebody have no zeros. -/
  snd_ne_zero : ∀ s, ∀ y ∈ (k 1 '' (univ ×ˢ Ioi 0))ᶜ, (φ s).snd y ≠ 0
  /-- Those of the third handlebody have no zeros. -/
  trd_ne_zero : ∀ s, ∀ y ∈ (k 2 '' (univ ×ˢ Ioi 0))ᶜ, (φ s).trd y ≠ 0
  /-- The fields of the first two handlebodies agree. -/
  exists_snd : ∀ s p, ∃ (Z : TangentSpace 𝓘(ℝ, ℂ) p) (α : ℝ), (φ s).fst 0 (k 0 (p, 0)) =
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (k 0) (p, 0) (Z, α) ∧
    (φ s).snd (k 1 (p, 0)) = mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (k 1) (p, 0) (Z, -α)
  /-- Those of the first and the third handlebody agree. -/
  exists_trd : ∀ s p, ∃ (Z : TangentSpace 𝓘(ℝ, ℂ) p) (α : ℝ), (φ s).fst 1 (k 0 (p, 0)) =
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (k 0) (p, 0) (Z, α) ∧
    (φ s).trd (k 2 (p, 0)) = mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (k 2) (p, 0) (Z, -α)

end FloerAnalysis.TripleManifold
