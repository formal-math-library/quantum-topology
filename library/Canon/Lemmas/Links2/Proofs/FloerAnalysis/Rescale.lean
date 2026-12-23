/-
Coherent orientations changed by signs at the generators: the notion of the proofs and the official
one.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Coherent
import Canon.Published2.OrientationSystem

/-!
# Rescaling a coherent system of orientations

The proofs change a coherent system of orientations by signs of the generators with
`FloerAnalysis.Orientation.changeAtGenerators`.  This is the official
`Published2.OrientationSystem.rescale`.

## Main results

* `Published2.Links.OrientationRescale.changeAtGenerators_eq_rescale`: the two systems are equal.
-/

open HeegaardFloer
open scoped Manifold ContDiff

namespace Published2.Links.OrientationRescale

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X}

/-- **Rescaled orientations.**  For every coherent system of orientations and every choice of a sign
at each intersection point, the system changed by the signs in the proofs is the official rescaled
system. -/
theorem changeAtGenerators_eq_rescale (o : CoherentOrientation 𝒥 Tα Tβ)
    (σ : ↥(Tα ∩ Tβ) → ℤˣ) :
    FloerAnalysis.Orientation.changeAtGenerators o σ =
      OrientationSystem.rescale σ o := by
  simp only [FloerAnalysis.Orientation.changeAtGenerators, OrientationSystem.rescale,
    Units.val_mul]

end Published2.Links.OrientationRescale
