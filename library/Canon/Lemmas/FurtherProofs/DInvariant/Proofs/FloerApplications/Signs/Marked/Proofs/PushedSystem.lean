import Canon.Lemmas.FloerAnalysis.CONT.Family.Matching
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Order.CompletePartialOrder

/-!
# Systems carried to an image diagram

Let `h` be an orientation preserving diffeomorphism of the surface of a marked diagram and `Φ` a
diffeomorphism of the symmetric products that is entrywise `h` on the two tori and homotopic to
it on Whitney discs.  Then `Φ` matches the classes that meet neither kind of points, and a system
of orientations for tamed paths gives one for the paths on the image whose pullbacks are tamed,
with the same signed counts.

## Main results
-/

open scoped Manifold ContDiff Topology

open Set Function HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.SymFamily

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Signs

variable {D : PointedDiagram} {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]
  [Nonempty T] {h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T}
  {Φ : SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace T D.d}

/-- A diffeomorphism that is entrywise `h` on a torus carries it to the torus of the images. -/
theorem image_torus_of_entrywise {c : Fin D.d → Circle → D.Surface}
    (hc : ∀ s ∈ torus (range ∘ c), Φ s = symmetricHomeomorph h s) :
    Φ '' torus (range ∘ c) = torus (range ∘ fun i => h ∘ c i) := by
  refine (image_congr fun s hs => hc s hs).trans (subset_antisymm ?_ fun s hs => ?_)
  · exact (D.mapsTo_push h c).image_subset
  · exact ⟨_, D.mapsTo_push_symm h c hs, (symmetricHomeomorph h).apply_symm_apply s⟩

end FurtherProofs.DInvariant.FarFloer.Signs

end
