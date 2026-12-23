/-
The diagram of a knot from a side flow of its exterior in the sphere.
-/
import Canon.Bridge.Proofs.Manifold.SphereOrientation
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Closing.Diagram
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Closing.Filling
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.Closing.Domains

/-!
# From a side flow of the exterior to a diagram of the knot

A side flow on the outside of a tube of a knot, the sutures two meridians, has a completion which
carries the knot, and the middle surface of this completion has a reading: a doubly pointed
diagram of the knot with data for holomorphic discs.  An isolated state of the side flow is read
as a generator that no positive class of Maslov index one off the basepoints leaves or enters.

## Main results

* `Canon.Sutured.exists_filledFlow_reading`: in a connected manifold.
* `Canon.Sutured.exists_isolated_generator`: with an isolated state, the generator.
* `Canon.Sutured.ofOther_sphere`: in the sphere the orientation is the standard one.
-/

noncomputable section

open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.Canon.Sutured

open _root_.Canon _root_.Canon.Sutured
open FurtherProofs.RationalSurgery
open Set _root_.FloerAnalysis HeegaardFloer

/-- A side flow with a saddle on the outside of a tube gives a completed flow and a reading of it,
a diagram of the knot with data for holomorphic discs. -/
theorem exists_filledFlow_reading {M : ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    {K : Knot.Link (𝓡 3) M.carrier 1} {T : Knot.Tube K} {r : ℝ} {h s : M.carrier → ℝ}
    (he : IsExteriorSide T r h s)
    (F : SideFlow (Manifold.Orientation.ofOther M.orientation) h s) (hsize : 0 < F.size) :
    ∃ (G : FilledFlow K F) (D : PointedDiagram) (z : Fin D.k → D.Surface), D.k = 1 ∧
      D.IsKnotDiagramOf (Manifold.Orientation.ofOther M.orientation) z K ∧
      Nonempty (G.Reading D z) ∧ Nonempty (AnalyticData D) := by
  obtain ⟨G⟩ := nonempty_filledFlow he F
  obtain ⟨D, z, hK, ⟨R⟩, hA⟩ := G.exists_reading he.contMDiff_height.continuous hsize
  exact ⟨G, D, z, R.k_eq, hK, ⟨R⟩, hA⟩

/-- An isolated state of a side flow with a saddle on the outside of a tube gives a diagram of the
knot with data for holomorphic discs and a generator, the points of the state on the middle
surface, without positive classes of Maslov index one off the two basepoints from it or to it. -/
theorem exists_isolated_generator {M : ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    {K : Knot.Link (𝓡 3) M.carrier 1} {T : Knot.Tube K} {r : ℝ} {h s : M.carrier → ℝ}
    (he : IsExteriorSide T r h s)
    (F : SideFlow (Manifold.Orientation.ofOther M.orientation) h s) (hsize : 0 < F.size)
    {x : Set M.carrier} (hx : F.IsIsolated x) :
    ∃ (G : FilledFlow K F) (D : PointedDiagram) (z : Fin D.k → D.Surface) (R : G.Reading D z)
      (x₀ : D.Generator), D.k = 1 ∧
      D.IsKnotDiagramOf (Manifold.Orientation.ofOther M.orientation) z K ∧
      Nonempty (AnalyticData D) ∧
      (∀ (y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (x₀ : SymmetricProductSpace D.Surface D.d) y)
        (f : D.Surface → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
        FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
        (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) →
        (∀ m, f (D.w m) = 0) → ¬ ∀ m, f (z m) = 0) ∧
      (∀ (y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (y : SymmetricProductSpace D.Surface D.d) x₀)
        (f : D.Surface → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
        FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
        (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) →
        (∀ m, f (D.w m) = 0) → ¬ ∀ m, f (z m) = 0) ∧
      ∀ p, p ∈ SymmetricProductSpace.points x₀.1 ↔ G.middle.collar (R.foot p, 0) ∈ x := by
  obtain ⟨G, D, z, hk, hK, ⟨R⟩, hA⟩ := exists_filledFlow_reading he F hsize
  obtain ⟨x₀, hout, hin, hpts⟩ := R.exists_generator_of_isolated he hx
  exact ⟨G, D, z, R, x₀, hk, hK, hA, hout, hin, hpts⟩

/-- The orientation of the sphere read back from the other part of the library is the standard one. -/
theorem ofOther_sphere : Manifold.Orientation.ofOther (ManifoldOrientation.sphere 3) =
    Manifold.sphereOrientation 3 := by
  rw [← Manifold.toOther_sphereOrientation, Manifold.Orientation.ofOther_toOther]

end FurtherProofs.RationalSurgery.Canon.Sutured

end
