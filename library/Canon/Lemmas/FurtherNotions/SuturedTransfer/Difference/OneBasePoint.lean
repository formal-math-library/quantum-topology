/-
Differences of systems of orientations of a balanced diagram.
-/
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Difference.BasePoint
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Joined.Classes

/-!
# Systems of orientations and `Spin^c` structures

On a balanced diagram with a connected surface and two or more circles in each family, classes of
disks join the generators of one `Spin^c` structure.  So two systems of orientations have a
difference, and they are equivalent as soon as it vanishes on the periodic classes at one base point
of each structure.

## Main results

* `FurtherNotions.SuturedTransfer.areEquivalentOrientations_iff_of_basePoints`: equivalence.
* `FurtherNotions.SuturedTransfer.exists_isDifference_of_connected`: existence of the difference.
-/

open scoped Manifold ContDiff
open Set Sutured HeegaardFloer FloerAnalysis.Orientation
open SurfaceFloerData (IsDifference)

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [ConnectedSpace D.Surface]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}

/-- **One base point of each structure.**  Let the set `B` contain a generator of each `Spin^c`
structure that has generators.  Two systems of orientations are equivalent exactly when they orient
the linearised operators over the periodic classes at the generators in `B` alike. -/
theorem areEquivalentOrientations_iff_of_basePoints (hd : 2 ≤ D.size) {B : Set D.Generator}
    (hB : ∀ x S, D.IsGeneratorSpinc x S → ∃ b ∈ B, D.IsGeneratorSpinc b S)
    {or or' : T.Orientations} :
    T.AreEquivalentOrientations or or' ↔ ∀ b ∈ B, ∀ φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) b.1 b.1, HasSignRatio or or' φ 1 :=
  areEquivalentOrientations_iff_of_joined (by omega) fun x =>
    let ⟨S, hS, _⟩ := D.existsUnique_isGeneratorSpinc x
    let ⟨b, hb, hbS⟩ := hB x S hS
    ⟨b, hb, nonempty_whitneyClass_of_isGeneratorSpinc hd hbS hS⟩

/-- **Two systems of orientations have a difference.** -/
theorem exists_isDifference_of_connected (hd : 2 ≤ D.size) (or or' : T.Orientations) :
    ∃ δ : γ.Spinc → C(OnePoint ((𝓡∂ 3).interior M), Circle) →* ℤˣ, IsDifference or or' δ :=
  exists_isDifference_of_joined (by omega) (fun x _ hP => exists_loop_of_isPeriodicDomain hd x hP)
    (fun _ _ _ hx hy => nonempty_whitneyClass_of_isGeneratorSpinc hd hx hy) or or'

end FurtherNotions.SuturedTransfer

end
