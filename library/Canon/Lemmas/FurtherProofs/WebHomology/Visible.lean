/-
Webs with instanton homology modulo two.
-/
import Canon.InstantonFloer.Webs.SharpWeb
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OnPart
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TwistedPoint
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Slice
import Canon.Lemmas.FurtherProofs.WebHomology.Bifold
import Canon.Lemmas.FurtherProofs.WebHomology.HopfBall

/-!
# Webs with instanton homology modulo two

Let `K` be a web in a closed 3-manifold, and add a Hopf link in a ball off `K`.  The web is visible
if every orbifold with the angle `π` along this web has a bundle, the one of the Hopf link on the
ball, with instanton homology modulo two.

## Main definitions

* `FurtherProofs.WebHomology.IsMarked F φ`: bundles which are that of the Hopf link on the ball.
* `FurtherProofs.WebHomology.HasHomology F`: bundles with instanton homology modulo two.
* `FurtherProofs.WebHomology.IsVisible o K V`: visible webs.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold Orbifold.OrbifoldSpace TightWeb
open InstantonWeb (hopfLink)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space N]

/-- On the unit ball of the chart `φ` the bundle `F` is that of a Hopf link. -/
def IsMarked [OrbifoldSpace (𝓡 3) N] {T : MetricFrame (𝓡 3) N 3} (F : QuaternionBundle T)
    (φ : OpenPartialHomeomorph N Space) : Prop :=
  ∃ ψ, IsHopfMap (𝓡 3) ψ ∧ IsNearHopf φ ψ ∧ ∃ U, (F.onPart (unitPart φ)).IsHopfBy ψ U

/-- For some metric and perturbation the bundle `F` has instanton homology modulo two. -/
def HasHomology [OrbifoldSpace (𝓡 3) N] {T : MetricFrame (𝓡 3) N 3} (F : QuaternionBundle T) :
    Prop :=
  ∃ (Y : ModTwoSlice) (j : OpenPartialHomeomorph Y.datum.Slice N), j.source = univ ∧
    j.target = univ ∧ Y.datum.bundle.AgreesAlong F.toMetricBundle j ∧ ¬ Y.IsExact

variable [IsManifold (𝓡 3) ∞ N] (o : Manifold.Orientation (𝓡 3) N) (K V : Set N)

/-- With a Hopf link in the unit ball of the chart `φ`, the web `K` has homology: every orbifold of
the two has a bundle which is twisted along the web, that of the Hopf link on the ball, and has
instanton homology modulo two. -/
def IsVisibleAt (φ : OpenPartialHomeomorph N Space) : Prop :=
  ∀ [OrbifoldSpace (𝓡 3) N], IsBifold (K ∪ φ.symm '' hopfLink 1) V →
    ∃ (T : MetricFrame (𝓡 3) N 3) (F : QuaternionBundle T), T.IsOver o ∧
      (∀ x ∈ K \ V, F.toMetricBundle.IsTwistedAt x) ∧ IsMarked F φ ∧ HasHomology F

/-- The web `K` with the vertices `V` has homology, with a Hopf link in any ball. -/
def IsVisible : Prop :=
  ∀ φ : OpenPartialHomeomorph N Space, IsHopfBall o K φ → IsVisibleAt o K V φ

end FurtherProofs.WebHomology
