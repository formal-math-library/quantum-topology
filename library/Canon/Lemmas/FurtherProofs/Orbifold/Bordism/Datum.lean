/-
Bordisms over orbifolds with metrics and connections which are products on the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Basic

/-!
# Product ends over orbifolds

The metric and the connection of a bordism are arbitrary.  Solutions are counted for metrics and
connections which are products on the ends.

## Main definitions

* `FurtherProofs.Orbifold.Bordism.Model X`: metrics and connections which are products on the
  ends of `X`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold

namespace Bordism

open SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {ι κ : Type} {N : ι → 𝒮} {N' : κ → 𝒮}

instance (X : Bordism N N') : MeasurableSpace X.Space := borel _

instance (X : Bordism N N') : BorelSpace X.Space := ⟨rfl⟩

/-- The slices of the ends. -/
def slice (N : ι → 𝒮) (N' : κ → 𝒮) (e : ι ⊕ κ) : SliceDatum (𝓡 3) :=
  datum (Sum.elim N N' e)

/-- The signs of the times of the ends. -/
def endSign (ι κ : Type) : ι ⊕ κ → ℝ := Sum.elim (fun _ => -1) fun _ => 1

/-- A metric on the bordism `X` and a connection on its bundle which are products on the ends.  Far
out the ends are those of `X`. -/
structure Model (X : Bordism N N') where
  /-- The metric. -/
  frame : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) X.Space 4
  /-- The connection. -/
  bundle : QuaternionBundle frame
  agreesAlong : X.bundle.AgreesAlong bundle.toMetricBundle (.refl X.Space)
  /-- The ends. -/
  ends : bundle.Ends (slice N N') (endSign ι κ)
  exists_incoming (i : ι) : ∃ r, ∀ p : ℝ × (datum (N i)).Slice, p.1 < -r →
    (ends.endAt (.inl i)).map p = X.incoming i p
  exists_outgoing (k : κ) : ∃ r, ∀ p : ℝ × (datum (N' k)).Slice, r < p.1 →
    (ends.endAt (.inr k)).map p = X.outgoing k p

end Bordism

end FurtherProofs.Orbifold
