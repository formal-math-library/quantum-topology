/-
Bordisms with metrics and connections which are products on the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cobordism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Classes
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PerturbationTerm

/-!
# Product ends

The metric and the connection of a bordism are arbitrary.  Solutions are counted for metrics and
connections which are products on the ends.

## Main definitions

* `FurtherProofs.InstantonKnot.FloerSlice.datum`: the slice of an end.
* `FurtherProofs.InstantonKnot.FloerSlice.classEquiv`: its critical classes are the generators.
* `FurtherProofs.InstantonKnot.Bordism.Model X`: metrics and connections which are products on the
  ends of `X`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace FloerSlice

variable (N : FloerSlice)

theorem exists_term : letI := borel N.Space; haveI : BorelSpace N.Space := ⟨rfl⟩
    ∃ S : SliceTerm N.bundle, (S.IsSmoothTerm ∧
      ∀ K, AllAvoid N.data.perturbation K → DependsOn S.majorant.toFun Kᶜ) ∧
        Official.IsTermOf N.data.metric N.data.isOriented (fun i => (N.data.isPositive i).1)
          N.data.perturbation N.reference.spin N.reference.isConnection S :=
  letI := borel N.Space
  haveI : BorelSpace N.Space := ⟨rfl⟩
  Official.exists_isSmoothTerm _ _ _ _ _ _

/-- The manifold with its metric, its bundle and its perturbation as the slice of an end. -/
def datum : SliceDatum (𝓡 3) where
  Slice := N.Space
  frame := N.frame
  bundle := N.bundle
  term := N.exists_term.choose

theorem isSmoothTerm_term : N.datum.term.IsSmoothTerm := N.exists_term.choose_spec.1.1

/-- The majorant of the term does not depend on the values in a set which the solid tori avoid. -/
theorem dependsOn_majorant_term {K : Set N.Space}
    (hK : AllAvoid N.data.perturbation K) : DependsOn N.datum.term.majorant.toFun Kᶜ :=
  N.exists_term.choose_spec.1.2 K hK

/-- **The generators** are the classes of critical connections. -/
def classEquiv : N.datum.CriticalClass ≃ N.data.CriticalClass :=
  letI := borel N.Space
  haveI : BorelSpace N.Space := ⟨rfl⟩
  Official.classEquiv N.data.toWebData (fun i => (N.data.isPositive i).1) N.marked.isTransverseCurve
    N.reference N.exists_term.choose_spec.2

end FloerSlice

namespace Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}

/-- The slices of the ends. -/
def slice (N : ι → FloerSlice) (N' : κ → FloerSlice) (e : ι ⊕ κ) : SliceDatum (𝓡 3) :=
  (Sum.elim N N' e).datum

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
  exists_incoming (i : ι) : ∃ r, ∀ p : ℝ × (N i).Space, p.1 < -r →
    (ends.endAt (.inl i)).map p = X.incoming i p
  exists_outgoing (k : κ) : ∃ r, ∀ p : ℝ × (N' k).Space, r < p.1 →
    (ends.endAt (.inr k)).map p = X.outgoing k p

end Bordism

end FurtherProofs.InstantonKnot
