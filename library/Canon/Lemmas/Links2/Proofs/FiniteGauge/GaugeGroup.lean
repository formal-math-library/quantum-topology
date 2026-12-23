/-
The gauge group relative to a subset and its action on path transports: the version of the library's
lemmas and the official one.
-/
import Canon.Lemmas.FiniteGauge.GaugeAction
import Canon.Published2.FiniteGauge.GaugeGroup

/-!
# The relative gauge group

The gauge transformations of a space with values in a group that are `1` on a subset are the same
group in the lemmas on finite gauge theory and officially, and they act in the same way on the path
transports.

## Main results

* `Published2.Links.FiniteGauge.gaugeSubgroup_eq`: the groups agree.
* `Published2.Links.FiniteGauge.gaugeMulAction_smul`: the actions agree.
-/

namespace Published2.Links.FiniteGauge

open _root_.FiniteGauge
open Published2.FiniteGauge (gaugeAction relativeGaugeGroup)

variable {G : Type*} [Group G]

/-- **The gauge groups agree**: the gauge transformations that are `1` on a subset `B` form the
official relative gauge group, for every group and every subset. -/
theorem gaugeSubgroup_eq {X : Type} (B : Set X) : gaugeSubgroup G B = relativeGaugeGroup G B :=
  Subgroup.ext fun _ => Iff.rfl

/-- **The actions agree**: on a set of path transports which it preserves, an element of the gauge
group acts as the same function does officially. -/
theorem gaugeMulAction_smul {X : Type} [TopologicalSpace X] (B : Set X)
    (C : Set (PathTransport X G)) (hC : ∀ ρ ∈ C, ∀ k : X → G, (∀ x ∈ B, k x = 1) → ρ.gauge k ∈ C)
    (k : gaugeSubgroup G B) (ρ : C) :
    (gaugeMulAction B C hC).smul k ρ = (gaugeAction B C hC).smul ⟨k.1, k.2⟩ ρ :=
  rfl

end Published2.Links.FiniteGauge
