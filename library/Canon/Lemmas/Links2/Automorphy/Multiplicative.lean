import Mathlib.MeasureTheory.Group.Action

/-!
# Additive groups that act on a measure space, written multiplicatively

An additive group, such as the translations of the line by integers, is a group in multiplicative
notation through `Multiplicative`.  It stays countable, acts by measurable maps and preserves the
measure.  A group with one element preserves every measure.
-/

open MeasureTheory

namespace Published2.Links.Automorphy

instance countable_multiplicative {G : Type*} [Countable G] : Countable (Multiplicative G) :=
  ‹Countable G›

variable {G D : Type*} [MeasurableSpace D]

instance measurableConstSMul_multiplicative [VAdd G D] [MeasurableConstVAdd G D] :
    MeasurableConstSMul (Multiplicative G) D :=
  ⟨fun g => measurable_const_vadd g.toAdd⟩

instance smulInvariantMeasure_multiplicative [VAdd G D] {μ : Measure D}
    [VAddInvariantMeasure G D μ] : SMulInvariantMeasure (Multiplicative G) D μ :=
  ⟨fun g _ hs => VAddInvariantMeasure.measure_preimage_vadd g.toAdd hs⟩

variable [Monoid G] [Subsingleton G] [MulAction G D]

/-- A group with one element acts by a measurable map. -/
theorem measurableConstSMul_of_subsingleton : MeasurableConstSMul G D :=
  ⟨fun g => by simpa only [Subsingleton.elim g 1, one_smul] using measurable_id'⟩

/-- A group with one element preserves every measure. -/
theorem smulInvariantMeasure_of_subsingleton (μ : Measure D) : SMulInvariantMeasure G D μ :=
  ⟨fun g s _ => by simp only [Subsingleton.elim g 1, one_smul, Set.preimage_id']⟩

end Published2.Links.Automorphy
