/-
The flow space of the integers.
-/
import Canon.Lemmas.FurtherNotions.FlowSpace.IntegerLines
import Canon.FurtherNotions.AnosovFlow.FlowSpace

/-!
# The flow space of the integers

Two lines with opposite flows are a flow space of the integers, which act on both by translations.

## Main definitions

* `FurtherNotions.IntegerLines.flowSpace`: the flow space of the integers.
-/

namespace FurtherNotions.IntegerLines

/-- The flow space of the integers: two lines with opposite flows. -/
noncomputable def flowSpace : FlowSpace.{0, 0} gens where
  finite := Set.finite_singleton gen
  closure_eq_top := closure_gens
  Point := Lines (Metric.sphere (0 : ℤ) 1)
  exists_fourPoint := exists_fourPoint
  exists_dist_smul_le u := ⟨1, 0, fun n => by simp [dist_smul_eq]⟩
  flow := lineFlow (↑) continuous_subtype_val
  flow_smul t g u := Prod.ext rfl (add_assoc _ _ _)
  reverse := lineMap changeSign
  reverse_reverse u := Prod.ext (neg_neg u.1) rfl
  reverse_smul g u := rfl
  reverse_flow := lineMap_lineFlow fun k => rfl
  ends := lineEnds (↑)
  isQuotientMap_ends :=
    isQuotientMap_lineEnds continuous_subtype_val ⟨⟨1, by simp⟩, rfl⟩ ⟨⟨-1, by simp⟩, rfl⟩
  ends_eq_ends_iff u v := by rw [lineEnds_eq_iff sign_eq, Subtype.coe_inj, fst_eq_fst_iff]
  ends_smul g u := Prod.ext (smul_eq_self g _).symm (smul_eq_self g _).symm
  isQuasiIsometricEmbedding_flow := isQuasiIsometricEmbedding_lineFlow sign_eq
  exists_dist_le_of_nonneg := exists_dist_le_of_nonneg sign_eq
  exists_dist_le_of_nonpos := exists_dist_le_of_nonpos sign_eq

end FurtherNotions.IntegerLines
