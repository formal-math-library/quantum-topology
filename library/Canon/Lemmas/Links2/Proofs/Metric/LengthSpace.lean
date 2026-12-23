import Canon.Lemmas.Geometry.Metric.HypConvex.CartanHadamard
import Canon.Published2.Metric.LengthSpace

/-!
# Length metrics

The proofs say that the distance of two points is approximated by the lengths of paths over the unit
interval.  This is the official notion of a length space.

## Main results

* `Published2.Links.Metric.isLengthMetric_iff`: both notions agree.
-/

open Set

namespace Published2.Links.Metric

/-- **Length metrics.** A distance is a length metric in the sense of the proofs exactly when it
makes the space an official length space. -/
theorem isLengthMetric_iff {X : Type*} [PseudoMetricSpace X] :
    HypConvex.IsLengthMetric X ↔ Published2.Metric.IsLengthSpace X := by
  constructor
  · refine fun h x y => le_antisymm (le_iInf fun γ => ?_)
      (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
    · have := eVariationOn.edist_le γ (mem_univ (0 : unitInterval)) (mem_univ 1)
      rwa [γ.source, γ.target] at this
    · obtain ⟨γ, hγ, h0, h1, h2⟩ := h x y ε hε
      refine iInf_le_of_le ⟨⟨_, hγ.domRestrict⟩, h0, h1⟩ ((eVariationOn.comp_le_of_monotoneOn γ _
        ((Subtype.mono_coe _).monotoneOn _) fun t _ => t.2).trans (h2.trans_eq ?_))
      rw [ENNReal.ofReal_add dist_nonneg ε.coe_nonneg, edist_dist, ENNReal.ofReal_coe_nnreal]
  · intro h p q ε hε
    obtain ⟨γ, hγ⟩ := iInf_lt_iff.1 ((h p q).symm.trans_lt
      (ENNReal.lt_add_right (edist_ne_top p q) (ENNReal.ofReal_pos.2 hε).ne'))
    refine ⟨γ.extend, γ.continuous_extend.continuousOn, γ.extend_zero, γ.extend_one,
      (eVariationOn.comp_le_of_monotoneOn γ (projIcc 0 1 zero_le_one)
        ((monotone_projIcc _).monotoneOn _) (mapsTo_univ _ _)).trans (hγ.le.trans_eq ?_)⟩
    rw [ENNReal.ofReal_add dist_nonneg hε.le, edist_dist]

end Published2.Links.Metric
