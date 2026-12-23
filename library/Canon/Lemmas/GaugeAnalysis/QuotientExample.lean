/-
The unperturbed functional of real projective three-space.
-/
import Canon.Lemmas.GaugeAnalysis.FiniteGroupNondegenerate
import Canon.Lemmas.GaugeAnalysis.QuotientFlat
import Canon.Lemmas.Manifold3.ProjectiveSpace

/-!
# Real projective three-space as a non-example

On the orbit space of `{1, -1}` the trivial connection is a non-degenerate critical point of the
unperturbed functional, the fundamental group being finite, but the flat connection `(i, j, k)` is
reducible and no gauge image of it.

## Main results

* `GaugeAnalysis.exists_projectiveSpace_reducible`: the example.
-/

open scoped Manifold ContDiff Quaternion
open Set Metric Manifold3 InstantonFloer.Closed

noncomputable section

namespace GaugeAnalysis

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- **Real projective three-space**: for some positive frame and family the trivial connection is
a non-degenerate critical point of the unperturbed functional, and another reducible critical
connection is no gauge image of it. -/
theorem exists_projectiveSpace_reducible
    [MeasurableSpace (SphereQuotient Quaternion.signSubgroup)]
    [BorelSpace (SphereQuotient Quaternion.signSubgroup)] :
    ∃ (e : OrientedFrame (SphereQuotient.orientation Quaternion.signSubgroup))
      (P : PerturbationFamily e), 0 ∈ criticalSet P P.zero ∧ IsNondegenerate P P.zero 0 ∧
        (∃ A ∈ criticalSet P P.zero, ¬ IsIrreducible e A ∧
          ¬ ∃ g ∈ gaugeGroup (SphereQuotient Quaternion.signSubgroup),
            A = gaugeTransform e g 0) ∧
          ¬ HasOnlyTrivialReducible P P.zero := by
  have := SphereQuotient.finite_fundamentalGroup Quaternion.signSubgroup (SphereQuotient.mk _ 1)
  obtain ⟨e, he⟩ := exists_orientedFrame_sphereQuotient Quaternion.signSubgroup
  have hne : Quaternion.signSubgroup ≠ ⊥ := fun h =>
    Quaternion.neg_one_ne_one_sphere
      ((Subgroup.eq_bot_iff_forall _).1 h _ (Quaternion.mem_signSubgroup_iff.2 (Or.inr rfl)))
  refine ⟨e, loopFreeFamily e, zero_mem_criticalSet_zero _,
    isNondegenerate_zero_of_finite (x₀ := SphereQuotient.mk _ 1) _ (zero_mem_criticalSet_zero _),
    ⟨_, unitForm_mem_criticalSet_zero he _, ?_,
      not_exists_gaugeTransform_zero_eq_unitForm he hne⟩,
    not_hasOnlyTrivialReducible_of_commutative he _ hne fun a ha b hb => ?_⟩
  · rw [isIrreducible_unitForm_iff he]
    rintro ⟨a, ⟨m, rfl⟩, b, ⟨n, rfl⟩, hab⟩
    exact hab ((Commute.refl _).zpow_zpow m n).eq
  · obtain ⟨m, rfl⟩ := ha
    obtain ⟨n, rfl⟩ := hb
    exact ((Commute.refl _).zpow_zpow m n).eq

end GaugeAnalysis

end
