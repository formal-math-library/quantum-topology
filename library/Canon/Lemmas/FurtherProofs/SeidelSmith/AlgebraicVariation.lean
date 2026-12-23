import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Algebraic functions have bounded variation

A bounded continuous function on an interval whose graph satisfies a polynomial equation takes all
but finitely many values at most `d` times, for some `d`.  Its variation is therefore at most `d`
times the length of an interval that contains its values.

## Main result

* `FurtherProofs.SeidelSmith.boundedVariationOn_of_eval_eq_zero`
-/

open Set Polynomial MeasureTheory
open scoped ENNReal

namespace FurtherProofs.SeidelSmith

/-- A continuous function on an interval that takes almost every value at most `d` times has
variation at most `d` times the measure of a set that contains its values. -/
theorem eVariationOn_le_of_encard_le {f : ℝ → ℝ} {s t : Set ℝ} (hs : s.OrdConnected)
    (hf : ContinuousOn f s) (ht : MeasurableSet t) (hst : MapsTo f s t) {d : ℕ}
    (h : ∀ᵐ c, (s ∩ f ⁻¹' {c}).encard ≤ d) : eVariationOn f s ≤ d * volume t := by
  classical
  refine iSup_le fun ⟨n, u, hu, hus⟩ => ?_
  set I : ℕ → Set ℝ := fun i => uIoo (f (u i)) (f (u (i + 1)))
  have hm : ∀ i, MeasurableSet (I i) := fun i => measurableSet_Ioo
  have hI : ∀ c i, c ∈ I i → ∃ x ∈ Ioo (u i) (u (i + 1)), f x = c := fun c i hc => by
    have hcont := hf.mono (hs.out (hus i) (hus (i + 1)))
    rcases le_total (f (u i)) (f (u (i + 1))) with h | h
    · exact intermediate_value_Ioo (hu i.le_succ) hcont (uIoo_of_le h ▸ hc)
    · exact intermediate_value_Ioo' (hu i.le_succ) hcont (uIoo_of_ge h ▸ hc)
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
      = ∑ i ∈ Finset.range n, volume (I i) :=
        Finset.sum_congr rfl fun i _ => by rw [Real.volume_uIoo, edist_dist, Real.dist_eq]
    _ = ∫⁻ c, ∑ i ∈ Finset.range n, (I i).indicator 1 c := by
        rw [lintegral_finsetSum _ fun i _ => measurable_one.indicator (hm i)]
        exact Finset.sum_congr rfl fun i _ => (lintegral_indicator_one (hm i)).symm
    _ ≤ ∫⁻ c, t.indicator (fun _ => (d : ℝ≥0∞)) c := by
        refine lintegral_mono_ae (h.mono fun c hc => ?_)
        choose! x hx hfx using hI c
        have hxs : ∀ i, c ∈ I i → x i ∈ s := fun i hi =>
          hs.out (hus i) (hus (i + 1)) (Ioo_subset_Icc_self (hx i hi))
        have hinj : StrictMonoOn x {i | c ∈ I i} := fun i hi j hj hij =>
          ((hx i hi).2.trans_le (hu hij)).trans (hx j hj).1
        simp only [indicator_apply, Pi.one_apply, Finset.sum_boole]
        split_ifs with hct
        · have hsub : ∀ i ∈ ((Finset.range n).filter (c ∈ I ·) : Set ℕ), c ∈ I i :=
            fun i hi => (Finset.mem_filter.1 hi).2
          refine Nat.cast_le.2 (Nat.cast_le (α := ℕ∞) |>.1 ?_)
          rw [← encard_coe_eq_coe_finsetCard, ← (hinj.injOn.mono hsub).encard_image]
          refine (encard_le_encard ?_).trans hc
          rintro _ ⟨i, hi, rfl⟩
          exact ⟨hxs i (hsub i hi), hfx i (hsub i hi)⟩
        · rw [Finset.filter_false_of_mem fun i _ hi => hct (hfx i hi ▸ hst (hxs i hi))]
          simp
    _ = d * volume t := lintegral_indicator_const ht _

/-- A bounded continuous function that satisfies a polynomial equation has bounded variation. -/
theorem boundedVariationOn_of_eval_eq_zero {f : ℝ → ℝ} {s : Set ℝ} (hs : s.OrdConnected)
    (hf : ContinuousOn f s) (hb : Bornology.IsBounded (f '' s)) {q : ℝ[X][X]} (hq : q ≠ 0)
    (h : ∀ r ∈ s, (q.eval (C (f r))).eval r = 0) : BoundedVariationOn f s := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    measure_closedBall_lt_top.ne) (eVariationOn_le_of_encard_le hs hf measurableSet_closedBall
      (mapsTo_iff_image_subset.2 hR) (d := q.support.sup fun i => (q.coeff i).natDegree) ?_)
  have hfin : {c : ℝ | q.eval (C c) = 0}.Finite :=
    (finite_setOfPred_isRoot hq).preimage C_injective.injOn
  filter_upwards [hfin.countable.ae_notMem volume] with c hc
  have hdeg : (q.eval (C c)).natDegree ≤ q.support.sup fun i => (q.coeff i).natDegree := by
    simp only [eval_eq_sum, ← C_pow]
    exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (natDegree_mul_C_le _ _).trans (Finset.le_sup (f := fun i => (q.coeff i).natDegree) hi)
  calc (s ∩ f ⁻¹' {c}).encard ≤ ((q.eval (C c)).roots.toFinset : Set ℝ).encard := by
        refine encard_le_encard fun r hr => ?_
        have := h r hr.1
        rw [show f r = c from hr.2] at this
        simpa [hc] using this
    _ ≤ _ := by
        rw [encard_coe_eq_coe_finsetCard]
        exact Nat.cast_le.2 ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hdeg))

end FurtherProofs.SeidelSmith
