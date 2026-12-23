/-
Two conditions on means over disjoint parts of the strip, taken together.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Continuity
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Members
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Topology.UrysohnsLemma

/-!
# Conditions on means over disjoint parts

Conditions on the mean over one part of the strip and conditions on the mean over a disjoint part,
whose submersions have the same number of coordinates, are together conditions on one mean.

## Main results

* `SeidelSmith.MeanCondition.exists_append`: the conditions taken together.
-/

open Set Filter Metric MeasureTheory FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith.MeanCondition

variable {d k l : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- **Conditions over disjoint parts** of the strip, taken together. -/
theorem exists_append {h : MeanCondition d X k} {g : MeanCondition d X l} (hc : h.card = g.card)
    (hd : Disjoint h.support g.support) : ∃ a : MeanCondition d X (k + l), a.card = h.card ∧
      a.support = h.support ∪ g.support ∧ ∀ u : C(closedBall (0 : ℂ) 1, X),
        h.IsDefinedAt (stripForm u) → g.IsDefinedAt (stripForm u) → a.IsDefinedAt (stripForm u) ∧
          a.value (stripForm u) = Fin.append (h.value (stripForm u)) (g.value (stripForm u)) := by
  obtain ⟨n, S, μ, s, F, c, hS, hSI, hμ, hμS, hs, hF, hFs, hcc⟩ := h
  obtain ⟨m, S', μ', s', F', c', hS', hSI', hμ', hμS', hs', hF', hFs', hcc'⟩ := g
  obtain rfl : n = m := hc
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_continuous_zero_one_of_isClosed hS'.isClosed hS.isClosed
    (Disjoint.symm hd)
  have hχ : Continuous χ := χ.continuous
  have hU : IsOpen {p : (ℝ × ℝ) × X | 1 / 2 < χ p.1} :=
    isOpen_lt continuous_const (hχ.comp continuous_fst)
  have hU' : IsOpen {p : (ℝ × ℝ) × X | χ p.1 < 1 / 2} :=
    isOpen_lt (hχ.comp continuous_fst) continuous_const
  let G : (ℝ × ℝ) × X → Fin n → ℝ := fun p => if 1 / 2 < χ p.1 then F p else F' p
  have hG : ∀ p : (ℝ × ℝ) × X, 1 / 2 < χ p.1 → G p = F p := fun p hp => if_pos hp
  have hG' : ∀ p : (ℝ × ℝ) × X, χ p.1 < 1 / 2 → G p = F' p := fun p hp => if_neg hp.not_gt
  let a : MeanCondition d X (k + l) :=
    { card := n
      support := S ∪ S'
      weight := μ + μ'
      source := {p | 1 / 2 < χ p.1} ∩ s ∪ {p | χ p.1 < 1 / 2} ∩ s'
      toFun := G
      coeff := fun q => .pi fun i => Fin.addCases (fun i => χ q • (.comp (.proj i) (c q)))
        (fun i => (1 - χ q) • (.comp (.proj i) (c' q))) i
      isCompact_support := hS.union hS'
      support_subset := union_subset hSI hSI'
      weight_univ_lt_top := by simpa using ⟨hμ, hμ'⟩
      weight_compl_support := by
        rw [Measure.add_apply, add_eq_zero]
        exact ⟨measure_mono_null (compl_subset_compl.2 subset_union_left) hμS,
          measure_mono_null (compl_subset_compl.2 subset_union_right) hμS'⟩
      isOpen_source := (hU.inter hs).union (hU'.inter hs')
      contMDiffOn_toFun := by
        rintro p (hp | hp)
        · exact ((hF.contMDiffAt (hs.mem_nhds hp.2)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (hU.mem_nhds hp.1) hG)).contMDiffWithinAt
        · exact ((hF'.contMDiffAt (hs'.mem_nhds hp.2)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (hU'.mem_nhds hp.1) hG')).contMDiffWithinAt
      surjective_mfderiv := by
        rintro p (hp | hp)
        · rw [show (fun x => G (p.1, x)) = fun x => F (p.1, x) from funext fun x => hG _ hp.1]
          exact hFs p hp.2
        · rw [show (fun x => G (p.1, x)) = fun x => F' (p.1, x) from funext fun x => hG' _ hp.1]
          exact hFs' p hp.2
      continuous_coeff := continuous_clm_apply.2 fun y => continuous_pi fun i => by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · simp only [ContinuousLinearMap.coe_pi', Fin.addCases_left]
          exact hχ.smul ((continuous_apply i).comp (hcc.clm_apply continuous_const))
        · simp only [ContinuousLinearMap.coe_pi', Fin.addCases_right]
          exact (continuous_const.sub hχ).smul
            ((continuous_apply i).comp (hcc'.clm_apply continuous_const)) }
  have hχS : ∀ q ∈ S, χ q = 1 := fun q hq => hχ1 hq
  have hχS' : ∀ q ∈ S', χ q = 0 := fun q hq => hχ0 hq
  have hS1 : ∀ q ∈ S, 1 / 2 < χ q := fun q hq => by rw [hχS q hq]; norm_num
  have hS1' : ∀ q ∈ S', χ q < 1 / 2 := fun q hq => by rw [hχS' q hq]; norm_num
  have hmS : ∀ᵐ q ∂μ, q ∈ S := hμS
  have hmS' : ∀ᵐ q ∂μ', q ∈ S' := hμS'
  refine ⟨a, rfl, rfl, fun u hu hu' => ?_⟩
  have hdef : a.IsDefinedAt (stripForm u) := by
    rintro q (hq | hq)
    · exact Or.inl ⟨hS1 q hq, hu q hq⟩
    · exact Or.inr ⟨hS1' q hq, hu' q hq⟩
  have hint := integrable_value hdef
  have hi := hint.left_of_add_measure
  have hi' := hint.right_of_add_measure
  have h1 := integrable_value hu
  have h2 := integrable_value hu'
  refine ⟨hdef, (integral_add_measure hi hi').trans (funext fun i => ?_)⟩
  rw [Pi.add_apply, eval_integral hi.eval, eval_integral hi'.eval]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left, value, eval_integral h1.eval, ← add_zero (∫ q, c q _ i ∂μ)]
    refine congrArg₂ _ (integral_congr_ae ?_) (integral_eq_zero_of_ae ?_)
    · filter_upwards [hmS] with q hq
      simp [a, hχS q hq, hG (q, stripForm u q) (hS1 q hq)]
    · filter_upwards [hmS'] with q hq
      simp [a, hχS' q hq]
  · rw [Fin.append_right, value, eval_integral h2.eval, ← zero_add (∫ q, c' q _ i ∂μ')]
    refine congrArg₂ _ (integral_eq_zero_of_ae ?_) (integral_congr_ae ?_)
    · filter_upwards [hmS] with q hq
      simp [a, hχS q hq]
    · filter_upwards [hmS'] with q hq
      simp [a, hχS' q hq, hG' (q, stripForm u q) (hS1' q hq)]

end SeidelSmith.MeanCondition
