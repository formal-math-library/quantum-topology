/-
Ends of sets of maps with a clock from paths.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Assembly.TimedEnds

/-!
# An end at a map from a path

A path of maps that starts off a set of maps of the disc, is one to one and in the set afterwards
and covers all maps of the set very near its start is an end of the set with a clock.

## Main results

* `FloerAnalysis.Orbits.exists_isEndAt_of_path`: the end.
-/

open Metric Set Filter
open scoped Topology

noncomputable section

namespace FloerAnalysis.Orbits

variable {X : Type*} [MetricSpace X] {M : Set C(closedBall (0 : ℂ) 1, X)}

/-- **An end at a map from a path.** -/
theorem exists_isEndAt_of_path
    (hchart : ∀ w : M, ∃ Φ : OpenPartialHomeomorph M ℝ, w ∈ Φ.source)
    {v : C(closedBall (0 : ℂ) 1, X)} (hv : v ∉ M) {T : ℝ → C(closedBall (0 : ℂ) 1, X)} {η : ℝ}
    (hη : 0 < η) (hT : ContinuousOn T (Icc 0 η)) (hT0 : T 0 = v) (hmem : ∀ d ∈ Ioc 0 η, T d ∈ M)
    (hinj : InjOn T (Ioc 0 η)) (hcover : ∀ᶠ w in 𝓝 v, w ∈ M → ∃ d ∈ Ioo 0 η, w = T d) :
    ∃ N L, IsEndAt (M := timed M) (v.prodMk clock) N L := by
  have hφ : ∀ g : ℝ, η * Real.exp (-|g|) ∈ Ioc 0 η := fun g =>
    ⟨mul_pos hη (Real.exp_pos _), mul_le_of_le_one_right hη.le
      (Real.exp_le_one_iff.2 (by simp))⟩
  refine exists_isEndAt_withClock hchart hv
    (γ := fun g => ⟨T (η * Real.exp (-|g|)), hmem _ (hφ g)⟩) (R := 0) ?_ (fun g hg g' hg' he => ?_)
    ?_ ⟨_, hcover, fun w hw => ?_⟩
  · exact ((hT.comp_continuous (by fun_prop)
      fun g => Ioc_subset_Icc_self (hφ g)).subtype_mk _).continuousOn
  · have h := hinj (hφ g) (hφ g') (congrArg Subtype.val he)
    rw [abs_of_nonneg hg, abs_of_nonneg hg'] at h
    simpa [hη.ne'] using h
  · have hlim : Tendsto (fun g : ℝ => η * Real.exp (-|g|)) atTop (𝓝[Icc 0 η] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun g => Ioc_subset_Icc_self (hφ g)⟩
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp tendsto_abs_atTop_atTop)).const_mul η
    exact hT0 ▸ (hT 0 (left_mem_Icc.2 hη.le)).tendsto.comp hlim
  · obtain ⟨d, hd, he⟩ := hw w.2
    have hlog : 0 < -Real.log (d / η) := by
      have := Real.log_neg (div_pos hd.1 hη) ((div_lt_one hη).2 hd.2)
      linarith
    refine ⟨-Real.log (d / η), hlog, Subtype.ext ?_⟩
    show T (η * Real.exp (-|-Real.log (d / η)|)) = w.1
    rw [abs_of_pos hlog, neg_neg, Real.exp_log (div_pos hd.1 hη), mul_div_cancel₀ _ hη.ne', he]

end FloerAnalysis.Orbits
