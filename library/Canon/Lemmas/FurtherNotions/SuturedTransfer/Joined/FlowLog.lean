/-
Logarithms carried along trajectories.
-/
import Canon.Lemmas.Analysis.ContinuousExpLift
import Canon.Lemmas.Topology.ContinuousLog

/-!
# Logarithms carried along trajectories

A family of functions without zeros that is one at its end has a logarithm at its beginning, which
is zero where the family is constant.

## Main results

* `FurtherNotions.SuturedTransfer.exists_log_of_family`: the logarithm.
-/

open Set Filter Topology

noncomputable section

namespace FurtherNotions.SuturedTransfer

/-- **The logarithm at the beginning** of a family of functions without zeros on a part of a closed
set that is one at its end and outside a closed set inside this part: it is zero there, and defined
on the whole closed set. -/
theorem exists_log_of_family {X : Type*} [TopologicalSpace X] {E K K' : Set X} (hK : IsClosed K)
    (hKK : K ⊆ interior K') {T : ℝ} (hT : 0 ≤ T) {τ : ℝ × X → ℂ}
    (hτ : ContinuousOn τ (Icc 0 T ×ˢ (K' ∩ E))) (h0 : ∀ p ∈ Icc 0 T ×ˢ (K' ∩ E), τ p ≠ 0)
    (hend : ∀ w ∈ K' ∩ E, τ (T, w) = 1)
    (hout : ∀ t ∈ Icc 0 T, ∀ w ∈ (K' ∩ E) \ K, τ (t, w) = 1) :
    ∃ l : X → ℂ, ContinuousOn l E ∧ (∀ w ∈ K' ∩ E, Complex.exp (l w) = τ (0, w)) ∧
      ∀ w ∉ K, l w = 0 := by
  classical
  have hmem : ∀ s : unitInterval, T * (1 - s) ∈ Icc 0 T := fun s =>
    ⟨mul_nonneg hT (sub_nonneg.2 s.2.2), mul_le_of_le_one_right hT (by linarith [s.2.1])⟩
  obtain ⟨U, hU, hexp, hU0⟩ := Complex.exists_continuous_log_homotopy
    (G := fun p : unitInterval × ↥(K' ∩ E) => τ (T * (1 - p.1), p.2))
    (hτ.comp_continuous (f := fun p : unitInterval × ↥(K' ∩ E) => (T * (1 - (p.1 : ℝ)), (p.2 : X)))
      (by fun_prop) fun p => ⟨hmem p.1, p.2.2⟩)
    (fun p => h0 _ ⟨hmem p.1, p.2.2⟩) (u := fun _ => 0) continuous_const
    fun w => by simp [hend w w.2]
  have hU1 : ∀ w (hw : w ∈ K' ∩ E), w ∉ K → U (1, ⟨w, hw⟩) = 0 := fun w hw hwK =>
    congrFun (Complex.eq_of_forall_exp_eq_exp (f := fun s => U (s, ⟨w, hw⟩)) (g := fun _ => 0)
      (hU.comp (by fun_prop)) continuous_const
      (fun s => by simp [hexp, hout _ (hmem s) w ⟨hw, hwK⟩]) (x₀ := 0) (hU0 _)) 1
  have hKE : ∀ w, w ∈ K → w ∈ E → w ∈ K' ∩ E := fun w hw hwE => ⟨interior_subset (hKK hw), hwE⟩
  set l : X → ℂ := fun w => if hw : w ∈ K' ∩ E then U (1, ⟨w, hw⟩) else 0
  have hl : ∀ w (hw : w ∈ K' ∩ E), l w = U (1, ⟨w, hw⟩) := fun w hw => dif_pos hw
  have hlK : ∀ w ∉ K, l w = 0 := fun w hw => by
    by_cases hw' : w ∈ K' ∩ E
    exacts [(hl w hw').trans (hU1 w hw' hw), dif_neg hw']
  refine ⟨l, fun w hw => ?_, fun w hw => by simp [hl w hw, hexp], hlK⟩
  by_cases hwK : w ∈ K
  · have hc : ContinuousOn l (K' ∩ E) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (hU.comp (f := fun w : ↥(K' ∩ E) => ((1 : unitInterval), w)) (by fun_prop)).congr
        fun w => (hl w w.2).symm
    refine (hc w (hKE w hwK hw)).mono_of_mem_nhdsWithin ?_
    rw [inter_comm]
    exact inter_mem_nhdsWithin E (mem_interior_iff_mem_nhds.1 (hKK hwK))
  · exact (continuousAt_const.congr (eventually_of_mem (hK.isOpen_compl.mem_nhds hwK)
      fun u hu => (hlK u hu).symm)).continuousWithinAt

end FurtherNotions.SuturedTransfer

end
