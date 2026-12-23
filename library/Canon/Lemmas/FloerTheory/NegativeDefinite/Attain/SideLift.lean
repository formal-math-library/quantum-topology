/-
Parameters along the side of a triangle and the sign of a height on it.
-/
import Canon.Lemmas.HeegaardFloer.DiskWinding
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Members.Tunnel

/-!
# Sides of a triangle on a circle

A side of a triangle on an embedded circle has a continuous angle.  A height that vanishes only
at the first end of a side has at the second end the sign with which it leaves the first, and a
side that does not return to its first end is shorter than a turn.

## Main results

* `FloerTheory.NegativeDefinite.exists_sideLift`: the angle of a side.
* `FloerTheory.NegativeDefinite.mul_pos_of_height`: the sign of a height.
* `FloerTheory.NegativeDefinite.abs_sub_lt_two_pi_of_clean`: a side shorter than a turn.
-/

noncomputable section

open Set Function Filter Topology
open scoped Real

namespace FloerTheory.NegativeDefinite

/-- **The angle of a side.**  A path on an embedded circle lifts to the angles. -/
theorem exists_sideLift {X : Type*} [TopologicalSpace X] {c : Circle → X} (hc : IsEmbedding c)
    {f : ℝ → X} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) (hm : MapsTo f (Icc a b) (range c)) :
    ∃ v : ℝ → ℝ, ContinuousOn v (Icc a b) ∧ ∀ s ∈ Icc a b, c (Circle.exp (v s)) = f s := by
  classical
  set σ : ℝ → Circle := fun s => if h : f s ∈ range c then h.choose else 1 with hσ
  have hσe : ∀ s ∈ Icc a b, c (σ s) = f s := fun s hs => by
    simp only [hσ, dif_pos (hm hs)]
    exact (hm hs).choose_spec
  have hσc : ContinuousOn σ (Icc a b) := hc.isInducing.continuousOn_iff.2 (hf.congr hσe)
  obtain ⟨v, hv, hve⟩ := HeegaardFloer.ModelDisk.exists_continuousOn_exp_eq
    (continuous_subtype_val.comp_continuousOn hσc) fun s _ => Circle.norm_coe _
  refine ⟨v, hv, fun s hs => ?_⟩
  rw [← hσe s hs]
  exact congrArg c (Subtype.ext ((Circle.coe_exp _).trans (hve s hs).symm))

/-- A continuous function without zeros on a preconnected set keeps its sign. -/
theorem mul_pos_of_ne_zero {s : Set ℝ} (hs : IsPreconnected s) {h : ℝ → ℝ}
    (hc : ContinuousOn h s) (h0 : ∀ x ∈ s, h x ≠ 0) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    0 < h x * h y := by
  by_contra hle
  push Not at hle
  rcases mul_nonpos_iff.1 hle with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨z, hz, hz0⟩ := hs.intermediate_value hy hx hc ⟨h2, h1⟩
    exact h0 z hz hz0
  · obtain ⟨z, hz, hz0⟩ := hs.intermediate_value hx hy hc ⟨h1, h2⟩
    exact h0 z hz hz0

/-- **The sign of a height.**  A height on an interval that vanishes only at the first end, where
it agrees within the interval with a function of nonzero derivative, has at the second end the
sign with which that function leaves the first. -/
theorem mul_pos_of_height {h q : ℝ → ℝ} {α β D : ℝ} (hne : α ≠ β)
    (hc : ContinuousOn h (uIcc α β)) (h0 : ∀ r ∈ uIcc α β, r ≠ α → h r ≠ 0)
    (hq : HasDerivAt q D α) (hq0 : q α = 0) (heq : h =ᶠ[𝓝[uIcc α β] α] q) (hD : D ≠ 0) :
    0 < h β * (D * (β - α)) := by
  have hsgn := eventually_sign_of_hasDerivAt hq hq0 hD
  set g : ℝ → ℝ := fun δ => α + δ * (β - α)
  have hg : Tendsto g (𝓝[>] 0) (𝓝[≠] α) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous g).tendsto' 0 α (by simp [g])), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    simpa [g, sub_eq_zero, hne.symm] using ne_of_gt (mem_Ioi.1 hδ)
  have hg' : Tendsto g (𝓝[>] 0) (𝓝[uIcc α β] α) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hg.mono_right nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with δ hδ
    rw [← segment_eq_uIcc]
    exact ⟨1 - δ, δ, by linarith [hδ.2], hδ.1.le, by ring, by simp only [g, smul_eq_mul]; ring⟩
  obtain ⟨δ, hδs, hδe, hδ⟩ := ((hg.eventually hsgn).and ((hg'.eventually heq).and
    (Ioc_mem_nhdsGT zero_lt_one))).exists
  have hconn : IsPreconnected (uIcc α β \ {α}) := by
    rcases le_total α β with h | h
    · rw [uIcc_of_le h, Icc_sdiff_left]
      exact isPreconnected_Ioc
    · rw [uIcc_of_ge h, Icc_sdiff_right]
      exact isPreconnected_Ico
  have hmem : g δ ∈ uIcc α β := by
    rw [← segment_eq_uIcc]
    exact ⟨1 - δ, δ, by linarith [hδ.2], hδ.1.le, by ring, by simp only [g, smul_eq_mul]; ring⟩
  have hga : g δ ≠ α := by simpa [g, sub_eq_zero, hne.symm] using hδ.1.ne'
  have h1 := mul_pos_of_ne_zero hconn (hc.mono sdiff_subset) (fun r hr => h0 r hr.1 hr.2)
    ⟨hmem, hga⟩ (y := β) ⟨right_mem_uIcc, hne.symm⟩
  rw [← hδe, add_sub_cancel_left] at hδs
  have h2 : 0 < h β * (D * (β - α)) * (δ * h (g δ) ^ 2) := by
    calc 0 < h (g δ) * h β * (h (g δ) * (δ * (β - α) * D)) := mul_pos h1 hδs
      _ = _ := by ring
  exact (mul_pos_iff_of_pos_right (mul_pos hδ.1 (sq_pos_of_ne_zero
    (h0 _ hmem hga)))).1 h2

/-- **A side shorter than a turn.**  An arc that past its first end avoids a set holding that end
is shorter than a turn. -/
theorem abs_sub_lt_two_pi_of_clean {X : Type*} {c : Circle → X} {A : Set X} {α β : ℝ}
    (hα : c (Circle.exp α) ∈ A) (hclean : ∀ r ∈ uIcc α β, r ≠ α → c (Circle.exp r) ∉ A) :
    |β - α| < 2 * π := by
  by_contra hle
  push Not at hle
  have hπ := Real.two_pi_pos
  rcases le_total α β with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)] at hle
    refine hclean (α + 2 * π) (by rw [uIcc_of_le h]; constructor <;> linarith) (by linarith) ?_
    rwa [Circle.exp_add, Circle.exp_two_pi, mul_one]
  · rw [abs_of_nonpos (sub_nonpos.2 h)] at hle
    refine hclean (α - 2 * π) (by rw [uIcc_of_ge h]; constructor <;> linarith) (by linarith) ?_
    rwa [Circle.exp_sub, Circle.exp_two_pi, div_one]

end FloerTheory.NegativeDefinite

end
