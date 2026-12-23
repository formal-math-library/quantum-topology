/-
Times at which the integrals of a family of functions have a given value.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Loud times

The functions `f n ≥ 0` of the time are considered along an ultrafilter.  If their integrals between
two times are not small, but small near these two times, then there is a time in between, far from
both, up to which the integral has a given small value.  Windows around this time can be chosen so
that no part of the integral gets lost in them.

## Main results

* `FurtherProofs.InstantonKnot.exists_tendsto_forall`: diagonals.
* `FurtherProofs.InstantonKnot.exists_window`: windows.
* `FurtherProofs.InstantonKnot.exists_loud`: loud times.
-/

open scoped Topology
open Set Filter MeasureTheory

namespace FurtherProofs.InstantonKnot

variable {ι : Type*}

/-- **Diagonals**: properties which hold late along a filter hold late for an index that tends to
infinity as slowly as one likes. -/
theorem exists_tendsto_forall {l : Filter ι} {ρ : ι → ℝ} (hρ : Tendsto ρ l atTop)
    {P : ℕ → ι → Prop} (hP : ∀ m, ∀ᶠ n in l, P m n) :
    ∃ m : ι → ℕ, Tendsto m l atTop ∧ ∀ᶠ n in l, (m n : ℝ) ≤ ρ n ∧ P (m n) n := by
  classical
  have h1 (k : ℕ) : ∀ᶠ n in l, ∀ j ≤ k, (j : ℝ) ≤ ρ n ∧ P j n := by
    refine (eventually_all_finite (finite_Iic k)).2 fun j _ => ?_
    exact (hρ.eventually_ge_atTop j).and (hP j)
  let m (n : ι) : ℕ := Nat.findGreatest (fun k => ∀ j ≤ k, (j : ℝ) ≤ ρ n ∧ P j n) ⌊ρ n⌋₊
  have h2 (k : ℕ) : ∀ᶠ n in l, k ≤ m n := by
    filter_upwards [h1 k, hρ.eventually_ge_atTop k] with n hn hn'
    exact Nat.le_findGreatest (Nat.le_floor hn') hn
  refine ⟨m, tendsto_atTop.2 h2, (h1 0).mono fun n hn => ?_⟩
  exact Nat.findGreatest_spec (P := fun k => ∀ j ≤ k, (j : ℝ) ≤ ρ n ∧ P j n) (Nat.zero_le _) hn _
    le_rfl

/-- **Windows**: bounded monotone functions increase little late in a window which becomes large
slowly. -/
theorem exists_window (l : Ultrafilter ι) {G : ι → ℝ → ℝ} (hG : ∀ n, Monotone (G n)) {C : ℝ}
    (hC : ∀ R, ∀ᶠ n in l, |G n R| ≤ C) {ρ : ι → ℝ} (hρ : Tendsto ρ l atTop) :
    ∃ T : ι → ℝ, Tendsto T l atTop ∧ (∀ r, ∀ᶠ n in l, T n + r ≤ ρ n) ∧
      ∀ δ > 0, ∃ R, ∀ r, ∀ᶠ n in l, G n (T n + r) - G n R ≤ δ := by
  have h1 (R : ℝ) : ∃ g ∈ Icc (-C) C, Tendsto (fun n => G n R) l (𝓝 g) :=
    isCompact_Icc.ultrafilter_le_nhds' (l.map fun n => G n R) ((hC R).mono fun n hn => abs_le.1 hn)
  choose g hg hgt using h1
  have hb : BddAbove (range g) := ⟨C, forall_mem_range.2 fun R => (hg R).2⟩
  obtain ⟨m, hm, hmP⟩ := exists_tendsto_forall (ρ := fun n => ρ n / 2) (hρ.atTop_div_const two_pos)
    (P := fun m n => G n (2 * m) ≤ (⨆ R, g R) + 1 / (m + 1 : ℝ)) fun m => by
      refine ((hgt (2 * m)).eventually_lt_const ((le_ciSup hb _).trans_lt (lt_add_of_pos_right _
        (by positivity : 0 < 1 / (m + 1 : ℝ))))).mono fun n hn => hn.le
  refine ⟨fun n => m n, tendsto_natCast_atTop_atTop.comp hm, fun r => ?_, fun δ hδ => ?_⟩
  · filter_upwards [hmP, (tendsto_natCast_atTop_atTop (R := ℝ)).comp hm |>.eventually_ge_atTop r]
      with n hn hr
    have hr' : r ≤ (m n : ℝ) := hr
    linarith [hn.1]
  · obtain ⟨R, hR⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ R, g R) (by positivity : 0 < δ / 3))
    refine ⟨R, fun r => ?_⟩
    have h2 : Tendsto (fun n => 1 / ((m n : ℝ) + 1)) l (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hm
    filter_upwards [hmP, (tendsto_natCast_atTop_atTop (R := ℝ)).comp hm |>.eventually_ge_atTop r,
      h2.eventually_le_const (by positivity : 0 < δ / 3),
      (hgt R).eventually_const_lt (sub_lt_self (g R) (by positivity : 0 < δ / 3))]
      with n hn hr h3 h4
    have hr' : r ≤ (m n : ℝ) := hr
    have h5 := hG n (show (m n : ℝ) + r ≤ 2 * m n by linarith)
    linarith [hn.2]

/-- **Loud times**: a time, far from both ends of the intervals, up to which the integral is `θ`. -/
theorem exists_loud {l : Filter ι} {f : ι → ℝ → ℝ} (hf : ∀ n, Continuous (f n))
    (h0 : ∀ n t, 0 ≤ f n t) {a b : ι → ℝ} (hab : ∀ᶠ n in l, a n ≤ b n)
    (ha : ∀ r, 0 ≤ r → Tendsto (fun n => ∫ t in (a n - r)..(a n + r), f n t) l (𝓝 0))
    (hb : ∀ r, 0 ≤ r → Tendsto (fun n => ∫ t in (b n - r)..(b n + r), f n t) l (𝓝 0)) {θ θ' : ℝ}
    (hθ : 0 < θ) (hθ' : θ < θ') (h : ∀ᶠ n in l, θ' ≤ ∫ t in a n..b n, f n t) :
    ∃ t : ι → ℝ, (∀ᶠ n in l, t n ∈ Icc (a n) (b n) ∧ ∫ s in a n..t n, f n s = θ) ∧
      Tendsto (fun n => t n - a n) l atTop ∧ Tendsto (fun n => b n - t n) l atTop := by
  have hi (n : ι) (s t : ℝ) : IntervalIntegrable (f n) volume s t := (hf n).intervalIntegrable _ _
  have hm {n : ι} {s t s' t' : ℝ} (h1 : s' ≤ s) (h2 : s ≤ t) (h3 : t ≤ t') :
      ∫ x in s..t, f n x ≤ ∫ x in s'..t', f n x :=
    intervalIntegral.integral_mono_interval h1 h2 h3 (ae_of_all _ (h0 n)) (hi n _ _)
  have h1 (n : ι) : ∃ t, a n ≤ b n → θ' ≤ ∫ t in a n..b n, f n t →
      t ∈ Icc (a n) (b n) ∧ ∫ s in a n..t, f n s = θ := by
    by_cases hn : a n ≤ b n ∧ θ' ≤ ∫ t in a n..b n, f n t
    · obtain ⟨t, ht, h1⟩ := intermediate_value_Icc hn.1
        (intervalIntegral.continuous_primitive (hi n) (a n)).continuousOn
        ⟨(intervalIntegral.integral_same.trans_le hθ.le), hθ'.le.trans hn.2⟩
      exact ⟨t, fun _ _ => ⟨ht, h1⟩⟩
    · exact ⟨0, fun h2 h3 => (hn ⟨h2, h3⟩).elim⟩
  choose t ht using h1
  have h2 : ∀ᶠ n in l, t n ∈ Icc (a n) (b n) ∧ ∫ s in a n..t n, f n s = θ := by
    filter_upwards [hab, h] with n h1 h2 using ht n h1 h2
  have hr (r : ℝ) : 0 ≤ max r 0 ∧ r ≤ max r 0 := ⟨le_max_right _ _, le_max_left _ _⟩
  refine ⟨t, h2, tendsto_atTop.2 fun r => ?_, tendsto_atTop.2 fun r => ?_⟩
  · filter_upwards [h2, (ha _ (hr r).1).eventually_lt_const hθ] with n hn h3
    by_contra h4
    have h5 := hm (n := n) (s := a n) (t := t n) (s' := a n - max r 0) (t' := a n + max r 0)
      (by linarith [(hr r).1]) hn.1.1 (by linarith [(hr r).2])
    linarith [hn.2]
  · filter_upwards [h2, (hb _ (hr r).1).eventually_lt_const (sub_pos.2 hθ'), h] with n hn h3 h
    by_contra h4
    have h5 := hm (n := n) (s := t n) (t := b n) (s' := b n - max r 0) (t' := b n + max r 0)
      (by linarith [(hr r).2]) hn.1.2 (by linarith [(hr r).1])
    have h6 := intervalIntegral.integral_add_adjacent_intervals (hi n (a n) (t n))
      (hi n (t n) (b n))
    linarith [hn.2]

end FurtherProofs.InstantonKnot
