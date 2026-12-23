/-
Objects on a path that are related in small steps.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Connected.Clopen

/-!
# Small steps

An equivalence relation between objects near a path, under which objects near one point of the path
are equivalent, relates the objects at its two ends.

## Main results

* `KnotContact.rel_of_small_steps`.
-/

open Set Filter Topology

namespace KnotContact

/-- **Small steps.** Objects of one kind live at the times `r` of an interval, `A r n` being those
within `1 / n` of a given path.  If close objects are related, so are those near the path at the two
ends. -/
theorem rel_of_small_steps {D : Type*} {rel : D → D → Prop} (symm : ∀ {x y}, rel x y → rel y x)
    (trans : ∀ {x y z}, rel x y → rel y z → rel x z) {A : ℝ → ℕ → Set D} (hA : ∀ r, Antitone (A r))
    (hne : ∀ r₀ ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∃ r ∈ Icc (0 : ℝ) 1, |r - r₀| < ε ∧ ∀ n, (A r n).Nonempty)
    (h : ∀ r₀ ∈ Icc (0 : ℝ) 1, ∀ (r r' : ℕ → ℝ) (x x' : ℕ → D), Tendsto r atTop (𝓝 r₀) →
      Tendsto r' atTop (𝓝 r₀) → (∀ n, r n ∈ Icc 0 1 ∧ x n ∈ A (r n) n) →
      (∀ n, r' n ∈ Icc 0 1 ∧ x' n ∈ A (r' n) n) → ∃ n, rel (x n) (x' n)) :
    ∃ n, ∀ x ∈ A 0 n, ∀ x' ∈ A 1 n, rel x x' := by
  let P (a b : ℝ) : Prop := ∃ N : ℕ, ∀ r ∈ Icc (0 : ℝ) 1, ∀ r' ∈ Icc (0 : ℝ) 1,
    |r - a| < 1 / (N + 1) → |r' - b| < 1 / (N + 1) → ∀ y ∈ A r N, ∀ y' ∈ A r' N, rel y y'
  have key : ∀ a ∈ Icc (0 : ℝ) 1, P a a := by
    intro a ha
    by_contra hc
    simp only [P, not_exists, not_forall] at hc
    choose r hr r' hr' h1 h2 y hy y' hy' hn using hc
    have ht : ∀ s : ℕ → ℝ, (∀ n : ℕ, |s n - a| < 1 / (n + 1)) → Tendsto s atTop (𝓝 a) :=
      fun s hs => tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
        (fun n => (hs n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    obtain ⟨n, hrel⟩ := h a ha r r' y y' (ht r h1) (ht r' h2) (fun n => ⟨hr n, hy n⟩)
      fun n => ⟨hr' n, hy' n⟩
    exact hn n hrel
  have hP : P 0 1 := by
    refine isPreconnected_Icc.induction₂ P (fun a ha => ?_) (fun a b c ha hb hc => ?_)
      (fun a b ha hb => ?_) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    · obtain ⟨N, hN⟩ := key a ha
      have h1 : ∀ᶠ b in 𝓝[Icc 0 1] a, |b - a| < 1 / (2 * (N + 1)) := by
        exact nhdsWithin_le_nhds (Metric.eventually_nhds_iff.2
          ⟨1 / (2 * (N + 1)), by positivity, fun b hb => hb⟩)
      filter_upwards [h1] with b hb
      have h2 : (1 : ℝ) / ((2 * N + 1 : ℕ) + 1) = 1 / (2 * (N + 1)) := by
        push_cast
        ring_nf
      have h3 : (1 : ℝ) / (2 * (N + 1)) + 1 / (2 * (N + 1)) = 1 / (N + 1) := by
        field_simp
        norm_num
      refine ⟨2 * N + 1, fun r hr r' hr' hra hrb y hy y' hy' => hN r hr r' hr' ?_ ?_ y
        (hA r (by omega) hy) y' (hA r' (by omega) hy')⟩
      · rw [h2] at hra
        have : (0 : ℝ) < 1 / (2 * (N + 1)) := by positivity
        linarith
      · rw [h2] at hrb
        have := abs_sub_le r' b a
        linarith
    · rintro ⟨N, hN⟩ ⟨M, hM⟩
      obtain ⟨s, hs, hsb, hsn⟩ := hne b hb (1 / (max N M + 1)) (by positivity)
      obtain ⟨z, hz⟩ := hsn (max N M)
      have h1 : (1 : ℝ) / (max N M + 1) ≤ 1 / (N + 1) := by
        gcongr
        exact le_max_left _ _
      have h2 : (1 : ℝ) / (max N M + 1) ≤ 1 / (M + 1) := by
        gcongr
        exact le_max_right _ _
      refine ⟨max N M, fun r hr r' hr' hra hrc y hy y' hy' => trans
        (hN r hr s hs ?_ ?_ y (hA r (le_max_left _ _) hy) z (hA s (le_max_left _ _) hz))
        (hM s hs r' hr' ?_ ?_ z (hA s (le_max_right _ _) hz) y' (hA r' (le_max_right _ _) hy'))⟩
      · exact hra.trans_le h1
      · exact hsb.trans_le h1
      · exact hsb.trans_le h2
      · exact hrc.trans_le h2
    · rintro ⟨N, hN⟩
      exact ⟨N, fun r hr r' hr' hra hrb y hy y' hy' => symm (hN r' hr' r hr hrb hra y' hy' y hy)⟩
  obtain ⟨N, hN⟩ := hP
  exact ⟨N, fun x hx x' hx' => hN 0 (by simp) 1 (by simp) (by simpa using by positivity)
    (by simpa using by positivity) x hx x' hx'⟩

end KnotContact
