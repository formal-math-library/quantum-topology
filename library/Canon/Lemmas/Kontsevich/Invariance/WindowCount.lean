/-
The number of critical points of a knot that is modified in a window.
-/
import Canon.Lemmas.Kontsevich.Invariance.EdgeForms
import Canon.Lemmas.Knot.Morse

/-!
# Counting critical points through a window

Two knots that coincide outside a window of parameters have the same critical points of the
height outside the window.  If one of them is a Morse knot without critical points in the window
and the other has exactly two there, the second has two more critical points
(`Kontsevich.Invariance.numCritical_eq_add_two_of_window`).
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Kontsevich

namespace Invariance

/-- Two knots that coincide at the parameters at distance at least `3 r / 4` from `s₀`, up to
the period, have the same derivative of the height at the parameters at distance more than `r`
from `s₀`, up to the period. -/
theorem deriv_height_eq_of_eq_off_window {K₀ K : Knot3} {s₀ r : ℝ} (hr : 0 < r)
    (heq : ∀ s, (∀ k : ℤ, 3 * r / 4 ≤ |s + k * (2 * Real.pi) - s₀|) → K 0 s = K₀ 0 s) {t : ℝ}
    (ht : ∀ k : ℤ, r < |t + k * (2 * Real.pi) - s₀|) :
    deriv (K.height 0) t = deriv (K₀.height 0) t := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Metric.ball_mem_nhds t (show (0 : ℝ) < r / 4 by positivity)] with t' ht'
  rw [Metric.mem_ball, Real.dist_eq] at ht'
  have hK : K 0 t' = K₀ 0 t' := heq t' fun k => by
    have h1 := ht k
    have h2 := abs_sub_abs_le_abs_sub (t + k * (2 * Real.pi) - s₀) (t' + k * (2 * Real.pi) - s₀)
    have h3 : t + k * (2 * Real.pi) - s₀ - (t' + k * (2 * Real.pi) - s₀) = -(t' - t) := by ring
    rw [h3, abs_neg] at h2
    linarith
  change K 0 t' 2 = K₀ 0 t' 2
  rw [hK]

/-- The window count.  Let the knot `K` coincide with the Morse knot `K₀` at the parameters at
distance at least `3 r / 4` from `s₀`, up to the period, where `r < 1`.  If the height of `K₀`
has no critical point in the window of radius `r` around `s₀` and the height of `K` has exactly
two there, then `K` has two more critical points than `K₀`. -/
theorem numCritical_eq_add_two_of_window {K₀ K : Knot3} (hM : K₀.IsMorse) {s₀ r : ℝ}
    (hr : 0 < r) (hr1 : r < 1)
    (heq : ∀ s, (∀ k : ℤ, 3 * r / 4 ≤ |s + k * (2 * Real.pi) - s₀|) → K 0 s = K₀ 0 s)
    (h₀ : ∀ s, |s - s₀| ≤ r → deriv (K₀.height 0) s ≠ 0) {x₁ x₂ : ℝ} (hx : x₁ ≠ x₂)
    (hx₁ : |x₁ - s₀| ≤ r) (hx₂ : |x₂ - s₀| ≤ r)
    (h : ∀ s, |s - s₀| ≤ r → (deriv (K.height 0) s = 0 ↔ s = x₁ ∨ s = x₂)) :
    numCritical K 0 = numCritical K₀ 0 + 2 := by
  have hpi := Real.two_pi_pos
  have hpi2 := Real.two_le_pi
  have hper := periodic_deriv_height K
  have hper₀ := periodic_deriv_height K₀
  have hfin : {s : ℝ | (0 ≤ s ∧ s < 2 * Real.pi) ∧ deriv (K₀.height 0) s = 0}.Finite :=
    (hM.finite_critical 0).subset fun s hs => ⟨⟨hs.1.1, hs.1.2.le⟩, hs.2⟩
  -- inside the window, up to the period
  have key_in : ∀ (s : ℝ) (k : ℤ), |s + k * (2 * Real.pi) - s₀| ≤ r →
      (deriv (K.height 0) s = 0 ↔ s + k * (2 * Real.pi) = x₁ ∨ s + k * (2 * Real.pi) = x₂) ∧
        deriv (K₀.height 0) s ≠ 0 := fun s k hk => by
    rw [← hper.int_mul k s, ← hper₀.int_mul k s]
    exact ⟨h _ hk, h₀ _ hk⟩
  -- the representatives of the two critical points
  have hmem : ∀ x : ℝ, (0 ≤ toIcoMod hpi 0 x ∧ toIcoMod hpi 0 x < 2 * Real.pi) := fun x => by
    have := toIcoMod_mem_Ico hpi 0 x
    rw [zero_add] at this
    exact ⟨this.1, this.2⟩
  have hrep : ∀ x : ℝ, ∃ k : ℤ, toIcoMod hpi 0 x + k * (2 * Real.pi) = x := fun x =>
    ⟨toIcoDiv hpi 0 x, by rw [← zsmul_eq_mul]; exact toIcoMod_add_toIcoDiv_zsmul hpi 0 x⟩
  have huniq : ∀ (s x : ℝ) (k : ℤ), 0 ≤ s → s < 2 * Real.pi → s + k * (2 * Real.pi) = x →
      s = toIcoMod hpi 0 x := fun s x k hs0 hs1 hk =>
    ((toIcoMod_eq_iff hpi).2 ⟨⟨hs0, by rwa [zero_add]⟩, k, by rw [zsmul_eq_mul, hk]⟩).symm
  have hne : toIcoMod hpi 0 x₁ ≠ toIcoMod hpi 0 x₂ := fun hEq => by
    obtain ⟨n, hn⟩ := (toIcoMod_eq_toIcoMod hpi).1 hEq
    rw [zsmul_eq_mul] at hn
    have hlt : |x₂ - x₁| < 2 * Real.pi := by
      have h1 : |x₂ - x₁| ≤ |x₂ - s₀| + |x₁ - s₀| := by
        have := abs_sub_le x₂ s₀ x₁
        rwa [abs_sub_comm s₀ x₁] at this
      linarith
    rw [hn, abs_mul, abs_of_pos hpi] at hlt
    have hn0 : n = 0 := by
      have h1 : |(n : ℝ)| < 1 := by
        by_contra hge
        push Not at hge
        nlinarith
      have h2 : |n| < 1 := by exact_mod_cast h1
      exact Int.abs_lt_one_iff.1 h2
    rw [hn0, Int.cast_zero, zero_mul, sub_eq_zero] at hn
    exact hx hn.symm
  -- the critical points of `K` in a period
  have hset : {s : ℝ | (0 ≤ s ∧ s < 2 * Real.pi) ∧ deriv (K.height 0) s = 0} =
      {s : ℝ | (0 ≤ s ∧ s < 2 * Real.pi) ∧ deriv (K₀.height 0) s = 0} ∪
        {toIcoMod hpi 0 x₁, toIcoMod hpi 0 x₂} := by
    ext s
    simp only [mem_ofPred_eq, mem_union, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hs, hcrit⟩
      by_cases hw : ∃ k : ℤ, |s + k * (2 * Real.pi) - s₀| ≤ r
      · obtain ⟨k, hk⟩ := hw
        rcases ((key_in s k hk).1).1 hcrit with h1 | h2
        · exact Or.inr (Or.inl (huniq s x₁ k hs.1 hs.2 h1))
        · exact Or.inr (Or.inr (huniq s x₂ k hs.1 hs.2 h2))
      · push Not at hw
        exact Or.inl ⟨hs, by rw [← deriv_height_eq_of_eq_off_window hr heq hw]; exact hcrit⟩
    · rintro (⟨hs, hcrit⟩ | rfl | rfl)
      · refine ⟨hs, ?_⟩
        by_cases hw : ∃ k : ℤ, |s + k * (2 * Real.pi) - s₀| ≤ r
        · obtain ⟨k, hk⟩ := hw
          exact absurd hcrit (key_in s k hk).2
        · push Not at hw
          rw [deriv_height_eq_of_eq_off_window hr heq hw]
          exact hcrit
      · refine ⟨hmem x₁, ?_⟩
        obtain ⟨k, hk⟩ := hrep x₁
        exact ((key_in _ k (by rw [hk]; exact hx₁)).1).2 (Or.inl hk)
      · refine ⟨hmem x₂, ?_⟩
        obtain ⟨k, hk⟩ := hrep x₂
        exact ((key_in _ k (by rw [hk]; exact hx₂)).1).2 (Or.inr hk)
  have hdisj : Disjoint {s : ℝ | (0 ≤ s ∧ s < 2 * Real.pi) ∧ deriv (K₀.height 0) s = 0}
      {toIcoMod hpi 0 x₁, toIcoMod hpi 0 x₂} := by
    rw [Set.disjoint_right]
    rintro s (rfl | rfl) ⟨-, hcrit⟩
    · obtain ⟨k, hk⟩ := hrep x₁
      exact (key_in _ k (by rw [hk]; exact hx₁)).2 hcrit
    · obtain ⟨k, hk⟩ := hrep x₂
      exact (key_in _ k (by rw [hk]; exact hx₂)).2 hcrit
  unfold numCritical
  rw [hset, Set.ncard_union_eq hdisj hfin (Set.toFinite _), Set.ncard_pair hne]

end Invariance

end Kontsevich

end
