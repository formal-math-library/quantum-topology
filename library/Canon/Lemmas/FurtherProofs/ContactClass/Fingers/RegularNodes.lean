/-
Nodes of a periodic height function at given regular levels.
-/
import Canon.Lemmas.Knot.RectSurface.Surface.SwitchTimes
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.Nodes
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nodes at regular levels

A smooth periodic height function has nodes at given regular levels. One of them is passed by two
steps of the staircase; they lie in one node, except on one strand of the curve, which has a node
for each of them.

## Main results

* `FurtherProofs.ContactClass.exists_staircase`: a smooth staircase with given steps;
* `FurtherProofs.ContactClass.exists_staircases`: two of them that differ at one height;
* `FurtherProofs.ContactClass.exists_periodicBump`: a smooth periodic bump;
* `FurtherProofs.ContactClass.exists_isNodes_levels`: nodes at regular levels.
-/

open Set Filter Topology
open scoped ContDiff Real

namespace FurtherProofs.ContactClass

/-- A periodic condition that holds near every parameter for small bounds holds for small bounds. -/
theorem eventually_forall_of_periodic {Q : ℝ → ℝ → Prop}
    (hQ : ∀ u w (j : ℤ), Q (u - j * (2 * π)) w → Q u w)
    (h : ∀ b, ∀ᶠ z : ℝ × ℝ in 𝓝 (0, b), Q z.2 z.1) : ∀ᶠ w in 𝓝 0, ∀ u, Q u w := by
  filter_upwards [(isCompact_Icc (a := 0) (b := 2 * π)).eventually_forall_of_forall_eventually
    (P := fun w u => Q u w) fun b _ => h b] with w hw u
  refine hQ u w ⌊u / (2 * π)⌋ (hw _ ?_)
  have h1 := Int.floor_le (u / (2 * π))
  have h2 := (Int.lt_floor_add_one (u / (2 * π))).le
  rw [le_div_iff₀ Real.two_pi_pos] at h1
  rw [div_le_iff₀ Real.two_pi_pos] at h2
  exact ⟨sub_nonneg.2 h1, by linarith⟩

/-- A height function moves little over short intervals. -/
theorem eventually_forall_abs_sub_lt {t : ℝ → ℝ} (ht : Continuous t)
    (hper : ∀ u (j : ℤ), t (u - j * (2 * π)) = t u) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ w in 𝓝 0, ∀ u v, |u - v| ≤ w → |t u - t v| < η := by
  refine eventually_forall_of_periodic (fun u w j h v hv => ?_) fun b => ?_
  · rw [← hper u j, ← hper v j]
    exact h _ (by rwa [sub_sub_sub_cancel_right])
  · obtain ⟨ε, hε, h⟩ := Metric.continuousAt_iff.1 ht.continuousAt (η / 2) (half_pos hη)
    have h1 : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, b), |z.2 - b| < ε / 2 :=
      ((continuous_snd.sub continuous_const).abs).continuousAt.eventually_lt continuousAt_const
        (by simpa using half_pos hε)
    have h2 : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, b), z.1 < ε / 2 :=
      continuous_fst.continuousAt.eventually_lt continuousAt_const (half_pos hε)
    filter_upwards [h1, h2] with z h1 h2 v hv
    have h3 : |v - b| ≤ |z.2 - v| + |z.2 - b| := by
      rw [abs_sub_comm z.2 v]
      exact abs_sub_le _ _ _
    have h4 := h (x := z.2) (by rw [Real.dist_eq]; exact h1.trans_le (half_le_self hε.le))
    have h5 := h (x := v) (by rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq] at h4 h5
    have h6 := abs_sub_le (t z.2) (t b) (t v)
    rw [abs_sub_comm (t b)] at h6
    linarith

/-- Where the height is almost `c`, the parameter is near one of height `c`. -/
theorem eventually_forall_mem {t : ℝ → ℝ} (ht : Continuous t)
    (hper : ∀ u (j : ℤ), t (u - j * (2 * π)) = t u) {c : ℝ} {O : Set ℝ}
    (hO : ∀ u (j : ℤ), u - j * (2 * π) ∈ O → u ∈ O) (h : ∀ b, t b = c → O ∈ 𝓝 b) :
    ∀ᶠ w in 𝓝 0, ∀ u, |t u - c| ≤ w → u ∈ O := by
  refine eventually_forall_of_periodic (fun u w j h hu => hO u j (h (by rwa [hper]))) fun b => ?_
  by_cases hb : t b = c
  · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (h b hb)] with z hz _ using hz
  · have h1 : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, b), z.1 < |t z.2 - c| :=
      continuous_fst.continuousAt.eventually_lt
        (((ht.comp continuous_snd).sub continuous_const).abs).continuousAt
        (abs_pos.2 (sub_ne_zero.2 hb))
    filter_upwards [h1] with z hz h using absurd h hz.not_ge

/-- Where the height is almost `c`, the parameter is near one of height `c`. -/
theorem eventually_forall_exists_near {t : ℝ → ℝ} (ht : Continuous t)
    (hper : ∀ u (j : ℤ), t (u - j * (2 * π)) = t u) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 0, ∀ u, |t u - c| ≤ w → ∃ b, t b = c ∧ |u - b| < ε := by
  refine eventually_forall_mem (O := {u | ∃ b, t b = c ∧ |u - b| < ε}) ht hper ?_ fun b hb => ?_
  · rintro u j ⟨b, hb, h⟩
    refine ⟨b - (-j : ℤ) * (2 * π), by rwa [hper], ?_⟩
    rwa [Int.cast_neg, neg_mul, sub_neg_eq_add, ← sub_sub, sub_right_comm]
  · filter_upwards [Metric.ball_mem_nhds b hε] with u hu using ⟨b, hb, hu⟩

/-- **Two staircases** with given steps of width `w`. They only differ between the steps `p` and
`q`, where the second one is higher; the first one is zero at a given height. -/
theorem exists_staircases (A : Finset ℝ) {w : ℝ} (hw : 0 < w) (μ : ℝ) {p q : ℝ} (hp : p ∈ A)
    (hq : q ∈ A) (hpq : p ≤ q) : ∃ Θ : Bool → ℝ → ℝ,
    (∀ i, ContDiff ℝ ∞ (Θ i)) ∧ (∀ i, Monotone (Θ i)) ∧ (∀ i h, |Θ i h| < 1 / 4) ∧
      Θ false μ = 0 ∧
      (∀ i y y', (∀ s ∈ A, y ≤ s ∧ y' ≤ s ∨ s + w ≤ y ∧ s + w ≤ y') → Θ i y = Θ i y') ∧
      (∀ i j, ∀ s ∈ A, ∀ y y', y ≤ s → s + w ≤ y' → Θ i y < Θ j y') ∧
      (∀ y, y ≤ p ∨ q + w ≤ y → Θ true y = Θ false y) ∧
      ∀ y, p + w ≤ y → y ≤ q → Θ false y < Θ true y := by
  let σ (s y : ℝ) : ℝ := Real.smoothTransition ((y - s) / w)
  have hσ : ∀ s, Monotone (σ s) := fun s y y' h => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right h s) hw.le)
  have hσ' : ∀ s, ContDiff ℝ ∞ (σ s) := fun s =>
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have h0 : ∀ {s y}, y ≤ s → σ s y = 0 := fun h => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hw.le)
  have h1 : ∀ {s y}, s + w ≤ y → σ s y = 1 := fun {s y} h => Real.smoothTransition.one_of_one_le
    ((one_le_div hw).2 (le_sub_iff_add_le'.2 h))
  let Ψ (y : ℝ) : ℝ := ∑ s ∈ A, σ s y
  let E (i : Bool) (y : ℝ) : ℝ := if i then (σ p y - σ q y) / 2 else 0
  have hE : ∀ i y, E i y ∈ Icc 0 (1 / 2) := fun i y => by
    cases i
    · simp [E]
    · have h2 : σ q y ≤ σ p y := Real.smoothTransition.monotone
        (div_le_div_of_nonneg_right (sub_le_sub le_rfl hpq) hw.le)
      have h3 : σ p y ≤ 1 := Real.smoothTransition.le_one _
      have h4 : 0 ≤ σ q y := Real.smoothTransition.nonneg _
      simp only [E, if_true]
      constructor <;> linarith
  have hc : (0 : ℝ) < 4 * (A.card + 1) := by positivity
  have hΨ0 : ∀ y, 0 ≤ Ψ y := fun y => Finset.sum_nonneg fun s _ => Real.smoothTransition.nonneg _
  have hΨ1 : ∀ y, Ψ y ≤ A.card := fun y => by
    have h := Finset.sum_le_card_nsmul A (fun s => σ s y) 1 fun s _ =>
      Real.smoothTransition.le_one _
    simpa using h
  refine ⟨fun i y => (Ψ y + E i y - Ψ μ) / (4 * (A.card + 1)), fun i => ?_, fun i y y' h => ?_,
    fun i h => ?_, by simp [E], fun i y y' h => ?_, fun i j s hs y y' hy hy' => ?_, fun y hy => ?_,
    fun y hy hy' => ?_⟩
  · refine (((ContDiff.sum fun s _ => hσ' s).add ?_).sub contDiff_const).div_const _
    cases i
    · simpa [E] using contDiff_const
    · simpa [E] using ((hσ' p).sub (hσ' q)).div_const 2
  · refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) hc.le
    cases i
    · simpa [E] using Finset.sum_le_sum fun s _ => hσ s h
    · have h2 : ∑ s ∈ A.erase q, σ s y ≤ ∑ s ∈ A.erase q, σ s y' :=
        Finset.sum_le_sum fun s _ => hσ s h
      simp only [Ψ, E, if_true, ← Finset.sum_erase_add A _ hq]
      linarith [hσ p h, hσ q h]
  · have h2 := hE i h
    rw [abs_div, abs_of_pos hc, div_lt_iff₀ hc, abs_lt]
    constructor <;> linarith [hΨ0 h, hΨ1 h, hΨ0 μ, hΨ1 μ, h2.1, h2.2]
  · have h2 : ∀ s ∈ A, σ s y = σ s y' := fun s hs => by
      rcases h s hs with h | h
      · rw [h0 h.1, h0 h.2]
      · rw [h1 h.1, h1 h.2]
    simp only [Ψ, E, Finset.sum_congr rfl h2, h2 p hp, h2 q hq]
  · refine div_lt_div_of_pos_right (sub_lt_sub_right ?_ _) hc
    have h2 := Finset.single_le_sum (f := fun s => σ s y' - σ s y)
      (fun s _ => sub_nonneg.2 (hσ s ((le_add_of_le_of_nonneg hy hw.le).trans hy'))) hs
    simp only [Finset.sum_sub_distrib, h0 hy, h1 hy'] at h2
    linarith [(hE i y).2, (hE j y').1]
  · have h2 : σ p y = σ q y := by
      rcases hy with hy | hy
      · rw [h0 hy, h0 (hy.trans hpq)]
      · rw [h1 hy, h1 ((add_le_add hpq le_rfl).trans hy)]
    simp [E, h2]
  · refine div_lt_div_of_pos_right (sub_lt_sub_right ?_ _) hc
    simp [E, h0 hy', h1 hy]

/-- **A staircase** with given steps of width `w` that is zero at a given height. -/
theorem exists_staircase (A : Finset ℝ) {w : ℝ} (hw : 0 < w) (μ : ℝ) : ∃ Θ : ℝ → ℝ,
    ContDiff ℝ ∞ Θ ∧ Monotone Θ ∧ (∀ h, |Θ h| < 1 / 4) ∧ Θ μ = 0 ∧
      (∀ y, (∀ s ∈ A, w < |y - s|) → ∀ᶠ h in 𝓝 y, Θ h = Θ y) ∧
      ∀ s ∈ A, ∀ y y', y ≤ s → s + w ≤ y' → Θ y < Θ y' := by
  obtain rfl | ⟨p, hp⟩ := A.eq_empty_or_nonempty
  · exact ⟨0, contDiff_const, monotone_const, by simp, rfl, by simp, by simp⟩
  obtain ⟨Θ, h1, h2, h3, h4, h5, h6, -⟩ := exists_staircases A hw μ hp hp le_rfl
  refine ⟨Θ false, h1 _, h2 _, h3 _, h4, fun y hy => ?_, h6 _ _⟩
  have h7 : ∀ s ∈ A, ∀ᶠ h in 𝓝 y, h ≤ s ∧ y ≤ s ∨ s + w ≤ h ∧ s + w ≤ y := fun s hs => by
    rcases lt_abs.1 (hy s hs) with h | h
    · filter_upwards [eventually_gt_nhds (show s + w < y from lt_sub_iff_add_lt'.1 h)] with h' hh'
        using .inr ⟨hh'.le, le_sub_iff_add_le'.1 h.le⟩
    · filter_upwards [eventually_lt_nhds (show y < s by linarith)] with h' hh'
        using .inl ⟨hh'.le, by linarith⟩
  filter_upwards [(Filter.eventually_all_finset A).2 h7] with h hh using h5 _ _ _ hh

/-- **A periodic bump** about `a`. -/
theorem exists_periodicBump (a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : 5 * ρ < π) : ∃ W : ℝ → ℝ,
    ContDiff ℝ ∞ W ∧ (∀ u, W (u + 2 * π) = W u) ∧ (∀ u, W u ∈ Icc (0 : ℝ) 1) ∧
      (∀ u (j : ℤ), |u - (a + j * (2 * π))| < 2 * ρ → ∀ᶠ u' in 𝓝 u, W u' = 1) ∧
      ∀ u, (∀ j : ℤ, 5 * ρ < |u - (a + j * (2 * π))|) → ∀ᶠ u' in 𝓝 u, W u' = 0 := by
  have hlt : Real.cos (5 * ρ) < Real.cos (2 * ρ) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg zero_le_two hρ.le) hρ'.le
        (mul_lt_mul_of_pos_right (by norm_num) hρ)
  have hpos : 0 < Real.cos (2 * ρ) - Real.cos (5 * ρ) := sub_pos.2 hlt
  have hcont : Continuous fun u => Real.cos (u - a) :=
    Real.continuous_cos.comp (continuous_id.sub continuous_const)
  have hcos : ∀ u (j : ℤ), Real.cos (u - a) = Real.cos |u - (a + j * (2 * π))| := fun u j => by
    rw [Real.cos_abs, ← sub_sub, Real.cos_sub_int_mul_two_pi]
  refine ⟨fun u => Real.smoothTransition ((Real.cos (u - a) - Real.cos (5 * ρ)) /
    (Real.cos (2 * ρ) - Real.cos (5 * ρ))), ?_, fun u => ?_, fun u =>
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun u j hu => ?_,
      fun u hu => ?_⟩
  · exact Real.smoothTransition.contDiff.comp (((Real.contDiff_cos.comp
      (contDiff_id.sub contDiff_const)).sub contDiff_const).div_const _)
  · show Real.smoothTransition _ = Real.smoothTransition _
    rw [add_sub_right_comm, Real.cos_add_two_pi]
  · have h1 : Real.cos (2 * ρ) < Real.cos (u - a) := by
      rw [hcos u j]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _)
          ((mul_le_mul_of_nonneg_right (by norm_num) hρ.le).trans hρ'.le) hu
    filter_upwards [hcont.continuousAt.eventually_const_lt h1] with u' hu'
    exact Real.smoothTransition.one_of_one_le ((one_le_div hpos).2 (by linarith))
  · have h1 : Real.cos (u - a) < Real.cos (5 * ρ) := by
      rw [hcos u (round ((u - a) / (2 * π)))]
      refine Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) ?_ (hu _)
      have h2 := abs_sub_round ((u - a) / (2 * π))
      have h3 : u - (a + round ((u - a) / (2 * π)) * (2 * π)) =
          ((u - a) / (2 * π) - round ((u - a) / (2 * π))) * (2 * π) := by
        rw [sub_mul, div_mul_cancel₀ _ Real.two_pi_pos.ne', sub_sub]
      rw [h3, abs_mul, abs_of_pos Real.two_pi_pos]
      nlinarith [Real.pi_pos]
    filter_upwards [hcont.continuousAt.eventually_lt_const h1] with u' hu'
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hu'.le) hpos.le)

/-- A bound for the gaps of adjacent levels is one for all gaps. -/
theorem level_add_lt {N : ℕ} {l : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hl : ∀ i < N, l i + 2 * δ < l (i + 1)) {i j : ℕ} (hij : i < j) (hj : j ≤ N) :
    l i + 2 * δ < l j := by
  induction j, hij using Nat.le_induction with
  | base => exact hl i hj
  | succ j hij ih => linarith [ih (by omega), hl j hj]

/-- **A radius about regular levels** on which the height is injective and moves little. -/
theorem exists_radius_levels {t : ℝ → ℝ} (ht : Continuous t) (hper : ∀ u, t (u + 2 * π) = t u)
    {N : ℕ} {l : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hl : ∀ i < N, l i + 2 * δ < l (i + 1))
    (hd : ∀ i ≤ N, ∀ u, |t u - l i| ≤ δ → deriv t u ≠ 0) :
    ∃ R > 0, R < π ∧ (∀ u v, |u - v| ≤ R → |t u - t v| < δ / 2) ∧
      (∀ i ≤ N, ∀ a, t a = l i → InjOn t (Icc (a - R) (a + R))) ∧
      ∀ x y, (∃ i ≤ N, t x = l i) → (∃ i ≤ N, t y = l i) → |x - y| ≤ R → x = y := by
  obtain ⟨R, ⟨hRt, hRπ⟩, hR⟩ := (((eventually_forall_abs_sub_lt ht (fun u j =>
    Function.Periodic.sub_int_mul_eq hper j) (half_pos hδ)).and
      (eventually_lt_nhds Real.pi_pos)).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hinj : ∀ i ≤ N, ∀ a, t a = l i → InjOn t (Icc (a - R) (a + R)) := by
    intro i hi a ha
    have key : ∀ u ∈ Icc (a - R) (a + R), ∀ v ∈ Icc (a - R) (a + R), t u = t v → ¬ u < v := by
      intro u hu v hv huv h
      obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero h ht.continuousOn huv
      refine hd i hi c ?_ hc0
      rw [← ha]
      have h1 := hRt c a (abs_le.2 ⟨by linarith [hc.1, hu.1], sub_le_iff_le_add'.2
          (hc.2.le.trans hv.2)⟩)
      linarith
    intro u hu v hv huv
    exact le_antisymm (not_lt.1 (key v hv u hu huv.symm)) (not_lt.1 (key u hu v hv huv))
  refine ⟨R, hR, hRπ, hRt, hinj, ?_⟩
  rintro x y ⟨i, hi, hx⟩ ⟨j, hj, hy⟩ hxy
  have h1 := abs_lt.1 (hRt x y hxy)
  have h2 : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · linarith [level_add_lt hδ hl h hj, h1.1, h1.2]
    · exact h
    · linarith [level_add_lt hδ hl h hi, h1.1, h1.2]
  obtain ⟨h3, h4⟩ := abs_le.1 hxy
  exact hinj j hj y hy ⟨by linarith, sub_le_iff_le_add'.1 h4⟩ ⟨by linarith, by linarith⟩
    (hx.trans (h2 ▸ hy.symm))

/-- **A periodic set of separated numbers** is the range of a sequence. -/
theorem exists_sequence_of_separated {B : Set ℝ} (hB : ∀ x, ∀ n : ℤ, x + n * (2 * π) ∈ B ↔ x ∈ B)
    {x₀ : ℝ} (hx₀ : x₀ ∈ B) {ε : ℝ} (hε : 0 < ε) (h : ∀ x ∈ B, ∀ y ∈ B, x < y → x + ε ≤ y) :
    ∃ (m : ℕ) (b : ℤ → ℝ), 0 < m ∧ StrictMono b ∧ (∀ k, b (k + m) = b k + 2 * π) ∧ b 0 = x₀ ∧
      range b = B := by
  refine Knot.SpineModel.exists_periodic_sequence hB hx₀
    (.of_finite_image (f := fun x => ⌊x / ε⌋)
      ((finite_Icc ⌊x₀ / ε⌋ ⌊(x₀ + 2 * π) / ε⌋).subset ?_) ?_)
  · rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right hx.1 hε.le),
      Int.floor_mono (div_le_div_of_nonneg_right hx.2.le hε.le)⟩
  · have key : ∀ x ∈ B, ∀ y ∈ B, ⌊x / ε⌋ = ⌊y / ε⌋ → ¬ x < y := by
      intro x hx y hy hxy hlt
      have h1 := (abs_lt.1 (Int.abs_sub_lt_one_of_floor_eq_floor hxy)).1
      rw [← sub_div, lt_div_iff₀ hε] at h1
      linarith [h x hx y hy hlt]
    exact fun x hx y hy h => le_antisymm (not_lt.1 (key y hy.1 x hx.1 h.symm))
      (not_lt.1 (key x hx.1 y hy.1 h))

/-- A height between the lowest and the highest level lies between two adjacent ones. -/
theorem exists_adjacent_levels {l : ℕ → ℝ} {N : ℕ} {y : ℝ} (h0 : l 0 ≤ y) (hN : y < l N) :
    ∃ i < N, l i ≤ y ∧ y < l (i + 1) := by
  induction N with
  | zero => exact absurd hN h0.not_gt
  | succ N ih =>
    rcases lt_or_ge y (l N) with h | h
    · obtain ⟨i, hi, h1⟩ := ih h
      exact ⟨i, by omega, h1⟩
    · exact ⟨N, by omega, h, hN⟩

/-- **Equal values** of the height, moved towards a phase that grows over every level, belong to
adjacent levels. -/
theorem exists_common_slab {t Θ : ℝ → ℝ} {b r : ℤ → ℝ} {N : ℕ} {l : ℕ → ℝ} {δ w R : ℝ}
    (hw : 0 < w) (hwδ : w < δ / 2) (hr : ∀ u, t u ∈ Ioo (l 0 + δ) (l N - δ))
    (hΘ : ∀ i ≤ N, ∀ u u', t u ≤ l i → l i + w ≤ t u' → Θ u < Θ u')
    (hR : ∀ u v, |u - v| ≤ R → |t u - t v| < δ / 2) (hrR : ∀ k, 8 * r k ≤ R) {u u' x x' : ℝ}
    (hx : IsNear b r u x) (hx' : IsNear b r u' x') {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (h : (1 - θ) * t u + θ * Θ u = (1 - θ) * t u' + θ * Θ u') :
    ∃ i < N, t x ∈ Icc (l i - δ) (l (i + 1) + δ) ∧ t x' ∈ Icc (l i - δ) (l (i + 1) + δ) := by
  wlog huu : t u ≤ t u' generalizing u u' x x'
  · obtain ⟨i, hi, h1, h2⟩ := this hx' hx h.symm (le_of_not_ge huu)
    exact ⟨i, hi, h2, h1⟩
  have hδ : 0 < δ := by linarith
  have hmove : ∀ {u x}, IsNear b r u x → |t x - t u| < δ / 2 := by
    rintro u x (rfl | ⟨k, h1, h2⟩)
    · simpa using hδ
    · have h3 := abs_sub_le x (b k) u
      rw [abs_sub_comm (b k)] at h3
      exact hR x u (by linarith [hrR k])
  obtain ⟨i, hi, h1, h2⟩ := exists_adjacent_levels (l := l) (N := N) (y := t u)
    (by linarith [(hr u).1]) (by linarith [(hr u).2])
  have h3 : t u' < l (i + 1) + w := by
    by_contra h3
    have h4 := hΘ (i + 1) hi u u' h2.le (not_lt.1 h3)
    rcases hθ.1.eq_or_lt with rfl | h5
    · linarith
    · linarith [mul_pos h5 (sub_pos.2 h4), mul_nonneg (sub_nonneg.2 hθ.2) (sub_nonneg.2 huu)]
  have h4 := abs_lt.1 (hmove hx)
  have h5 := abs_lt.1 (hmove hx')
  exact ⟨i, hi, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **Nodes at regular levels** of a periodic height. -/
theorem exists_isNodes_levels {t : ℝ → ℝ} (ht : ContDiff ℝ ∞ t) (hper : ∀ u, t (u + 2 * π) = t u)
    {N : ℕ} {l : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hl : ∀ i < N, l i + 2 * δ < l (i + 1))
    (hr : ∀ u, t u ∈ Ioo (l 0 + δ) (l N - δ))
    (hd : ∀ i ≤ N, ∀ u, |t u - l i| ≤ δ → deriv t u ≠ 0) (h0 : ∃ i ≤ N, ∃ u, t u = l i) :
    ∃ m b r Θ W, IsNodes t {u | ∃ i ≤ N, |t u - l i| ≤ δ} m b r Θ W ∧
      IsSunkRoot {u | ∃ i ≤ N, |t u - l i| ≤ δ} m b r Θ W ∧
      ∀ u u' x x', IsNear b r u x → IsNear b r u' x' → ∀ θ ∈ Icc (0 : ℝ) 1,
        (1 - θ) * t u + θ * Θ u = (1 - θ) * t u' + θ * Θ u' →
          ∃ i < N, t x ∈ Icc (l i - δ) (l (i + 1) + δ) ∧
            t x' ∈ Icc (l i - δ) (l (i + 1) + δ) := by
  classical
  have hp : ∀ u (j : ℤ), t (u - j * (2 * π)) = t u := fun u j =>
    Function.Periodic.sub_int_mul_eq hper j
  have hp' : ∀ u (j : ℤ), t (u + j * (2 * π)) = t u := fun u j => by
    have h := hp u (-j)
    rwa [Int.cast_neg, neg_mul, sub_neg_eq_add] at h
  obtain ⟨i₀, hi₀, u₀, hu₀⟩ := h0
  obtain ⟨R, hR, hRπ, hRt, hinj, hsep⟩ := exists_radius_levels ht.continuous hper hδ hl hd
  obtain ⟨ρ, hρ, rfl⟩ : ∃ ρ, 0 < ρ ∧ R = 12 * ρ := ⟨R / 12, by positivity, by ring⟩
  -- the second step at the level `i₀`
  obtain ⟨h₀, hh₀, hh₀'⟩ := (((eventually_forall_exists_near ht.continuous hp (l i₀)
    (show 0 < ρ / 8 by positivity)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hh₀' : 0 < h₀ := hh₀'
  obtain ⟨u₁, hu₁, hu₁'⟩ : ∃ u₁, |t u₁ - l i₀| < h₀ ∧ u₁ ∈ Ioo u₀ (u₀ + ρ / 8) :=
    (((((ht.continuous.sub continuous_const).abs).continuousAt (x := u₀)).eventually_lt
      continuousAt_const (by simpa [hu₀] using hh₀')).filter_mono nhdsWithin_le_nhds |>.and
        (Ioo_mem_nhdsGT (by linarith))).exists
  obtain ⟨ρ', hρ', hu₁''⟩ : ∃ ρ', 0 < ρ' ∧ u₁ = u₀ + 12 * ρ' :=
    ⟨(u₁ - u₀) / 12, div_pos (sub_pos.2 hu₁'.1) (by norm_num), by ring⟩
  have hρρ : 96 * ρ' < ρ := by linarith [hu₁'.2]
  have hmono : StrictMonoOn t (Icc (u₀ - 12 * ρ) (u₀ + 12 * ρ)) ∨
      StrictAntiOn t (Icc (u₀ - 12 * ρ) (u₀ + 12 * ρ)) :=
    ht.continuous.continuousOn.strictMonoOn_of_injOn_Icc' (by linarith) (hinj i₀ hi₀ u₀ hu₀)
  -- the steps and their width
  let A : Finset ℝ := insert (t u₁) ((Finset.range (N + 1)).image l)
  have hlA : ∀ i ≤ N, l i ∈ A := fun i hi =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem l (Finset.mem_range.2 (by omega)))
  obtain ⟨w, ⟨hwA, hwδ⟩, hw⟩ := (((((Filter.eventually_all_finset A).2 fun s _ =>
    eventually_forall_exists_near ht.continuous hp s (show 0 < ρ' / 4 by positivity)).and
      (eventually_lt_nhds (half_pos hδ))).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hw : 0 < w := hw
  obtain ⟨Θ, hΘ, hΘm, hΘa, hΘ0, hΘc, hΘs⟩ := exists_staircase A hw (t (u₀ + ρ'))
  obtain ⟨W, hW, hWp, hWm, hW1, hW0⟩ := exists_periodicBump u₀ hρ (by linarith)
  -- the nodes and their radii
  let B : Set ℝ := {x | (∃ i ≤ N, t x = l i) ∨ ∃ j : ℤ, x = u₁ + j * (2 * π)}
  let rad (x : ℝ) : ℝ := if ∃ j : ℤ, x = u₀ + j * (2 * π) ∨ x = u₁ + j * (2 * π) then ρ' else ρ
  have hrad : ∀ x, ρ' ≤ rad x ∧ rad x ≤ ρ := fun x => by
    by_cases h : ∃ j : ℤ, x = u₀ + j * (2 * π) ∨ x = u₁ + j * (2 * π)
    · simp only [rad, if_pos h]
      exact ⟨le_rfl, by linarith⟩
    · simp only [rad, if_neg h]
      exact ⟨by linarith, le_rfl⟩
  have hradp : ∀ x (n : ℤ), rad (x + n * (2 * π)) = rad x := fun x n =>
    if_congr ⟨fun ⟨j, h⟩ => ⟨j - n, h.imp (fun h => by push_cast; linarith)
      fun h => by push_cast; linarith⟩, fun ⟨j, h⟩ => ⟨j + n, h.imp (fun h => by
        push_cast; linarith) fun h => by push_cast; linarith⟩⟩ rfl rfl
  have hanchor : ∀ x ∈ B, ∃ a, (∃ i ≤ N, t a = l i) ∧
      (x = a ∨ ∃ j : ℤ, a = u₀ + j * (2 * π) ∧ x = u₁ + j * (2 * π)) := by
    rintro x (h | ⟨j, hj⟩)
    · exact ⟨x, h, .inl rfl⟩
    · exact ⟨u₀ + j * (2 * π), ⟨i₀, hi₀, by rw [hp', hu₀]⟩, .inr ⟨j, rfl, hj⟩⟩
  have hnear : ∀ {x a : ℝ}, (x = a ∨ ∃ j : ℤ, a = u₀ + j * (2 * π) ∧ x = u₁ + j * (2 * π)) →
      a ≤ x ∧ x ≤ a + 12 * ρ' := by
    rintro x a (rfl | ⟨j, rfl, rfl⟩)
    · exact ⟨le_rfl, le_add_of_nonneg_right (mul_nonneg (by norm_num) hρ'.le)⟩
    · exact ⟨by linarith, by linarith⟩
  -- the zones are disjoint
  have hB : ∀ x ∈ B, ∀ y ∈ B, x < y → x + 5 * rad x < y - 5 * rad y := by
    intro x hx y hy hxy
    obtain ⟨a, ha, hxa⟩ := hanchor x hx
    obtain ⟨a', ha', hya⟩ := hanchor y hy
    have h1 := hnear hxa
    have h2 := hnear hya
    by_cases haa : a = a'
    · subst haa
      have h3 : ∃ j : ℤ, a = u₀ + j * (2 * π) ∧ y = u₁ + j * (2 * π) ∧ x = a := by
        rcases hya with rfl | ⟨j, h3, h4⟩
        · exact absurd hxy h1.1.not_gt
        · rcases hxa with rfl | ⟨j', h5, h6⟩
          · exact ⟨j, h3, h4, rfl⟩
          · have h7 : x = y := by linarith
            exact absurd h7 hxy.ne
      obtain ⟨j, h3, h4, rfl⟩ := h3
      have h5 : rad x = ρ' := if_pos ⟨j, .inl h3⟩
      have h6 : rad y = ρ' := if_pos ⟨j, .inr h4⟩
      rw [h5, h6, h3, h4, hu₁'']
      linarith
    · have h3 : 12 * ρ < |a - a'| := not_le.1 fun h => haa (hsep a a' ha ha' h)
      have h4 := hrad x
      have h5 := hrad y
      rcases lt_abs.1 h3 with h6 | h6 <;> linarith
  have hself : ∀ x ∈ B, ∀ u, |u - x| = rad x → ∀ y ∈ B, rad y / 4 ≤ |u - y| := by
    intro x hx u hu y hy
    have h1 := hrad x
    have h2 := hrad y
    rcases lt_trichotomy x y with h | rfl | h
    · have h3 := hB x hx y hy h
      have h4 := (abs_le.1 hu.le).2
      exact le_abs.2 (.inr (by linarith))
    · rw [hu]
      exact div_le_self (hρ'.le.trans h1.1) (by norm_num)
    · have h3 := hB y hy x hx h
      have h4 := (abs_le.1 hu.le).1
      exact le_abs.2 (.inl (by linarith))
  -- off the nodes the height is far from the steps
  have hinj₀ : ∀ x y, |x - u₀| ≤ 12 * ρ → |y - u₀| ≤ 12 * ρ → t x = t y → x = y := by
    intro x y hx hy h
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    obtain ⟨h3, h4⟩ := abs_le.1 hy
    exact hinj i₀ hi₀ u₀ hu₀ ⟨by linarith, sub_le_iff_le_add'.1 h2⟩
        ⟨by linarith, sub_le_iff_le_add'.1 h4⟩ h
  have hu₁R : |u₁ - u₀| ≤ 12 * ρ := abs_le.2 ⟨by linarith, by linarith⟩
  have htu₁ : t u₁ ≠ l i₀ := fun h => by
    have h1 := hinj₀ u₁ u₀ hu₁R (by simpa using hR.le) (h.trans hu₀.symm)
    linarith
  have hoff : ∀ u, (∀ x ∈ B, rad x / 4 ≤ |u - x|) → ∀ s ∈ A, w < |t u - s| := by
    intro u hu s hs
    by_contra h
    obtain ⟨v, hv, huv⟩ := hwA s hs u (not_lt.1 h)
    rcases Finset.mem_insert.1 hs with rfl | hs
    · obtain ⟨b, hb, hvb⟩ := hh₀ v (by rw [hv]; exact hu₁.le)
      have h1 := abs_sub_le u v b
      by_cases h2 : ∃ j : ℤ, b = u₀ + j * (2 * π)
      · obtain ⟨j, rfl⟩ := h2
        have h3 := hinj₀ (v - j * (2 * π)) u₁ (by rw [sub_sub, add_comm]; linarith) hu₁R
          (by rw [hp, hv])
        have h4 := hu v (.inr ⟨j, le_antisymm (sub_le_iff_le_add.1 h3.le)
            (le_sub_iff_add_le.1 h3.ge)⟩)
        exact huv.not_ge ((div_le_div_of_nonneg_right (hrad v).1 (by norm_num)).trans h4)
      · have h3 : rad b = ρ := if_neg fun ⟨j, hj⟩ => hj.elim (fun hj => h2 ⟨j, hj⟩) fun hj => by
          rw [hj, hp'] at hb
          exact htu₁ hb
        have h4 := hu b (.inl ⟨i₀, hi₀, hb⟩)
        rw [h3] at h4
        linarith
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
      have h4 := hu v (.inl ⟨i, by rw [Finset.mem_range] at hi; omega, hv⟩)
      exact huv.not_ge ((div_le_div_of_nonneg_right (hrad v).1 (by norm_num)).trans h4)
  -- the nodes in order
  obtain ⟨m, b, hm, hb, hbm, hb0, hbB⟩ := exists_sequence_of_separated (B := B)
    (fun x n => or_congr (by rw [hp']) ⟨fun ⟨j, h⟩ => ⟨j - n, by push_cast; linarith⟩,
      fun ⟨j, h⟩ => ⟨j + n, by push_cast; linarith⟩⟩) (.inl ⟨i₀, hi₀, hu₀⟩) hρ'
    fun x hx y hy h => by linarith [hB x hx y hy h, (hrad x).1, (hrad y).1]
  have hbmem : ∀ k, b k ∈ B := fun k => hbB ▸ mem_range_self k
  have hbj : ∀ k (j : ℤ), b (k + j * m) = b k + j * (2 * π) := fun k j => by
    induction j using Int.induction_on with
    | zero => simp
    | succ j ih => rw [add_mul, one_mul, ← add_assoc, hbm, ih]; push_cast; ring
    | pred j ih =>
      have h := hbm (k + (-(j : ℤ) - 1) * m)
      rw [show k + (-(j : ℤ) - 1) * m + m = k + -(j : ℤ) * m by ring, ih] at h
      push_cast at h ⊢
      linarith
  have hb1 : b 1 = u₁ := by
    obtain ⟨k, hk⟩ : u₁ ∈ range b := hbB ▸ .inr ⟨0, by simp⟩
    have h1 : 0 < k := hb.lt_iff_lt.1 (by rw [hb0, hk]; exact hu₁'.1)
    by_contra h
    have h2 : 1 < k := lt_of_le_of_ne (by omega) fun h' => h (h' ▸ hk)
    have h3 := hB _ (hbmem 0) _ (hbmem 1) (hb one_pos)
    have h4 := hB _ (hbmem 1) _ (hbmem k) (hb h2)
    rw [hb0] at h3
    rw [hk] at h4
    linarith [(hrad u₀).1, (hrad (b 1)).1, (hrad u₁).1]
  have hr0 : rad u₀ = ρ' := if_pos ⟨0, .inl (by simp)⟩
  have hr1 : rad u₁ = ρ' := if_pos ⟨0, .inr (by simp)⟩
  refine ⟨m, b, fun k => rad (b k), Θ ∘ t, W, ⟨hm, hbm, fun k => ?_,
    fun k => hρ'.trans_le (hrad _).1, fun k => hB _ (hbmem k) _ (hbmem _) (hb (lt_add_one k)),
    fun k u hu => ?_, hΘ.comp ht, fun u => congrArg Θ (hper u), fun u => ?_, fun u => hΘa _,
    fun u hu => ht.continuous.continuousAt.eventually (hΘc _ (hoff u ?_)), fun k => ?_, hW, hWp,
    hWm, fun u hu => ?_, fun k u hu => ?_⟩, ⟨?_, fun k hk => ?_, fun u hu => ?_⟩, ?_⟩
  · have h := hradp (b k) 1
    rwa [Int.cast_one, one_mul, ← hbm] at h
  · obtain ⟨a, ⟨i, hi, ha⟩, hxa⟩ := hanchor _ (hbmem k)
    obtain ⟨h1, h2⟩ := hnear hxa
    obtain ⟨h3, h4⟩ := abs_le.1 hu
    have h5 := (hrad (b k)).2
    have h6 := hRt u a (abs_le.2 ⟨by linarith, by linarith⟩)
    exact ⟨i, hi, by rw [← ha]; linarith⟩
  · rw [((hΘ.differentiable (by simp) _).hasDerivAt.comp u
      (ht.differentiable (by simp) u).hasDerivAt).deriv, mul_assoc]
    exact mul_nonneg hΘm.deriv_nonneg (mul_self_nonneg _)
  · intro x hx
    obtain ⟨k, rfl⟩ := hbB.symm ▸ hx
    exact hu k
  · have hx := hbmem k
    set x := b k
    have h1 := hrad x
    have hs : t x ∈ A := by
      rcases hx with ⟨i, hi, h⟩ | ⟨j, h⟩
      · exact h ▸ hlA i hi
      · rw [h, hp']
        exact Finset.mem_insert_self _ _
    have h2 := hoff (x - rad x) (hself x hx _ (by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos (hρ'.trans_le h1.1)])) _ hs
    have h3 := hoff (x + rad x) (hself x hx _ (by
      rw [add_sub_cancel_left, abs_of_pos (hρ'.trans_le h1.1)])) _ hs
    obtain ⟨a, ⟨i, hi, ha⟩, hxa⟩ := hanchor x hx
    obtain ⟨h4, h5⟩ := hnear hxa
    have hl : x - rad x ∈ Icc (x - rad x) (x + rad x) := ⟨le_rfl, by linarith⟩
    have hm : x ∈ Icc (x - rad x) (x + rad x) :=
        ⟨sub_le_self _ (hρ'.le.trans h1.1), le_add_of_nonneg_right
        (hρ'.le.trans h1.1)⟩
    have hr : x + rad x ∈ Icc (x - rad x) (x + rad x) := ⟨by linarith, le_rfl⟩
    rcases ht.continuous.continuousOn.strictMonoOn_of_injOn_Icc' (by linarith)
      ((hinj i hi a ha).mono (Icc_subset_Icc (by linarith) (by linarith) :
        Icc (x - rad x) (x + rad x) ⊆ _)) with h | h
    · have h6 := h hl hm (sub_lt_self _ (hρ'.trans_le h1.1))
      have h7 := h hm hr (lt_add_of_pos_right _ (hρ'.trans_le h1.1))
      rw [abs_of_pos (sub_pos.2 h7)] at h3
      exact (hΘs _ hs _ _ h6.le (le_sub_iff_add_le'.1 h3.le)).ne
    · have h6 := h hl hm (sub_lt_self _ (hρ'.trans_le h1.1))
      have h7 := h hm hr (lt_add_of_pos_right _ (hρ'.trans_le h1.1))
      rw [abs_of_pos (sub_pos.2 h6)] at h2
      exact (hΘs _ hs _ _ h7.le (le_sub_iff_add_le'.1 h2.le)).ne'
  · refine hW0 u fun j => ?_
    by_contra h
    have h1 := hRt u (u₀ + j * (2 * π)) (by linarith)
    rw [hp', hu₀] at h1
    exact hu ⟨i₀, hi₀, by linarith⟩
  · by_cases h : ∃ j : ℤ, b k = u₀ + j * (2 * π) ∨ b k = u₁ + j * (2 * π)
    · have h1 : rad (b k) = ρ' := if_pos h
      obtain ⟨j, hj⟩ := h
      rw [h1] at hu
      have h2 := abs_le.1 hu
      have h3 := hW1 u j (abs_lt.2 (by rcases hj with h | h <;> constructor <;> linarith))
      exact h3.mono fun u' h => h.trans h3.self_of_nhds.symm
    · have h3 := hW0 u fun j => by
        by_contra h'
        have h4 := (hrad (b k)).2
        have h5 := abs_sub_le (b k) u (u₀ + j * (2 * π))
        rw [abs_sub_comm (b k) u] at h5
        refine h ⟨j, .inl (hsep _ _ ?_ ⟨i₀, hi₀, by rw [hp', hu₀]⟩ (by linarith))⟩
        exact (hbmem k).resolve_right fun ⟨j, hj⟩ => h ⟨j, .inr hj⟩
      exact h3.mono fun u' h => h.trans h3.self_of_nhds.symm
  · show Θ (t (b 0 + rad (b 0))) = 0
    rw [hb0, hr0, hΘ0]
  · -- the heights lie on one side of every step
    have hx := hbmem k
    have h1 := hrad (b k)
    set v := b k + rad (b k)
    have hself' := hself (b k) hx v (by
      rw [add_sub_cancel_left, abs_of_pos (hρ'.trans_le h1.1)])
    have hv := hoff v hself'
    have hμ := hoff (u₀ + ρ') (hself u₀ (.inl ⟨i₀, hi₀, hu₀⟩) _ (by
      rw [add_sub_cancel_left, abs_of_pos hρ', hr0]))
    have hside : ∀ s ∈ A, t v < s ↔ t (u₀ + ρ') < s := fun s hs => by
      have h2 := hv s hs
      have h3 := hμ s hs
      constructor <;> intro h <;> by_contra h'
      · rw [abs_of_nonneg (sub_nonneg.2 (not_lt.1 h'))] at h3
        have h4 := hΘs s hs _ _ h.le (le_sub_iff_add_le'.1 h3.le : s + w ≤ t (u₀ + ρ'))
        exact h4.ne (hk.trans hΘ0.symm)
      · rw [abs_of_nonneg (sub_nonneg.2 (not_lt.1 h'))] at h2
        have h4 := hΘs s hs _ _ h.le (le_sub_iff_add_le'.1 h2.le : s + w ≤ t v)
        exact h4.ne (hΘ0.trans hk.symm)
    have hs₀ := hside _ (hlA i₀ hi₀)
    have hs₁ := hside _ (Finset.mem_insert_self (t u₁) _)
    have hm₀ : u₀ ∈ Icc (u₀ - 12 * ρ) (u₀ + 12 * ρ) := ⟨by linarith, by linarith⟩
    have hm : u₀ + ρ' ∈ Icc (u₀ - 12 * ρ) (u₀ + 12 * ρ) := ⟨by linarith, by linarith⟩
    have hm₁ : u₁ ∈ Icc (u₀ - 12 * ρ) (u₀ + 12 * ρ) := ⟨by linarith, by linarith⟩
    have hlt := hv _ (hlA i₀ hi₀)
    have hlt' := hv _ (Finset.mem_insert_self (t u₁) _)
    -- the height lies between the two steps
    have hbetween : t u₀ < t v ∧ t v < t u₁ ∨ t u₁ < t v ∧ t v < t u₀ := by
      rw [hu₀]
      rcases hmono with h | h
      · have h2 := h hm₀ hm (lt_add_of_pos_right _ hρ')
        have h3 := h hm hm₁ (by linarith)
        rw [hu₀] at h2
        have h4 := not_lt.1 fun h => h2.not_gt (hs₀.1 h)
        rw [abs_of_nonneg (sub_nonneg.2 h4)] at hlt
        exact .inl ⟨by linarith, hs₁.2 h3⟩
      · have h2 := h hm₀ hm (lt_add_of_pos_right _ hρ')
        have h3 := h hm hm₁ (by linarith)
        rw [hu₀] at h2
        have h4 := not_lt.1 fun h => h3.not_gt (hs₁.1 h)
        rw [abs_of_nonneg (sub_nonneg.2 h4)] at hlt'
        exact .inr ⟨by linarith, hs₀.2 h2⟩
    obtain ⟨c, hc, hvc⟩ := hh₀ v (by
      rw [hu₀] at hbetween
      obtain ⟨h2, h3⟩ := abs_lt.1 hu₁
      rcases hbetween with h | h <;> exact abs_le.2 ⟨by linarith, by linarith⟩)
    obtain ⟨j, rfl⟩ : ∃ j : ℤ, c = u₀ + j * (2 * π) := by
      by_contra h
      have h2 : rad c = ρ := if_neg fun ⟨j, hj⟩ => hj.elim (fun hj => h ⟨j, hj⟩) fun hj => by
        rw [hj, hp'] at hc
        exact htu₁ hc
      have h3 := hself' c (.inl ⟨i₀, hi₀, hc⟩)
      rw [h2] at h3
      linarith
    have hk' := hbj k (-j)
    have hv' : t (v - j * (2 * π)) = t v := hp v j
    have hvm : v - j * (2 * π) ∈ Icc (u₀ - 12 * ρ) (u₀ + 12 * ρ) := by
      obtain ⟨h2, h3⟩ := abs_lt.1 hvc
      exact ⟨by linarith, by linarith⟩
    have hvu : u₀ < v - j * (2 * π) ∧ v - j * (2 * π) < u₁ := by
      rw [← hv'] at hbetween
      rcases hmono with h | h
      · rw [h.lt_iff_lt hm₀ hvm, h.lt_iff_lt hvm hm₁, h.lt_iff_lt hm₁ hvm,
          h.lt_iff_lt hvm hm₀] at hbetween
        exact hbetween.elim id fun h => absurd (h.1.trans h.2) (by linarith)
      · rw [h.lt_iff_gt hm₀ hvm, h.lt_iff_gt hvm hm₁, h.lt_iff_gt hm₁ hvm,
          h.lt_iff_gt hvm hm₀] at hbetween
        exact hbetween.elim (fun h => absurd (h.2.trans h.1) (by linarith)) fun h => ⟨h.2, h.1⟩
    have hv'' : v - j * (2 * π) = b (k + -j * m) + rad (b (k + -j * m)) := by
      rw [hk', hradp]
      push_cast
      ring
    have hk0 : k + -j * m = 0 := by
      rcases lt_trichotomy (k + -j * m) 0 with h | h | h
      · have h2 := hB _ (hbmem _) _ (hbmem 0) (hb h)
        have h3 := hrad (b (k + -j * m))
        rw [hb0, hr0] at h2
        linarith [hvu.1]
      · exact h
      · have h2 := hb.monotone (show 1 ≤ k + -j * m by omega)
        have h3 := hrad (b (k + -j * m))
        rw [hb1] at h2
        linarith [hvu.2]
    exact ⟨j, by linarith⟩
  · rw [hb0, hb1, hr0, hr1] at hu
    have h1 := hRt u u₀ (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    rw [hu₀] at h1
    refine ⟨⟨i₀, hi₀, by linarith⟩, (hW1 u 0 ?_).self_of_nhds⟩
    rw [Int.cast_zero, zero_mul, add_zero]
    exact abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · exact fun u u' x x' hx hx' θ hθ h => exists_common_slab hw hwδ hr
      (fun i hi u u' => hΘs _ (hlA i hi) _ _) hRt (fun k => by linarith [(hrad (b k)).2])
      hx hx' hθ h

end FurtherProofs.ContactClass
