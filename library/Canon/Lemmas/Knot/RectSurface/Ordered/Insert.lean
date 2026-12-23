/-
Turning times of rectilinear curves.
-/
import Canon.Lemmas.Knot.RectSurface.Rail
import Mathlib.Analysis.Calculus.Darboux

/-!
# Rails from turning times

A curve whose plane velocity is vertical and nonzero between the times `τ (2 q)`, `τ (2 q + 1)` and
horizontal and nonzero in the other gaps, rising at even times and falling at odd ones, has a rail
with these times (`Knot.SpineModel.Turns.exists_rail`).  Two more times inside one gap make a new
sequence of times in which the piece between them has the other kind
(`Knot.SpineModel.exists_insert`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel

/-- The times `τ`, of period `2 m`, are the turning times of the curve `c`. -/
structure Turns (m : ℕ) (τ : ℤ → ℝ) (c : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  pos : 0 < m
  strictMono : StrictMono τ
  period : ∀ i, τ (i + 2 * m) = τ i + 2 * π
  vertical : ∀ i : ℤ, i % 2 = 0 → ∀ θ ∈ Ioo (τ i) (τ (i + 1)),
    deriv c θ 0 = 0 ∧ deriv c θ 1 ≠ 0
  horizontal : ∀ i : ℤ, i % 2 = 1 → ∀ θ ∈ Ioo (τ i) (τ (i + 1)),
    deriv c θ 1 = 0 ∧ deriv c θ 0 ≠ 0
  up : ∀ i : ℤ, i % 2 = 0 → 0 < deriv c (τ i) 2
  down : ∀ i : ℤ, i % 2 = 1 → deriv c (τ i) 2 < 0

/-- Times that repeat after one period repeat after every multiple of it. -/
theorem turnTimes_add_int {m : ℕ} {τ : ℤ → ℝ} (hper : ∀ i, τ (i + 2 * m) = τ i + 2 * π)
    (l n : ℤ) : τ (l + n * (2 * m)) = τ l + n * (2 * π) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show l + ((n : ℤ) + 1) * (2 * m) = l + n * (2 * m) + 2 * m by ring, hper, ih]
    push_cast
    ring
  | pred n ih =>
    have h1 := hper (l + (-(n : ℤ) - 1) * (2 * m))
    rw [show l + (-(n : ℤ) - 1) * (2 * m) + 2 * m = l + -(n : ℤ) * (2 * m) by ring, ih] at h1
    push_cast at h1 ⊢
    linarith

/-- A function with derivative zero inside an interval has at its points the value at the left
end. -/
theorem coord_eq_left {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : Differentiable ℝ c) {l u : ℝ}
    (i : Fin 3) (h : ∀ θ ∈ Ioo l u, deriv c θ i = 0) {θ : ℝ} (hθ : θ ∈ Icc l u) :
    c θ i = c l i := by
  rcases hθ.1.eq_or_lt with rfl | hlt
  · rfl
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope (fun x => c x i) (fun x => deriv c x i) hlt
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hc.continuous).continuousOn
    fun x _ => Rail.hasDerivAt_coord (hc x) i
  rw [h s ⟨hs.1, hs.2.trans_le hθ.2⟩, eq_comm, div_eq_zero_iff] at he
  rcases he with he | he
  · exact sub_eq_zero.1 he
  · linarith

/-- A derivative without zeros has the sign of the increase. -/
theorem increase_mul_deriv_pos {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : Differentiable ℝ c)
    {l u : ℝ} (i : Fin 3) (h : ∀ θ ∈ Ioo l u, deriv c θ i ≠ 0) {θ : ℝ} (hθ : θ ∈ Ioo l u) :
    0 < (c u i - c l i) * deriv c θ i := by
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope (fun x => c x i) (fun x => deriv c x i)
    (hθ.1.trans hθ.2) ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hc.continuous).continuousOn
    fun x _ => Rail.hasDerivAt_coord (hc x) i
  have e : c u i - c l i = deriv c s i * (u - l) := by
    rw [he, div_mul_cancel₀ _ (sub_ne_zero.2 (hθ.1.trans hθ.2).ne')]
  have hlu : 0 < u - l := by linarith [hθ.1, hθ.2]
  rw [e]
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo l u)
    (fun x _ => (Rail.hasDerivAt_coord (hc x) i).hasDerivWithinAt) h with hn | hp
  · nlinarith [mul_pos_of_neg_of_neg (hn s hs) (hn θ hθ)]
  · exact mul_pos (mul_pos (hp s hs) hlu) (hp θ hθ)

/-- A curve with turning times has a rail with these times. -/
theorem Turns.exists_rail {m : ℕ} {τ : ℤ → ℝ} {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : Turns m τ c) (hc : Differentiable ℝ c) (hp : Periodic c (2 * π)) :
    ∃ r : Rail, r.m = m ∧ r.τ = τ ∧ r.IsRailOf c := by
  have hper : ∀ q : ℤ, τ (2 * (q + m)) = τ (2 * q) + 2 * π ∧
      τ (2 * (q + m) + 1) = τ (2 * q + 1) + 2 * π := fun q => by
    constructor <;> rw [← h.period] <;> congr 1 <;> ring
  have hV : ∀ q : ℤ, ∀ θ ∈ Icc (τ (2 * q)) (τ (2 * q + 1)), c θ 0 = c (τ (2 * q)) 0 :=
    fun q θ hθ => coord_eq_left hc 0 (fun x hx => (h.vertical (2 * q) (by omega) x hx).1) hθ
  have hH : ∀ q : ℤ, ∀ θ ∈ Icc (τ (2 * q + 1)) (τ (2 * q + 2)),
      c θ 1 = c (τ (2 * q + 1)) 1 := fun q θ hθ => coord_eq_left hc 1 (fun x hx =>
    (h.horizontal (2 * q + 1) (by omega) x
      (by rwa [show 2 * q + 1 + 1 = 2 * q + 2 by ring])).1) hθ
  refine ⟨⟨m, τ, fun q => c (τ (2 * q)) 0, fun q => c (τ (2 * q + 1)) 1⟩, rfl, rfl,
    { pos := h.pos
      strictMono := h.strictMono
      period := h.period
      periodic_X := fun q => by simp only [(hper q).1, hp _]
      periodic_Y := fun q => by simp only [(hper q).2, hp _]
      vertical := hV
      horizontal := hH
      deriv_vertical := fun q θ hθ => ?_
      deriv_horizontal := fun q θ hθ => ?_
      up := fun q => h.up _ (by omega)
      down := fun q => h.down _ (by omega) }⟩
  · have e : c (τ (2 * (q - 1) + 1)) 1 = c (τ (2 * q)) 1 :=
      ((hH (q - 1) (τ (2 * q)) ⟨h.strictMono.monotone (by omega),
        h.strictMono.monotone (by omega)⟩)).symm
    show 0 < (c (τ (2 * q + 1)) 1 - c (τ (2 * (q - 1) + 1)) 1) * _
    rw [e]
    exact increase_mul_deriv_pos hc 1 (fun x hx => (h.vertical (2 * q) (by omega) x hx).2) hθ
  · have e : c (τ (2 * q + 1)) 0 = c (τ (2 * q)) 0 :=
      hV q _ (right_mem_Icc.2 (h.strictMono.monotone (by omega)))
    show 0 < (c (τ (2 * (q + 1))) 0 - c (τ (2 * q)) 0) * _
    rw [show 2 * (q + 1) = 2 * q + 2 by ring, ← e]
    refine increase_mul_deriv_pos hc 0 (fun x hx => (h.horizontal (2 * q + 1) (by omega) x ?_).2) hθ
    rwa [show 2 * q + 1 + 1 = 2 * q + 2 by ring]

/-- The times of a rail are turning times. -/
theorem Rail.IsRailOf.turns {r : Rail} {c : ℝ → EuclideanSpace ℝ (Fin 3)} (h : r.IsRailOf c)
    (hc : Differentiable ℝ c) : Turns r.m r.τ c where
  pos := h.pos
  strictMono := h.strictMono
  period := h.period
  vertical i hi θ hθ := by
    obtain ⟨q, rfl⟩ : ∃ q, i = 2 * q := ⟨i / 2, by omega⟩
    refine ⟨?_, fun h0 => ?_⟩
    · exact ((Rail.hasDerivAt_coord (hc θ) 0).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hθ.1 hθ.2)
          fun s hs => (h.vertical q s (Ioo_subset_Icc_self hs)).symm)).unique
        (hasDerivAt_const θ (r.X q))
    · simpa [h0] using h.deriv_vertical q θ hθ
  horizontal i hi θ hθ := by
    obtain ⟨q, rfl⟩ : ∃ q, i = 2 * q + 1 := ⟨i / 2, by omega⟩
    rw [show 2 * q + 1 + 1 = 2 * q + 2 by ring] at hθ
    refine ⟨?_, fun h0 => ?_⟩
    · exact ((Rail.hasDerivAt_coord (hc θ) 1).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hθ.1 hθ.2)
          fun s hs => (h.horizontal q s (Ioo_subset_Icc_self hs)).symm)).unique
        (hasDerivAt_const θ (r.Y q))
    · simpa [h0] using h.deriv_horizontal q θ hθ
  up i hi := by
    obtain ⟨q, rfl⟩ : ∃ q, i = 2 * q := ⟨i / 2, by omega⟩
    exact h.up q
  down i hi := by
    obtain ⟨q, rfl⟩ : ∃ q, i = 2 * q + 1 := ⟨i / 2, by omega⟩
    exact h.down q

/-- **Two more times in a gap.** -/
theorem exists_insert {m : ℕ} {τ : ℤ → ℝ} (hm : 0 < m) (hτ : StrictMono τ)
    (hper : ∀ i, τ (i + 2 * m) = τ i + 2 * π) {i : ℤ} {u v : ℝ} (hu : τ i < u) (huv : u < v)
    (hv : v < τ (i + 1)) :
    ∃ τ' : ℤ → ℝ, StrictMono τ' ∧
      (∀ j, τ' (j + 2 * (m + 1 : ℕ)) = τ' j + 2 * π) ∧
      (∀ j, (∃ l, j % 2 = l % 2 ∧ τ' j = τ l) ∨
        ∃ n : ℤ, j % 2 ≠ i % 2 ∧ τ' j = u + n * (2 * π) ∨
          j % 2 = i % 2 ∧ τ' j = v + n * (2 * π)) ∧
      (∀ j, ∀ θ ∈ Ioo (τ' j) (τ' (j + 1)),
        (∃ l, j % 2 = l % 2 ∧ θ ∈ Ioo (τ l) (τ (l + 1)) ∧
          ∀ n : ℤ, θ + n * (2 * π) ∉ Icc u v) ∨
        ∃ n : ℤ, j % 2 ≠ i % 2 ∧ θ + n * (2 * π) ∈ Ioo u v) ∧
      ∀ γ, γ ≤ u - τ i → γ ≤ τ (i + 1) - v → (∀ l, γ ≤ τ (l + 2) - τ l) →
        ∀ j, γ ≤ τ' (j + 2) - τ' j := by
  let M : ℤ := 2 * (m + 1 : ℕ)
  have hM : 0 < M := by simp only [M]; omega
  have hMeq : M = 2 * m + 2 := by simp only [M]; omega
  let val : ℤ → ℝ := fun t => if t = 0 then τ i else if t = 1 then u else if t = 2 then v
    else τ (i + t - 2)
  let σ : ℤ → ℝ := fun j => val ((j - i) % M) + ((j - i) / M : ℤ) * (2 * π)
  have hperZ := turnTimes_add_int hper
  have hσ : ∀ t n : ℤ, 0 ≤ t → t ≤ M → σ (i + n * M + t) = val t + n * (2 * π) := fun t n h0 h1 =>
    by
    rcases h1.lt_or_eq with h1 | rfl
    · have e : i + n * M + t - i = t + n * M := by ring
      simp only [σ, e, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 h1,
        Int.add_mul_ediv_right t n hM.ne', Int.ediv_eq_zero_of_lt h0 h1, zero_add]
    · have e : i + n * M + M - i = (n + 1) * M := by ring
      have e1 : ((n + 1) * M) % M = 0 := Int.mul_emod_left _ _
      have e2 : ((n + 1) * M) / M = n + 1 := Int.mul_ediv_cancel _ hM.ne'
      have v0 : val 0 = τ i := if_pos rfl
      have vM : val M = τ i + 2 * π := by
        simp only [val]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), ← hper]
        congr 1
        omega
      show val ((i + n * M + M - i) % M) + (((i + n * M + M - i) / M : ℤ) : ℝ) * (2 * π) = _
      rw [e, e1, e2, v0, vM]
      push_cast
      ring
  have hdec : ∀ j, ∃ t n : ℤ, 0 ≤ t ∧ t < M ∧ j = i + n * M + t := fun j =>
    ⟨(j - i) % M, (j - i) / M, Int.emod_nonneg _ hM.ne', Int.emod_lt_of_pos _ hM, by
      linarith [Int.emod_add_mul_ediv (j - i) M]⟩
  have hpar : ∀ t n : ℤ, (i + n * M + t) % 2 = (i + t) % 2 := fun t n => by
    rw [hMeq, show i + n * (2 * (m : ℤ) + 2) + t = i + t + n * (m + 1) * 2 by ring,
      Int.add_mul_emod_self_right]
  have hpar' : ∀ l n : ℤ, (l + n * (2 * m)) % 2 = l % 2 := fun l n => by
    rw [show l + n * (2 * (m : ℤ)) = l + n * m * 2 by ring, Int.add_mul_emod_self_right]
  have hstep : ∀ t, 0 ≤ t → t < M → val t < val (t + 1) := fun t h0 h1 => by
    simp only [val]
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t) with rfl | rfl | rfl | h3
    · simpa using hu
    · simpa using huv
    · simpa [show i + 3 - 2 = i + 1 by ring] using hv
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega)]
      exact hτ (by omega)
  have hmono : StrictMono σ := by
    refine strictMono_int_of_lt_succ fun j => ?_
    obtain ⟨t, n, h0, h1, rfl⟩ := hdec j
    rw [add_assoc (i + n * M), hσ t n h0 h1.le, hσ (t + 1) n (by omega) (by omega)]
    linarith [hstep t h0 h1]
  have hin : ∀ t, 0 ≤ t → t < M → ∀ θ ∈ Ioo (val t) (val (t + 1)),
      (∃ l, (i + t) % 2 = l % 2 ∧ θ ∈ Ioo (τ l) (τ (l + 1)) ∧
        ∀ n : ℤ, θ + n * (2 * π) ∉ Icc u v) ∨ (i + t) % 2 ≠ i % 2 ∧ θ ∈ Ioo u v := by
    intro t h0 h1 θ hθ
    have hout : ∀ (n : ℤ) (x : ℝ), τ (i + n * (2 * m)) ≤ x + n * (2 * π) →
        x + n * (2 * π) ≤ τ (i + n * (2 * m) + 1) → τ i ≤ x ∧ x ≤ τ (i + 1) := fun n x a b => by
      rw [hperZ] at a
      rw [show i + n * (2 * (m : ℤ)) + 1 = i + 1 + n * (2 * m) by ring, hperZ] at b
      exact ⟨by linarith, by linarith⟩
    have key : ∀ l, θ ∈ Ioo (τ l) (τ (l + 1)) → (∀ n : ℤ, θ + n * (2 * π) ∈ Icc u v →
        n = 0 ∧ θ ∈ Icc u v ∧ l = i) := fun l hl n hn => by
      have e1 : τ (i - n * (2 * m)) < θ := by
        rw [show i - n * (2 * (m : ℤ)) = i + -n * (2 * m) by ring, hperZ]
        push_cast
        linarith [hn.1]
      have e2 : θ < τ (i - n * (2 * m) + 1) := by
        rw [show i - n * (2 * (m : ℤ)) + 1 = i + 1 + -n * (2 * m) by ring, hperZ]
        push_cast
        linarith [hn.2]
      have a1 := hτ.lt_iff_lt.1 (hl.1.trans e2)
      have a2 := hτ.lt_iff_lt.1 (e1.trans hl.2)
      have hl' : l = i - n * (2 * m) := by omega
      refine (?_ : n = 0 ∧ θ + n * (2 * π) ∈ Icc u v).elim fun hn0 hn' =>
        ⟨hn0, by simpa [hn0] using hn', by simpa [hn0] using hl'⟩
      refine ⟨?_, hn⟩
      by_contra hne
      have hrange : i ≤ l ∧ l < i + 2 * m := by
        have ev : val 0 ≤ val t ∧ val (t + 1) ≤ val M := by
          have hm' : StrictMono σ := hmono
          have a := hσ t 0 h0 h1.le
          have b := hσ (t + 1) 0 (by omega) (by omega)
          have c0 := hσ 0 0 le_rfl hM.le
          have c1 := hσ M 0 hM.le le_rfl
          simp only [Int.cast_zero, zero_mul, add_zero] at a b c0 c1
          rw [← a, ← b, ← c0, ← c1]
          exact ⟨hm'.monotone (by omega), hm'.monotone (by omega)⟩
        have v0 : val 0 = τ i := by simp [val]
        have vM : val M = τ (i + 2 * m) := by
          simp only [val, hMeq]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          congr 1
          ring
        have b1 := hτ.lt_iff_lt.1 ((v0 ▸ ev.1).trans_lt (hθ.1.trans hl.2))
        have b2 := hτ.lt_iff_lt.1 (hl.1.trans (hθ.2.trans_le (vM ▸ ev.2)))
        omega
      rcases lt_or_gt_of_ne hne with hn1 | hn1
      · nlinarith
      · nlinarith
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t) with rfl | rfl | rfl | h3
    · have hθ' : θ ∈ Ioo (τ i) u := by simpa [val] using hθ
      refine Or.inl ⟨i, by simp, ⟨hθ'.1, by linarith [hθ'.2]⟩, fun n hn => ?_⟩
      obtain ⟨-, h, -⟩ := key i ⟨hθ'.1, by linarith [hθ'.2]⟩ n hn
      linarith [h.1, hθ'.2]
    · refine Or.inr ⟨by omega, by simpa [val] using hθ⟩
    · have hθ' : θ ∈ Ioo v (τ (i + 1)) := by
        simpa [val, show i + 3 - 2 = i + 1 by ring] using hθ
      refine Or.inl ⟨i, by omega, ⟨by linarith [hθ'.1], hθ'.2⟩, fun n hn => ?_⟩
      obtain ⟨-, h, -⟩ := key i ⟨by linarith [hθ'.1], hθ'.2⟩ n hn
      linarith [h.2, hθ'.1]
    · have hθ' : θ ∈ Ioo (τ (i + t - 2)) (τ (i + t - 2 + 1)) := by
        simp only [val] at hθ
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega)] at hθ
        rwa [show i + t - 2 + 1 = i + (t + 1) - 2 by ring]
      refine Or.inl ⟨i + t - 2, by omega, hθ', fun n hn => ?_⟩
      obtain ⟨-, -, h⟩ := key _ hθ' n hn
      omega
  refine ⟨σ, hmono, fun j => ?_, fun j => ?_, fun j θ hθ => ?_, fun γ g1 g2 g3 j => ?_⟩
  · obtain ⟨t, n, h0, h1, rfl⟩ := hdec j
    rw [show i + n * M + t + 2 * (m + 1 : ℕ) = i + (n + 1) * M + t by simp only [M]; ring,
      hσ t (n + 1) h0 h1.le, hσ t n h0 h1.le]
    push_cast
    ring
  · obtain ⟨t, n, h0, h1, rfl⟩ := hdec j
    rw [hpar, hσ t n h0 h1.le]
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t) with rfl | rfl | rfl | h3
    · exact Or.inl ⟨i + n * (2 * m), by rw [hpar']; simp, by simp [val, hperZ]⟩
    · exact Or.inr ⟨n, Or.inl ⟨by omega, by simp [val]⟩⟩
    · exact Or.inr ⟨n, Or.inr ⟨by omega, by simp [val]⟩⟩
    · refine Or.inl ⟨i + t - 2 + n * (2 * m), by rw [hpar']; omega, ?_⟩
      simp only [val]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hperZ]
  · obtain ⟨t, n, h0, h1, rfl⟩ := hdec j
    rw [hσ t n h0 h1.le, add_assoc (i + n * M), hσ (t + 1) n (by omega) (by omega)] at hθ
    rw [hpar]
    rcases hin t h0 h1 (θ - n * (2 * π)) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ with
      ⟨l, hl, hl', hno⟩ | ⟨hne, hmid⟩
    · refine Or.inl ⟨l + n * (2 * m), by rwa [hpar'], ⟨?_, ?_⟩, fun n' h => ?_⟩
      · rw [hperZ]; linarith [hl'.1]
      · rw [show l + n * (2 * (m : ℤ)) + 1 = l + 1 + n * (2 * m) by ring, hperZ]
        linarith [hl'.2]
      · refine hno (n' + n) ?_
        rw [show θ - n * (2 * π) + ((n' + n : ℤ) : ℝ) * (2 * π) = θ + n' * (2 * π) by
          push_cast; ring]
        exact h
    · exact Or.inr ⟨-n, hne, by simpa [neg_mul, sub_eq_add_neg] using hmid⟩
  · obtain ⟨t, n, h0, h1, rfl⟩ := hdec j
    have hs : ∀ k, 0 ≤ t + k → t + k ≤ M →
        σ (i + n * M + t + k) = val (t + k) + n * (2 * π) := fun k k0 k1 => by
      rw [add_assoc (i + n * M), hσ _ n k0 k1]
    have hmid := hmono (show i + n * M + t < i + n * M + t + 1 by omega)
    have hmid' := hmono (show i + n * M + t + 1 < i + n * M + t + 2 by omega)
    have v0 : val 0 = τ i := if_pos rfl
    have v1 : val 1 = u := by simp [val]
    have v2 : val 2 = v := by simp [val]
    have v3 : val 3 = τ (i + 1) := by simp [val, show i + 3 - 2 = i + 1 by ring]
    have vt : ∀ s, 3 ≤ s → val s = τ (i + s - 2) := fun s h3 => by
      simp only [val]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [hσ t n h0 h1.le] at hmid ⊢
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t) with rfl | rfl | rfl | h3
    · have a1 := hs 1 (by norm_num) (by omega)
      norm_num [v1] at a1
      rw [v0] at hmid ⊢
      norm_num at hmid' ⊢
      linarith
    · have a2 := hs 2 (by norm_num) (by omega)
      norm_num [v3] at a2
      rw [v1, a2]
      linarith
    · have a1 := hs 1 (by norm_num) (by omega)
      norm_num [v3] at a1
      rw [v2]
      linarith
    · rw [vt t h3]
      rcases (by omega : t + 2 ≤ M ∨ t + 1 = M) with h4 | h4
      · rw [hs 2 (by omega) h4, vt _ (by omega), show i + (t + 2) - 2 = i + t - 2 + 2 by ring]
        linarith [g3 (i + t - 2)]
      · rw [show i + n * M + t + 2 = i + (n + 1) * M + 1 by linarith,
          hσ 1 (n + 1) zero_le_one (by omega), v1, show i + t - 2 = i - 1 + 2 * m by omega, hper]
        push_cast
        linarith [hτ (show i - 1 < i by omega)]

end Knot.SpineModel

end
