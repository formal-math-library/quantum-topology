/-
Coincidences of jogged data in the projection.
-/
import Canon.Lemmas.Knot.RectSurface.Ordered.Margins

/-!
# Jogged data

Where curves jogged at a crossing meet in the projection, they either cross inside the two short
new intervals, the vertical one on top, or they are next to an old crossing other than the jogged
one (`Knot.SpineModel.IsJogged.coincidence`), with at most one time next to each
(`Knot.SpineModel.IsJogged.unique_near`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Complex
open scoped ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ}

/-- The changed curves have the turning times of the rail `r'`: the old ones and the ends of the
middles. -/
structure HasJogTimes (r : ℕ → Rail) (S : Fin 2 → Site) (t : Fin 2 → ℝ) (e ρ : ℝ)
    (c' : ℕ → ℝ → EuclideanSpace ℝ (Fin 3)) (l : ℕ) (r' : Rail) : Prop where
  rail : r'.IsRailOf (c' l)
  joint : ∀ j, (∃ i, j % 2 = i % 2 ∧ r'.τ j = (r l).τ i) ∨ ∃ (s : Fin 2) (n : ℤ),
    (S s).circle = l ∧ (j % 2 ≠ ((s : ℕ) : ℤ) ∧ r'.τ j = t s - e / 2 + n * (2 * π) ∨
      j % 2 = ((s : ℕ) : ℤ) ∧ r'.τ j = t s + e / 2 + n * (2 * π))
  gap : ∀ j, ∀ θ ∈ Ioo (r'.τ j) (r'.τ (j + 1)),
    (∃ i, j % 2 = i % 2 ∧ θ ∈ Ioo ((r l).τ i) ((r l).τ (i + 1)) ∧
      ∀ s, (S s).circle = l → ∀ n : ℤ, e / 2 < |θ + n * (2 * π) - t s|) ∨
    ∃ (s : Fin 2) (n : ℤ), (S s).circle = l ∧ j % 2 ≠ ((s : ℕ) : ℤ) ∧
      θ + n * (2 * π) ∈ Ioo (t s - e / 2) (t s + e / 2)
  spacing : ∀ j, ρ ≤ r'.τ (j + 2) - r'.τ j

/-- A time inside a new horizontal interval. -/
theorem HasJogTimes.of_inHor {r : ℕ → Rail} {S : Fin 2 → Site} {t : Fin 2 → ℝ} {e ρ : ℝ}
    {c' : ℕ → ℝ → EuclideanSpace ℝ (Fin 3)} {l : ℕ} {r' : Rail}
    (hr' : HasJogTimes r S t e ρ c' l r') {θ : ℝ} (hθ : r'.InHor θ) :
    ((r l).InHor θ ∧ ∀ s, (S s).circle = l → ∀ n : ℤ, e / 2 < |θ + n * (2 * π) - t s|) ∨
      ∃ n : ℤ, (S 0).circle = l ∧ |θ + n * (2 * π) - t 0| < e / 2 := by
  obtain ⟨q, hq⟩ := hθ
  rcases hr'.gap (2 * q + 1) θ (by rwa [show 2 * q + 1 + 1 = 2 * q + 2 by ring]) with
    ⟨i, hi, hθ', hoff⟩ | ⟨s, n, hs, hi, hθ'⟩
  · obtain ⟨p, rfl⟩ : ∃ p, i = 2 * p + 1 := ⟨i / 2, by omega⟩
    rw [show 2 * p + 1 + 1 = 2 * p + 2 by ring] at hθ'
    exact Or.inl ⟨⟨p, hθ'⟩, hoff⟩
  · have hs0 : s = 0 := by
      fin_cases s
      · rfl
      · simp at hi
    subst hs0
    exact Or.inr ⟨n, hs, abs_lt.2 ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩⟩

/-- The data of two small jogs at a crossing in the wrong order. -/
structure IsJogged (g : ℕ) (a : ℕ → ℝ) (δ : ℝ) (d : SpineData) (r : ℕ → Rail) (ρ ε G : ℝ)
    (S : Fin 2 → Site) (t w : Fin 2 → ℝ) (e K : ℝ) (Δ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3))
    (c' : ℕ → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop
    extends IsChange g a δ d r ρ S t w e K Δ c' where
  roots : IsRoots g a
  window : IsWindow g a δ
  margin : IsMargin g a d r S G ρ
  crossing : IsCrossing g a d r (S 1).circle (S 1).time (S 0).circle (S 0).time
  wrong : d.c (S 0).circle (S 0).time 2 < d.c (S 1).circle (S 1).time 2
  eps_pos : 0 < ε
  eps_le : 8 * ε ≤ G
  small : ∀ s x i, |Δ s x i| < ε
  lines : ∀ k < 2 * g, ∀ l < 2 * g, ∀ (s : Fin 2) (i i' : ℤ), i % 2 = ((s : ℕ) : ℤ) →
    i' % 2 = ((s : ℕ) : ℤ) → ∀ x ∈ Icc ((r k).τ i) ((r k).τ (i + 1)),
    ∀ y ∈ Icc ((r l).τ i') ((r l).τ (i' + 1)),
    |d.c k x (fixAxis s) - d.c l y (fixAxis s)| < 8 * ε →
      k = l ∧ ∃ n : ℤ, i = i' + n * (2 * (r k).m)
  meet : ∀ k < 2 * g, ∀ j < 2 * g, ∀ θ φ : ℝ, |d.c k θ 0 - d.c j φ 0| < 8 * ε →
    |d.c k θ 1 - d.c j φ 1| < 8 * ε → ∃ θ' φ', |θ - θ'| < ρ / 4 ∧ |φ - φ'| < ρ / 4 ∧
      d.c k θ' 0 = d.c j φ' 0 ∧ d.c k θ' 1 = d.c j φ' 1
  target : ∀ s, d.c (S s).circle (t s) (moveAxis s) = d.c (S s).circle (S s).time (moveAxis s) +
    w s.rev * (1 / 2 - ramp (S s.rev).low (S s.rev).high (S s.rev).time - crossShift S ρ s)
  sign : deriv (d.c (S 0).circle) (S 0).time (moveAxis 0) *
    deriv (d.c (S 1).circle) (S 1).time (moveAxis 1) * (w 0 * w 1) < 0
  slow : ∀ s, ∀ x ∈ Icc (S s).low (S s).high, ∀ l < 2 * g, ∀ y,
    |w s * deriv (ramp (S s).low (S s).high) x| ≤ ‖deriv (d.c l) y‖ / 4

namespace IsJogged

variable {d : SpineData} {r : ℕ → Rail} {ρ ε G e K : ℝ} {S : Fin 2 → Site} {t w : Fin 2 → ℝ}
  {Δ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)} {c' : ℕ → ℝ → EuclideanSpace ℝ (Fin 3)}

theorem c'_add_int (H : IsJogged g a δ d r ρ ε G S t w e K Δ c') (l : ℕ) (θ : ℝ) (n : ℤ) :
    c' l (θ + n * (2 * π)) = c' l θ := by
  simpa using (H.periodic_c l).int_mul n θ

/-- The change is small. -/
theorem abs_sub_lt (H : IsJogged g a δ d r ρ ε G S t w e K Δ c') (l : ℕ) (θ : ℝ) (i : Fin 3) :
    |c' l θ i - d.c l θ i| < 2 * ε := by
  have hε := H.eps_pos
  have h0 := H.small 0 θ i
  have h1 := H.small 1 θ i
  rw [abs_lt] at h0 h1 ⊢
  rw [H.eq]
  by_cases e0 : (S 0).circle = l <;> by_cases e1 : (S 1).circle = l <;>
    simp [e0, e1] <;> (try constructor) <;> linarith

/-- Next to the time of a site its moving coordinate keeps its direction. -/
theorem move_sign (H : IsJogged g a δ d r ρ ε G S t w e K Δ c') (s : Fin 2) {x : ℝ}
    (hx : |x - (S s).time| ≤ 3 * ρ) :
    0 < deriv (d.c (S s).circle) (S s).time (moveAxis s) *
      deriv (d.c (S s).circle) x (moveAxis s) := by
  have hne := fun y hy => ((H.turns s).coord (H.sites.parity s) (θ := y) hy).2
  have hd := H.data.differentiable_c (S s).circle
  have h1 := increase_mul_deriv_pos hd (moveAxis s) hne (H.mem_gap s hx)
  have h2 := increase_mul_deriv_pos hd (moveAxis s) hne (H.mem_gap s
    (show |(S s).time - (S s).time| ≤ 3 * ρ by
      rw [sub_self, abs_zero]; linarith [H.sites.pos]))
  set u := d.c (S s).circle ((r (S s).circle).τ ((S s).index + 1)) (moveAxis s) -
    d.c (S s).circle ((r (S s).circle).τ (S s).index) (moveAxis s)
  nlinarith [mul_pos h1 h2, mul_self_nonneg u]

/-- The moving coordinate increases in its direction. -/
theorem move_monotone (H : IsJogged g a δ d r ρ ε G S t w e K Δ c') (s : Fin 2) {x y : ℝ}
    (hx : |x - (S s).time| ≤ 3 * ρ) (hy : |y - (S s).time| ≤ 3 * ρ) :
    0 ≤ deriv (d.c (S s).circle) (S s).time (moveAxis s) *
      (d.c (S s).circle x (moveAxis s) - d.c (S s).circle y (moveAxis s)) * (x - y) := by
  have hd := H.data.differentiable_c (S s).circle
  have key : ∀ u v, u < v → |u - (S s).time| ≤ 3 * ρ → |v - (S s).time| ≤ 3 * ρ →
      0 ≤ deriv (d.c (S s).circle) (S s).time (moveAxis s) *
        (d.c (S s).circle v (moveAxis s) - d.c (S s).circle u (moveAxis s)) := by
    intro u v huv hu hv
    obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope (fun x => d.c (S s).circle x (moveAxis s))
      (fun x => deriv (d.c (S s).circle) x (moveAxis s)) huv
      ((EuclideanSpace.proj (𝕜 := ℝ) (moveAxis s)).continuous.comp hd.continuous).continuousOn
      fun x _ => Rail.hasDerivAt_coord (hd x) _
    rw [eq_div_iff (sub_ne_zero.2 huv.ne')] at he
    rw [abs_le] at hu hv
    have h := H.move_sign s (x := z) (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    rw [← he, ← mul_assoc]
    exact mul_nonneg h.le (by linarith)
  rcases lt_trichotomy x y with h | h | h
  · nlinarith [key x y h hx hy]
  · simp [h]
  · nlinarith [key y x h hy hx]

theorem mem_middle (H : IsJogged g a δ d r ρ ε G S t w e K Δ c') (s : Fin 2) {x : ℝ}
    (hx : |x - t s| ≤ e) : x ∈ Ioo ((r (S s).circle).τ (S s).index)
      ((r (S s).circle).τ ((S s).index + 1)) :=
  H.mem_gap s (by linarith [H.abs_sub_time_lt s hx, H.sites.pos])

/-- A time in a new vertical interval. -/
theorem of_inVert (H : IsJogged g a δ d r ρ ε G S t w e K Δ c') {l : ℕ} {r' : Rail}
    (hl : l < 2 * g) (hr' : HasJogTimes r S t e ρ c' l r') {φ : ℝ} (hφ : r'.InVert φ) :
    ((r l).InVert φ ∧ ((S 0).circle = l → ∀ n : ℤ, e / 2 ≤ |φ + n * (2 * π) - t 0|)) ∨
      ∃ n : ℤ, (S 1).circle = l ∧ |φ + n * (2 * π) - t 1| ≤ e / 2 := by
  have he := H.e_pos
  have hr := H.data.rail l hl
  obtain ⟨q, hq⟩ := hφ
  by_cases hin : φ ∈ Ioo (r'.τ (2 * q)) (r'.τ (2 * q + 1))
  · rcases hr'.gap (2 * q) φ hin with ⟨i, hi, hφ', hoff⟩ | ⟨s, n, hs, hi, hφ'⟩
    · obtain ⟨p, rfl⟩ : ∃ p, i = 2 * p := ⟨i / 2, by omega⟩
      exact Or.inl ⟨⟨p, Ioo_subset_Icc_self hφ'⟩, fun hs n => (hoff 0 hs n).le⟩
    · have hs1 : s = 1 := by
        fin_cases s
        · simp at hi
        · rfl
      subst hs1
      exact Or.inr ⟨n, hs, abs_le.2 ⟨by linarith [hφ'.1], by linarith [hφ'.2]⟩⟩
  obtain ⟨j, rfl⟩ : ∃ j, φ = r'.τ j := by
    rcases eq_or_lt_of_le hq.1 with h | h
    · exact ⟨_, h.symm⟩
    rcases eq_or_lt_of_le hq.2 with h' | h'
    · exact ⟨_, h'⟩
    exact absurd ⟨h, h'⟩ hin
  rcases hr'.joint j with ⟨i, -, hi⟩ | ⟨s, n, hs, hcase⟩
  · rw [hi]
    refine Or.inl ⟨?_, fun hs n => ?_⟩
    · rcases hr.inVert_or_inHor ((r l).τ i) with h | ⟨p, hp⟩
      · exact h
      · have := hr.strictMono.lt_iff_lt.1 hp.1
        have := hr.strictMono.lt_iff_lt.1 hp.2
        omega
    · by_contra hlt
      subst hs
      have hg := H.mem_middle 0 (x := (r (S 0).circle).τ i + n * (2 * π))
        (by linarith [not_le.1 hlt])
      rw [← turnTimes_add_int (H.turns 0).period] at hg
      have := hr.strictMono.lt_iff_lt.1 hg.1
      have := hr.strictMono.lt_iff_lt.1 hg.2
      omega
  · obtain ⟨x, hx, hxe⟩ : ∃ x, |x - t s| = e / 2 ∧ r'.τ j = x + n * (2 * π) := by
      rcases hcase with ⟨-, h⟩ | ⟨-, h⟩
      · exact ⟨_, by rw [show t s - e / 2 - t s = -(e / 2) by ring, abs_neg, abs_of_pos
          (by linarith)], h⟩
      · exact ⟨_, by rw [show t s + e / 2 - t s = e / 2 by ring, abs_of_pos (by linarith)], h⟩
    rw [hxe]
    fin_cases s
    · refine Or.inl ⟨?_, fun _ m => ?_⟩
      · obtain ⟨p, hp⟩ : ∃ p, (S 0).index = 2 * p :=
          ⟨(S 0).index / 2, by have := H.sites.parity 0; simp at this; omega⟩
        have hg := H.mem_middle 0 (x := x) (by rw [show |x - t 0| = e / 2 from hx]; linarith)
        rw [hp] at hg
        have hs' : (S 0).circle = l := hs
        rw [hs'] at hg
        exact hr.inVert_add n ⟨p, Ioo_subset_Icc_self hg⟩
      · rcases eq_or_ne (n + m) 0 with h0 | h0
        · rw [add_assoc, ← add_mul, ← Int.cast_add, h0, Int.cast_zero, zero_mul, add_zero]
          exact hx.ge
        · have h1 : (1 : ℝ) ≤ |((n + m : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h0
          have h2 := abs_sub (x + n * (2 * π) + m * (2 * π) - t 0) (x - t 0)
          rw [show x + n * (2 * π) + m * (2 * π) - t 0 - (x - t 0) =
            ((n + m : ℤ) : ℝ) * (2 * π) by push_cast; ring, abs_mul,
            abs_of_pos Real.two_pi_pos, show |x - t 0| = e / 2 from hx] at h2
          have := H.sites.radius_lt 0
          have := (H.sites.in_window 0).1
          nlinarith [H.near 0, abs_nonneg (t 0 - (S 0).time), abs_nonneg ((S 0).time - (S 0).centre),
            H.sites.pos, Real.two_pi_pos]
    · refine Or.inr ⟨-n, hs, ?_⟩
      rw [Int.cast_neg, neg_mul, add_assoc, add_neg_cancel, add_zero]
      exact hx.le

/-- Beside a middle the jump is over or not begun. -/
theorem ramp_cases (H : IsJogged g a δ d r ρ ε G S t w e K Δ c') (s : Fin 2) {x : ℝ}
    (hx : e / 2 ≤ |x - t s|) :
    (ramp (t s - e / 2) (t s + e / 2) x = 0 ∧ pause (t s) e x - t s ≤ 0) ∨
      (ramp (t s - e / 2) (t s + e / 2) x = 1 ∧ 0 ≤ pause (t s) e x - t s) := by
  have he := H.e_pos
  rcases le_abs.1 hx with h | h
  · refine Or.inr ⟨ramp_of_ge (by linarith) (by linarith), ?_⟩
    rw [pause, add_sub_cancel_left]
    exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)
  · refine Or.inl ⟨ramp_of_le (by linarith) (by linarith), ?_⟩
    rw [pause, add_sub_cancel_left]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.smoothTransition.nonneg _)

/-- The jogged crossing is gone. -/
theorem not_near_jogged (H : IsJogged g a δ d r ρ ε G S t w e K Δ c') {θ φ : ℝ}
    (hθ : |θ - (S 1).time| ≤ ρ) (hφ : |φ - (S 0).time| ≤ ρ) (hθ' : e / 2 ≤ |θ - t 1|)
    (hφ' : e / 2 ≤ |φ - t 0|) (h0 : c' (S 1).circle θ 0 = c' (S 0).circle φ 0)
    (h1 : c' (S 1).circle θ 1 = c' (S 0).circle φ 1) : False := by
  have hρ := H.sites.pos
  obtain ⟨fθ, mθ, -⟩ := H.apply_near 1 (θ := θ) (by linarith)
  obtain ⟨fφ, mφ, -⟩ := H.apply_near 0 (θ := φ) (by linarith)
  have T0 := H.target 0
  have T1 := H.target 1
  have hc0 := H.crossing.eq_fst
  have hc1 := H.crossing.eq_snd
  have hsign := H.sign
  have M0 := H.move_monotone 0 (x := pause (t 0) e φ) (y := t 0) (by
    have := abs_sub_le (pause (t 0) e φ) (t 0) (S 0).time
    linarith [abs_pause_sub_le (t 0) e φ, abs_sub_le φ (S 0).time (t 0), H.near 0, H.e_pos,
      abs_sub_comm (t 0) (S 0).time]) (by linarith [H.near 0, H.e_pos])
  have M1 := H.move_monotone 1 (x := pause (t 1) e θ) (y := t 1) (by
    have := abs_sub_le (pause (t 1) e θ) (t 1) (S 1).time
    linarith [abs_pause_sub_le (t 1) e θ, abs_sub_le θ (S 1).time (t 1), H.near 1, H.e_pos,
      abs_sub_comm (t 1) (S 1).time]) (by linarith [H.near 1, H.e_pos])
  set A0 := ramp (t 0 - e / 2) (t 0 + e / 2) φ with hA0
  set A1 := ramp (t 1 - e / 2) (t 1 + e / 2) θ with hA1
  simp [fixAxis, moveAxis] at fθ mθ fφ mφ T0 T1 hsign M0 M1
  -- the two equations of the meeting
  have E0 : d.c (S 0).circle (pause (t 0) e φ) 1 - d.c (S 0).circle (t 0) 1 =
      w 1 * (A1 - 1 / 2) := by
    rw [fθ, mφ, hc1] at h1
    linarith [T0]
  have E1 : d.c (S 1).circle (pause (t 1) e θ) 0 - d.c (S 1).circle (t 1) 0 =
      w 0 * (A0 - 1 / 2) := by
    rw [mθ, fφ, ← hc0] at h0
    linarith [T1]
  rw [E0] at M0
  rw [E1] at M1
  set v0 := deriv (d.c (S 0).circle) (S 0).time 1
  set v1 := deriv (d.c (S 1).circle) (S 1).time 0
  -- the signs of the two waits
  have key : ∀ {v w A B p : ℝ}, 0 ≤ v * (w * (A - 1 / 2)) * p →
      (B = 0 ∧ p < 0) ∨ (B = 1 ∧ 0 < p) → 0 ≤ v * w * ((A - 1 / 2) * (B - 1 / 2)) := by
    intro v w A B p h hB
    rcases hB with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
    · have : v * (w * (A - 1 / 2)) ≤ 0 :=
        not_lt.1 fun hpos => (mul_neg_of_pos_of_neg hpos hp).not_ge h
      rw [show v * w * ((A - 1 / 2) * ((0 : ℝ) - 1 / 2)) = -(1 / 2) * (v * (w * (A - 1 / 2))) by
        ring]
      linarith
    · have : 0 ≤ v * (w * (A - 1 / 2)) :=
        not_lt.1 fun hneg => (mul_neg_of_neg_of_pos hneg hp).not_ge h
      rw [show v * w * ((A - 1 / 2) * ((1 : ℝ) - 1 / 2)) = 1 / 2 * (v * (w * (A - 1 / 2))) by ring]
      linarith
  have C0 := H.ramp_cases 0 hφ'
  have C1 := H.ramp_cases 1 hθ'
  simp only [← hA0, ← hA1] at C0 C1
  have hne0 : pause (t 0) e φ - t 0 ≠ 0 := fun h => by
    rw [sub_eq_zero.1 h, sub_self] at E0
    rcases C1 with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h'] at E0 <;> exact H.shift_ne 1 (by linarith)
  have hne1 : pause (t 1) e θ - t 1 ≠ 0 := fun h => by
    rw [sub_eq_zero.1 h, sub_self] at E1
    rcases C0 with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h'] at E1 <;> exact H.shift_ne 0 (by linarith)
  have k0 := key M0 (C0.imp (fun h => ⟨h.1, h.2.lt_of_ne hne0⟩) fun h =>
    ⟨h.1, h.2.lt_of_ne (Ne.symm hne0)⟩)
  have k1 := key M1 (C1.imp (fun h => ⟨h.1, h.2.lt_of_ne hne1⟩) fun h =>
    ⟨h.1, h.2.lt_of_ne (Ne.symm hne1)⟩)
  have hsq : (A1 - 1 / 2) * (A0 - 1 / 2) * ((A1 - 1 / 2) * (A0 - 1 / 2)) = 1 / 16 := by
    rcases C0 with ⟨h', -⟩ | ⟨h', -⟩ <;> rcases C1 with ⟨h'', -⟩ | ⟨h'', -⟩ <;>
      rw [h', h''] <;> norm_num
  have hmul := mul_nonneg k0 k1
  rw [show v0 * w 1 * ((A1 - 1 / 2) * (A0 - 1 / 2)) * (v1 * w 0 * ((A0 - 1 / 2) * (A1 - 1 / 2))) =
    v0 * v1 * (w 0 * w 1) * ((A1 - 1 / 2) * (A0 - 1 / 2) * ((A1 - 1 / 2) * (A0 - 1 / 2))) by ring,
    hsq] at hmul
  linarith

/-- Next to a crossing other than the jogged one no middle interferes. -/
theorem off_middle (H : IsJogged g a δ d r ρ ε G S t w e K Δ c') {k j : ℕ} {θ' φ' : ℝ}
    (hc : IsCrossing g a d r k θ' j φ')
    (hne : ¬(k = (S 1).circle ∧ ∃ n : ℤ, θ' + n * (2 * π) = (S 1).time)) (s : Fin 2) (n : ℤ) :
    ((S s).circle = k → ∀ x, |x - θ'| ≤ 2 * ρ → e < |x + n * (2 * π) - t s|) ∧
      ((S s).circle = j → ∀ x, |x - φ'| ≤ 2 * ρ → e < |x + n * (2 * π) - t s|) := by
  have htime : ∀ {x p : ℝ}, |x - p| ≤ 2 * ρ → |x + n * (2 * π) - t s| ≤ e →
      |p + n * (2 * π) - (S s).time| ≤ 4 * ρ := fun {x p} hx hle => by
    have h1 := H.abs_sub_time_lt s hle
    have h2 := abs_sub_le (p + n * (2 * π)) (x + n * (2 * π)) (S s).time
    rw [show p + n * (2 * π) - (x + n * (2 * π)) = -(x - p) by ring, abs_neg] at h2
    linarith [H.sites.pos]
  obtain ⟨sep1, sep2⟩ := H.margin.separated hc s n
  constructor
  · intro hs x hx
    by_contra hle
    rcases sep1 hs with heq | hfar
    · fin_cases s
      · subst hs
        have hh := (H.data.rail _ (H.sites.lt 0)).inHor_add n hc.hor
        simp only at heq
        rw [heq] at hh
        exact (H.data.rail _ (H.sites.lt 0)).not_inVert_of_inHor hh H.crossing.vert
      · exact hne ⟨hs.symm, n, heq⟩
    · linarith [htime hx (not_lt.1 hle)]
  · intro hs x hx
    by_contra hle
    rcases sep2 hs with heq | hfar
    · fin_cases s
      · subst hs
        simp only at heq
        have hc' := H.data.shift hc 0 n
        rw [heq] at hc'
        obtain ⟨hk, m, hm⟩ := H.data.crossing_unique_fst hc' H.crossing
        refine hne ⟨hk, -m, ?_⟩
        rw [Int.cast_zero, zero_mul, add_zero] at hm
        push_cast
        linarith
      · subst hs
        have hh := (H.data.rail _ (H.sites.lt 1)).inVert_add n hc.vert
        simp only at heq
        rw [heq] at hh
        exact (H.data.rail _ (H.sites.lt 1)).not_inVert_of_inHor H.crossing.hor hh
    · linarith [htime hx (not_lt.1 hle)]

/-- Near a shared point of different circles nothing new meets. -/
theorem not_near_mark (H : IsJogged g a δ d r ρ ε G S t w e K Δ c') {r' : ℕ → Rail}
    (hr' : ∀ l < 2 * g, HasJogTimes r S t e ρ c' l (r' l)) {k j : ℕ} (hk : k < 2 * g)
    (hj : j < 2 * g) (hkj : k ≠ j) {θ φ θ' φ' : ℝ} (hθ : (r' k).InHor θ)
    (hnθ : |θ - θ'| < ρ / 4) (hnφ : |φ - φ'| < ρ / 4)
    (h0 : c' k θ 0 = c' j φ 0) (h1 : c' k θ 1 = c' j φ 1)
    (hloop : loop g a k θ' = loop g a j φ') : loop g a k θ = loop g a j φ := by
  have hρ := H.sites.pos
  rcases lt_or_gt_of_ne hkj with hlt | hlt
  · obtain ⟨rfl, -, ⟨m, rfl⟩, m', rfl⟩ := loop_eq_loop_of_lt H.roots hlt hj hloop
    obtain ⟨eθ, -⟩ := H.eq_near_mark m (Or.inl ⟨hj, rfl⟩) (show |θ - (π + m * (2 * π))| ≤ ρ by
      linarith)
    obtain ⟨eφ, -⟩ := H.eq_near_mark m' (Or.inr ⟨Nat.succ_pos k, rfl⟩)
      (show |φ - m' * (2 * π)| ≤ ρ by linarith)
    rw [eθ, eφ] at h0 h1
    obtain ⟨i, hi, hin⟩ := H.margin.mark_fst k hj m
    obtain ⟨i', hi', hin'⟩ := H.margin.mark_snd k hj m'
    have gθ := hin θ (by linarith)
    have gθ' := hin (π + m * (2 * π)) (by rw [sub_self, abs_zero]; linarith)
    have gφ := hin' φ (by linarith)
    have gφ' := hin' ((m' : ℝ) * (2 * π)) (by rw [sub_self, abs_zero]; linarith)
    obtain ⟨p, rfl⟩ : ∃ p, i = 2 * p + 1 := ⟨i / 2, by omega⟩
    obtain ⟨p', rfl⟩ : ∃ p', i' = 2 * p' := ⟨i' / 2, by omega⟩
    rw [show 2 * p + 1 + 1 = 2 * p + 2 by ring] at gθ gθ'
    have hrk := H.data.rail k hk
    have hrj := H.data.rail (k + 1) hj
    -- the common point has the same place
    have hmark : d.c k (π + m * (2 * π)) = d.c (k + 1) (m' * (2 * π)) := by
      have e : d.c k (π + m * (2 * π)) = d.c k π := H.data.data.c_add_int k π m
      have e' : d.c (k + 1) (m' * (2 * π)) = d.c (k + 1) 0 := by
        simpa using H.data.data.c_add_int (k + 1) 0 m'
      obtain ⟨l1, l2⟩ := loop_pi_and_zero g a k
      have w1 : |(loopX a k π).re - a (k + 1)| ≤ δ := by
        rw [show loopX a k π = _ from congrArg Prod.fst l1, ofReal_re, sub_self, abs_zero]
        exact H.window.1.le
      have w2 : |(loopX a (k + 1) ((0 : ℝ) : ℂ)).re - a (k + 1)| ≤ δ := by
        rw [show loopX a (k + 1) ((0 : ℝ) : ℂ) = _ from congrArg Prod.fst l2, ofReal_re, sub_self,
          abs_zero]
        exact H.window.1.le
      rw [e, e', ← (H.data.data.compat_fst k hj _ w1).1, ← (H.data.data.compat_snd k hj _ w2).1,
        l1, l2]
    have hθe : θ = π + m * (2 * π) := by
      refine (hrk.strictMonoOn_horI (H.data.differentiable_c k) p).injOn
        (Ioo_subset_Icc_self gθ) (Ioo_subset_Icc_self gθ') ?_
      simp only [h0, hmark, hrj.vertical p' _ (Ioo_subset_Icc_self gφ),
        hrj.vertical p' _ (Ioo_subset_Icc_self gφ')]
    have hφe : φ = m' * (2 * π) := by
      refine (hrj.strictMonoOn_vertI (H.data.differentiable_c (k + 1)) p').injOn
        (Ioo_subset_Icc_self gφ) (Ioo_subset_Icc_self gφ') ?_
      simp only [← h1, ← hmark, hθe]
    rw [hθe, hφe]
    exact hloop
  · obtain ⟨rfl, -, -, m, rfl⟩ := loop_eq_loop_of_lt H.roots hlt hk hloop.symm
    exfalso
    obtain ⟨-, eθ⟩ := H.eq_near_mark m (Or.inr ⟨Nat.succ_pos j, rfl⟩)
      (show |θ - m * (2 * π)| ≤ ρ by linarith)
    obtain ⟨i, hi, hin⟩ := H.margin.mark_snd j hk m
    have hfix := (((H.data.rail _ hk).turns (H.data.differentiable_c _)).coord (s := 0)
      (by simpa using hi) (hin θ (by linarith))).1
    obtain ⟨q, hq⟩ := hθ
    have := ((hr' _ hk).rail.deriv_horizontal q θ hq)
    simp [fixAxis] at hfix
    rw [eθ, hfix, mul_zero] at this
    exact lt_irrefl _ this

/-- **Where the jogged curves meet in the projection.** -/
theorem coincidence (H : IsJogged g a δ d r ρ ε G S t w e K Δ c') {r' : ℕ → Rail}
    (hr' : ∀ l < 2 * g, HasJogTimes r S t e ρ c' l (r' l)) {k j : ℕ} (hk : k < 2 * g)
    (hj : j < 2 * g) {θ φ : ℝ} (hθ : (r' k).InHor θ) (hφ : (r' j).InVert φ)
    (h0 : c' k θ 0 = c' j φ 0) (h1 : c' k θ 1 = c' j φ 1) :
    loop g a k θ = loop g a j φ ∨ c' k θ 2 < c' j φ 2 ∨
      ∃ θ' φ', IsCrossing g a d r k θ' j φ' ∧ |θ - θ'| < ρ / 4 ∧ |φ - φ'| < ρ / 4 ∧
        ¬(k = (S 1).circle ∧ ∃ n : ℤ, θ' + n * (2 * π) = (S 1).time) := by
  have hρ := H.sites.pos
  have hlt : ∀ i : Fin 3, c' k θ i = c' j φ i → |d.c k θ i - d.c j φ i| < 8 * ε := fun i hi => by
    have a1 := abs_lt.1 (H.abs_sub_lt k θ i)
    have a2 := abs_lt.1 (H.abs_sub_lt j φ i)
    exact abs_lt.2 ⟨by linarith [H.eps_pos], by linarith [H.eps_pos]⟩
  obtain ⟨θ', φ', hnθ, hnφ, e0, e1⟩ := H.meet k hk j hj θ φ (hlt 0 h0) (hlt 1 h1)
  rcases H.data.planar_cases hk hj e0 e1 with hloop | hc | hc
  · refine Or.inl ?_
    by_cases hkj : k = j
    · subst hkj
      obtain ⟨n, rfl⟩ := loop_eq_loop_self H.roots hk hloop
      exfalso
      have hn : |θ - (φ + n * (2 * π))| < ρ := by
        have := abs_sub_le θ (φ' + n * (2 * π)) (φ + n * (2 * π))
        rw [show φ' + n * (2 * π) - (φ + n * (2 * π)) = -(φ - φ') by ring, abs_neg] at this
        linarith
      refine (hr' k hk).rail.fst_ne_of_near ((H.contDiff k).differentiable (by simp))
        (hr' k hk).spacing hθ ((hr' k hk).rail.inVert_add n hφ) hn ?_
      rw [H.c'_add_int]
      exact h0
    · exact H.not_near_mark hr' hk hj hkj hθ hnθ hnφ h0 h1 hloop
  · refine Or.inr ?_
    by_cases hne : k = (S 1).circle ∧ ∃ n : ℤ, θ' + n * (2 * π) = (S 1).time
    swap
    · exact Or.inr ⟨θ', φ', hc, hnθ, hnφ, hne⟩
    exfalso
    obtain ⟨rfl, n, hn⟩ := hne
    have hc' := H.data.shift hc n 0
    rw [hn] at hc'
    obtain ⟨rfl, m, hm⟩ := H.data.crossing_unique_snd hc' H.crossing
    rw [Int.cast_zero, zero_mul, add_zero] at hm
    have hθ1 : |θ + n * (2 * π) - (S 1).time| ≤ ρ := by
      rw [← hn, add_sub_add_right_eq_sub]
      linarith
    have hφ1 : |φ + (-m : ℤ) * (2 * π) - (S 0).time| ≤ ρ := by
      rw [show (S 0).time = φ' + (-m : ℤ) * (2 * π) by push_cast; linarith,
        add_sub_add_right_eq_sub]
      linarith
    refine H.not_near_jogged hθ1 hφ1 ?_ ?_
      (by rw [H.c'_add_int, H.c'_add_int]; exact h0) (by rw [H.c'_add_int, H.c'_add_int]; exact h1)
    · rcases (hr' _ hk).of_inHor hθ with ⟨-, hoff⟩ | ⟨n', h', hn'⟩
      · exact (hoff 1 rfl n).le
      · exfalso
        have hg := H.mem_middle 0 (x := θ + n' * (2 * π)) (by linarith [H.e_pos])
        rw [h', show θ + n' * (2 * π) = θ + n * (2 * π) + ((n' - n : ℤ) : ℝ) * (2 * π) by
          push_cast; ring] at hg
        have := ((H.turns 1).parity_eq (H.mem_gap 1 (show |θ + n * (2 * π) - (S 1).time| ≤ 3 * ρ by
          linarith)) hg).2
        have p0 := H.sites.parity 0
        have p1 := H.sites.parity 1
        simp at p0 p1
        omega
    · rcases H.of_inVert hj (hr' _ hj) hφ with ⟨-, hoff⟩ | ⟨n', h', hn'⟩
      · exact hoff rfl (-m)
      · exfalso
        have hg := H.mem_middle 1 (x := φ + n' * (2 * π)) (by linarith [H.e_pos])
        rw [h', show φ + n' * (2 * π) =
          φ + (-m : ℤ) * (2 * π) + ((n' - -m : ℤ) : ℝ) * (2 * π) by push_cast; ring] at hg
        have := ((H.turns 0).parity_eq (H.mem_gap 0
          (show |φ + (-m : ℤ) * (2 * π) - (S 0).time| ≤ 3 * ρ by linarith)) hg).2
        have p0 := H.sites.parity 0
        have p1 := H.sites.parity 1
        simp at p0 p1
        omega
  · refine Or.inr (Or.inl ?_)
    -- here `θ'` is a vertical time, so `θ` is in the middle of the vertical site
    obtain ⟨-, iv, hiv, hinv⟩ := H.margin.inside hc
    rcases (hr' k hk).of_inHor hθ with ⟨hh, -⟩ | ⟨n, h', hn⟩
    · exfalso
      obtain ⟨p, rfl⟩ : ∃ p, iv = 2 * p := ⟨iv / 2, by omega⟩
      exact (H.data.rail k hk).not_inVert_of_inHor hh
        ⟨p, Ioo_subset_Icc_self (hinv θ (by linarith))⟩
    · subst h'
      have h2 := H.abs_sub_time_lt 0 (θ := θ + n * (2 * π)) (by linarith [H.e_pos])
      have heq : θ' + n * (2 * π) = (S 0).time := by
        refine ((H.margin.separated hc 0 n).2 rfl).resolve_right fun hfar => ?_
        have h3 := abs_sub_le (θ' + n * (2 * π)) (θ + n * (2 * π)) (S 0).time
        rw [show θ' + n * (2 * π) - (θ + n * (2 * π)) = -(θ - θ') by ring, abs_neg] at h3
        linarith
      have hc' := H.data.shift hc 0 n
      rw [heq] at hc'
      obtain ⟨rfl, m, hm⟩ := H.data.crossing_unique_fst hc' H.crossing
      rw [Int.cast_zero, zero_mul, add_zero] at hm
      have hz := ((H.margin.height H.crossing (φ + (-m : ℤ) * (2 * π)) (θ + n * (2 * π))
        (by rw [show (S 1).time = φ' + (-m : ℤ) * (2 * π) by push_cast; linarith,
              add_sub_add_right_eq_sub]
            linarith) (by linarith)).2) H.wrong
      rw [H.data.data.c_add_int, H.data.data.c_add_int] at hz
      have a1 := abs_lt.1 (H.abs_sub_lt (S 0).circle θ 2)
      have a2 := abs_lt.1 (H.abs_sub_lt (S 1).circle φ 2)
      linarith [H.eps_le, H.eps_pos]

/-- The heights keep their order next to a crossing. -/
theorem height_near (H : IsJogged g a δ d r ρ ε G S t w e K Δ c') {k j : ℕ} {θ θ' φ φ' : ℝ}
    (hc : IsCrossing g a d r k θ' j φ') (hθ : |θ - θ'| < ρ / 4) (hφ : |φ - φ'| < ρ / 4) :
    c' k θ 2 ≠ c' j φ 2 ∧ (c' j φ 2 < c' k θ 2 → d.c j φ' 2 < d.c k θ' 2) := by
  have hρ := H.sites.pos
  obtain ⟨hlo, hhi⟩ := H.margin.height hc θ φ (by linarith) (by linarith)
  have a1 := abs_lt.1 (H.abs_sub_lt k θ 2)
  have a2 := abs_lt.1 (H.abs_sub_lt j φ 2)
  rcases lt_or_gt_of_ne (H.data.height_ne hc) with hlt | hlt
  · have := hlo hlt
    exact ⟨fun he => by linarith [H.eps_le, H.eps_pos],
      fun hn => by linarith [H.eps_le, H.eps_pos]⟩
  · exact ⟨fun he => by linarith [H.eps_le, H.eps_pos, hhi hlt], fun _ => hlt⟩

/-- **Next to an old crossing at most one time is left.** -/
theorem unique_near (H : IsJogged g a δ d r ρ ε G S t w e K Δ c') {k j : ℕ} {θ' φ' : ℝ}
    (hc : IsCrossing g a d r k θ' j φ')
    (hne : ¬(k = (S 1).circle ∧ ∃ n : ℤ, θ' + n * (2 * π) = (S 1).time)) {θa φa θb φb : ℝ}
    (ha : |θa - θ'| ≤ ρ) (ha' : |φa - φ'| ≤ ρ) (hb : |θb - θ'| ≤ ρ) (hb' : |φb - φ'| ≤ ρ)
    (ea : c' k θa 0 = c' j φa 0) (eb : c' k θb 0 = c' j φb 0) : θa = θb := by
  obtain ⟨⟨ih, hih, hinh⟩, iv, hiv, hinv⟩ := H.margin.inside hc
  have hρ := H.sites.pos
  have hdc : ∀ l, Differentiable ℝ (c' l) := fun l => (H.contDiff l).differentiable (by simp)
  have hoff : ∀ x, |x - φ'| ≤ 2 * ρ → deriv (c' j) x 0 = 0 := fun x hx => by
    have := (H.coord_off hc.lt_snd (s₀ := 0) (by simpa using hiv) (hinv x (by linarith))
      fun s hs n => by linarith [(H.off_middle hc hne s n).2 hs x hx, H.e_pos]).1
    simpa [fixAxis] using this
  have hon : ∀ x, |x - θ'| ≤ 2 * ρ → deriv (c' k) x 0 ≠ 0 := fun x hx => by
    have := (H.coord_off hc.lt_fst (s₀ := 1) (by simpa using hih) (hinh x (by linarith))
      fun s hs n => by linarith [(H.off_middle hc hne s n).1 hs x hx, H.e_pos]).2
    simpa [moveAxis] using this
  have hx : c' j φa 0 = c' j φb 0 := by
    rw [abs_le] at ha' hb'
    have key := fun x (hx : x ∈ Icc (φ' - ρ) (φ' + ρ)) => coord_eq_left (hdc j) (0 : Fin 3)
      (fun y hy => hoff y (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)) hx
    rw [key φa ⟨by linarith, by linarith⟩, key φb ⟨by linarith, by linarith⟩]
  rw [abs_le] at ha hb
  by_contra hne'
  obtain ⟨u, v, huv, hu, hv, he⟩ : ∃ u v, u < v ∧ θ' - ρ ≤ u ∧ v ≤ θ' + ρ ∧
      c' k u 0 = c' k v 0 := by
    rcases lt_or_gt_of_ne hne' with h | h
    · exact ⟨θa, θb, h, by linarith, by linarith, by rw [ea, eb, hx]⟩
    · exact ⟨θb, θa, h, by linarith, by linarith, by rw [ea, eb, hx]⟩
  obtain ⟨z, hz, hz'⟩ := exists_hasDerivAt_eq_slope (fun x => c' k x 0)
    (fun x => deriv (c' k) x 0) huv
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp (hdc k).continuous).continuousOn
    fun x _ => Rail.hasDerivAt_coord (hdc k x) 0
  rw [he, sub_self, zero_div] at hz'
  exact hon z (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩) hz'

end IsJogged

end Knot.SpineModel

end
