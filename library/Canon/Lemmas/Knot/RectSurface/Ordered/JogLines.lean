/-
The rails of jogged curves.
-/
import Canon.Lemmas.Knot.RectSurface.Ordered.Jogged

/-!
# Rails of jogged data

The new lines of jogged data are different from each other and from the old ones, and the common
points of the circles stay inside intervals of the old kind, so the jogged curves are rectilinear
data again (`Knot.SpineModel.IsJogged.isRectilinear`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Complex
open scoped ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ}

theorem eq_of_no_time_between {τ : ℤ → ℝ} (hτ : StrictMono τ) {i j : ℤ} {x y : ℝ}
    (hx : x ∈ Ioo (τ i) (τ (i + 1))) (hy : y ∈ Ioo (τ j) (τ (j + 1)))
    (h : ∀ p, ¬(x < τ p ∧ τ p < y) ∧ ¬(y < τ p ∧ τ p < x)) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd ⟨hx.2, (hτ.monotone (by omega : i + 1 ≤ j)).trans_lt hy.1⟩ (h (i + 1)).1
  · exact hij
  · exact absurd ⟨hy.2, (hτ.monotone (by omega : j + 1 ≤ i)).trans_lt hx.1⟩ (h (j + 1)).2

namespace IsJogged

variable {d : SpineData} {r : ℕ → Rail} {ρ ε G e K : ℝ} {S : Fin 2 → Site} {t w : Fin 2 → ℝ}
  {Δ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)} {c' : ℕ → ℝ → EuclideanSpace ℝ (Fin 3)}

theorem exists_rails (H : IsJogged g a δ d r ρ ε G S t w e K Δ c') :
    ∃ r' : ℕ → Rail, ∀ l < 2 * g, HasJogTimes r S t e ρ c' l (r' l) := by
  have hone : ∀ l, ∃ R : Rail, l < 2 * g → HasJogTimes r S t e ρ c' l R := fun l => by
    by_cases hl : l < 2 * g
    swap
    · exact ⟨r l, fun h => absurd h hl⟩
    obtain ⟨m, τ, hT, hJ, hI, hG⟩ := H.exists_turns hl
    obtain ⟨R, -, rfl, hR⟩ := hT.exists_rail ((H.contDiff l).differentiable (by simp))
      (H.periodic_c l)
    exact ⟨R, fun _ => ⟨hR, hJ, hI, hG⟩⟩
  choose r' hr' using hone
  exact ⟨r', hr'⟩

/-- A time of the gap of a site outside its middle is off all middles. -/
theorem off_of_gap (H : IsJogged g a δ d r ρ ε G S t w e K Δ c') (s : Fin 2) {y : ℝ}
    (hy : y ∈ Ioo ((r (S s).circle).τ (S s).index) ((r (S s).circle).τ ((S s).index + 1)))
    (hout : e / 2 < |y - t s|) (s' : Fin 2) (hs' : (S s').circle = (S s).circle) (n : ℤ) :
    e / 2 < |y + n * (2 * π) - t s'| := by
  by_contra hle
  have hg := H.mem_middle s' (x := y + n * (2 * π)) (by linarith [not_lt.1 hle, H.e_pos])
  rw [hs'] at hg
  obtain ⟨he, hp⟩ := (H.turns s).parity_eq hy hg
  have p0 := H.sites.parity s
  have p1 := H.sites.parity s'
  have hss : s' = s := Fin.ext (by omega)
  subst hss
  have hm : (0 : ℤ) < 2 * (r (S s').circle).m := by
    have := (H.turns s').pos
    omega
  have hn : n = 0 := by
    rcases mul_eq_zero.1 (show n * (2 * ((r (S s').circle).m : ℤ)) = 0 by linarith) with h | h
    exacts [h, absurd h hm.ne']
  rw [hn, Int.cast_zero, zero_mul, add_zero] at hle
  exact hle hout

/-- The line of a piece of a jogged interval. -/
theorem side_value (H : IsJogged g a δ d r ρ ε G S t w e K Δ c') (s : Fin 2) {x : ℝ}
    (hx : x ∈ Ioo ((r (S s).circle).τ (S s).index) ((r (S s).circle).τ ((S s).index + 1)))
    (hout : e / 2 < |x - t s|) :
    c' (S s).circle x (fixAxis s) = d.c (S s).circle (S s).time (fixAxis s) +
      w s * (ramp (t s - e / 2) (t s + e / 2) x - ramp (S s).low (S s).high (S s).time) := by
  have he := H.e_pos
  have hρ := H.sites.pos
  have hd : Differentiable ℝ (c' (S s).circle) := (H.contDiff _).differentiable (by simp)
  have hzero : ∀ y ∈ Ioo ((r (S s).circle).τ (S s).index) ((r (S s).circle).τ ((S s).index + 1)),
      e / 2 < |y - t s| → deriv (c' (S s).circle) y (fixAxis s) = 0 := fun y hy ho =>
    (H.coord_off (H.sites.lt s) (H.sites.parity s) hy fun s' hs' n =>
      H.off_of_gap s hy ho s' hs' n).1
  rcases lt_abs.1 hout with h | h
  · have hv := (H.apply_near s (θ := t s + e / 2) (by
      linarith [H.abs_sub_time_lt s (θ := t s + e / 2)
        (abs_le.2 ⟨by linarith, by linarith⟩)])).1
    rw [ramp_of_ge (by linarith) le_rfl] at hv
    rw [ramp_of_ge (by linarith) (by linarith), ← hv]
    have hg := H.mem_middle s (x := t s + e / 2) (abs_le.2 ⟨by linarith, by linarith⟩)
    exact coord_eq_left hd _ (fun y hy => hzero y ⟨hg.1.trans hy.1, hy.2.trans hx.2⟩
      (lt_abs.2 (Or.inl (by linarith [hy.1])))) ⟨by linarith, le_rfl⟩
  · have hv := (H.apply_near s (θ := t s - e / 2) (by
      linarith [H.abs_sub_time_lt s (θ := t s - e / 2)
        (abs_le.2 ⟨by linarith, by linarith⟩)])).1
    rw [ramp_of_le (by linarith) le_rfl] at hv
    rw [ramp_of_le (by linarith) (by linarith), ← hv]
    have hg := H.mem_middle s (x := t s - e / 2) (abs_le.2 ⟨by linarith, by linarith⟩)
    exact (coord_eq_left hd _ (fun y hy => hzero y ⟨hx.1.trans hy.1, hy.2.trans hg.2⟩
      (lt_abs.2 (Or.inr (by linarith [hy.2])))) ⟨by linarith, le_rfl⟩).symm

/-- The line of a middle. -/
theorem middle_value (H : IsJogged g a δ d r ρ ε G S t w e K Δ c') (s : Fin 2) {x : ℝ}
    (hx : |x - t s| ≤ e / 2) :
    c' (S s).circle x (moveAxis s) = d.c (S s.rev).circle (S s.rev).time (fixAxis s.rev) +
      w s.rev * (1 / 2 - ramp (S s.rev).low (S s.rev).high (S s.rev).time) := by
  have hx1 := H.abs_sub_time_lt s (θ := x) (by linarith [H.e_pos])
  rw [(H.apply_near s (θ := x) (by linarith [H.sites.pos])).2.1, pause_of_le H.e_pos hx, H.target s]
  have hc : d.c (S s).circle (S s).time (moveAxis s) =
      d.c (S s.rev).circle (S s.rev).time (fixAxis s.rev) := by
    fin_cases s
    exacts [H.crossing.eq_snd.symm, H.crossing.eq_fst]
  rw [hc]
  ring

/-- The shifts are small. -/
theorem abs_shift_lt (H : IsJogged g a δ d r ρ ε G S t w e K Δ c') (s : Fin 2) :
    |w s| < 4 * ε := by
  have he := H.e_pos
  have hρ := H.sites.pos
  have hn : ∀ x, |x - t s| ≤ e → |x - (S s).time| ≤ 2 * ρ := fun x hx => by
    linarith [H.abs_sub_time_lt s hx]
  have hp : |t s + e / 2 - t s| ≤ e := abs_le.2 ⟨by linarith, by linarith⟩
  have hm : |t s - e / 2 - t s| ≤ e := abs_le.2 ⟨by linarith, by linarith⟩
  have v1 := (H.apply_near s (hn _ hp)).1
  have v0 := (H.apply_near s (hn _ hm)).1
  rw [ramp_of_ge (by linarith) le_rfl] at v1
  rw [ramp_of_le (by linarith) le_rfl] at v0
  have hconst : ∀ x, |x - t s| ≤ e → d.c (S s).circle x (fixAxis s) =
      d.c (S s).circle (t s - e) (fixAxis s) := fun x hx => by
    rw [abs_le] at hx
    exact coord_eq_left (H.data.differentiable_c _) _ (fun y hy => ((H.turns s).coord
      (H.sites.parity s) (H.mem_middle s (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩))).1)
      (l := t s - e) (u := t s + e) ⟨by linarith, by linarith⟩
  have a1 := abs_lt.1 (H.abs_sub_lt (S s).circle (t s + e / 2) (fixAxis s))
  have a0 := abs_lt.1 (H.abs_sub_lt (S s).circle (t s - e / 2) (fixAxis s))
  rw [v1, hconst _ hp] at a1
  rw [v0, hconst _ hm] at a0
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- **The new lines are different.** -/
theorem line_injective (H : IsJogged g a δ d r ρ ε G S t w e K Δ c') {r' : ℕ → Rail}
    (hr' : ∀ l < 2 * g, HasJogTimes r S t e ρ c' l (r' l)) {k l : ℕ} (hk : k < 2 * g)
    (hl : l < 2 * g) {s₀ : Fin 2} {j j' : ℤ} (hj : j % 2 = ((s₀ : ℕ) : ℤ))
    (hj' : j' % 2 = ((s₀ : ℕ) : ℤ))
    (he : c' k ((r' k).τ j) (fixAxis s₀) = c' l ((r' l).τ j') (fixAxis s₀)) :
    k = l ∧ ∃ n : ℤ, j = j' + n * (2 * (r' k).m) := by
  classical
  have hρ := H.sites.pos
  have hep := H.eps_pos
  have he0 := H.e_pos
  -- every gap has a point with the value of its line, in one of two positions
  have hclass : ∀ (k : ℕ) (hk : k < 2 * g) (j : ℤ), j % 2 = ((s₀ : ℕ) : ℤ) →
      ∃ x ∈ Ioo ((r' k).τ j) ((r' k).τ (j + 1)),
        c' k ((r' k).τ j) (fixAxis s₀) = c' k x (fixAxis s₀) ∧
        ((∃ i, i % 2 = ((s₀ : ℕ) : ℤ) ∧ x ∈ Ioo ((r k).τ i) ((r k).τ (i + 1)) ∧
            ∀ s, (S s).circle = k → ∀ n : ℤ, e / 2 < |x + n * (2 * π) - t s|) ∨
          ∃ n : ℤ, (S s₀.rev).circle = k ∧
            x + n * (2 * π) ∈ Ioo (t s₀.rev - e / 2) (t s₀.rev + e / 2)) := by
    intro k hk j hj
    have hT := (hr' k hk).rail.turns ((H.contDiff k).differentiable (by simp))
    have hlt := hT.strictMono (lt_add_one j)
    obtain ⟨x, hx1, hx2⟩ : ∃ x, (r' k).τ j < x ∧ x < (r' k).τ (j + 1) := exists_between hlt
    refine ⟨x, ⟨hx1, hx2⟩, (coord_eq_left ((H.contDiff k).differentiable (by simp)) _
        (fun y hy => (hT.coord hj hy).1) ⟨hx1.le, hx2.le⟩).symm, ?_⟩
    rcases (hr' k hk).gap j x ⟨hx1, hx2⟩ with ⟨i, hi, hx, hoff⟩ | ⟨s, n, hs, hne, hx⟩
    · exact Or.inl ⟨i, hi ▸ hj, hx, hoff⟩
    · have hs' : s = s₀.rev := by
        have := parity_rev hne
        have h0 : s₀ = s.rev := Fin.ext (by omega)
        rw [h0, Fin.rev_rev]
      subst hs'
      exact Or.inr ⟨n, hs, hx⟩
  obtain ⟨x, hx, ex, hxc⟩ := hclass k hk j hj
  obtain ⟨y, hy, ey, hyc⟩ := hclass l hl j' hj'
  rw [ex, ey] at he
  -- a middle is near the line of the other site
  have hM : ∀ {k : ℕ} {x : ℝ} {n : ℤ}, (S s₀.rev).circle = k →
      x + n * (2 * π) ∈ Ioo (t s₀.rev - e / 2) (t s₀.rev + e / 2) →
      c' k x (fixAxis s₀) = d.c (S s₀).circle (S s₀).time (fixAxis s₀) +
        w s₀ * (1 / 2 - ramp (S s₀).low (S s₀).high (S s₀).time) := by
    intro k x n hk hx
    subst hk
    have := H.middle_value s₀.rev (x := x + n * (2 * π))
      (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    rw [H.c'_add_int, moveAxis_eq, Fin.rev_rev] at this
    exact this
  have htime : (S s₀).time ∈ Icc ((r (S s₀).circle).τ (S s₀).index)
      ((r (S s₀).circle).τ ((S s₀).index + 1)) :=
    Ioo_subset_Icc_self (H.mem_gap s₀ (by rw [sub_self, abs_zero]; linarith))
  -- an old piece and a middle have different lines
  have hOM : ∀ {k : ℕ} {x : ℝ} {i : ℤ}, k < 2 * g → i % 2 = ((s₀ : ℕ) : ℤ) →
      x ∈ Ioo ((r k).τ i) ((r k).τ (i + 1)) →
      (∀ s, (S s).circle = k → ∀ n : ℤ, e / 2 < |x + n * (2 * π) - t s|) →
      c' k x (fixAxis s₀) ≠ d.c (S s₀).circle (S s₀).time (fixAxis s₀) +
        w s₀ * (1 / 2 - ramp (S s₀).low (S s₀).high (S s₀).time) := by
    intro k x i hk hi hx hoff hv
    have hlt : |d.c k x (fixAxis s₀) - d.c (S s₀).circle (S s₀).time (fixAxis s₀)| < 8 * ε := by
      have a1 := abs_lt.1 (H.abs_sub_lt k x (fixAxis s₀))
      have a2 := abs_lt.1 (H.abs_shift_lt s₀)
      have b := ramp_mem (S s₀).low (S s₀).high (S s₀).time
      have a3 : |w s₀ * (1 / 2 - ramp (S s₀).low (S s₀).high (S s₀).time)| ≤ |w s₀| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (abs_le.2 ⟨by linarith [b.2], by linarith [b.1]⟩)
      have a4 := abs_le.1 (a3.trans (H.abs_shift_lt s₀).le)
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    obtain ⟨rfl, n, hn⟩ := H.lines k hk _ (H.sites.lt s₀) s₀ i (S s₀).index hi (H.sites.parity s₀)
      x (Ioo_subset_Icc_self hx) (S s₀).time htime hlt
    have hx' : x + (-n : ℤ) * (2 * π) ∈
        Ioo ((r (S s₀).circle).τ (S s₀).index) ((r (S s₀).circle).τ ((S s₀).index + 1)) := by
      rw [hn, show (S s₀).index + n * (2 * ((r (S s₀).circle).m : ℤ)) + 1 =
        (S s₀).index + 1 + n * (2 * (r (S s₀).circle).m) by ring,
        turnTimes_add_int (H.turns s₀).period, turnTimes_add_int (H.turns s₀).period] at hx
      push_cast
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hv' := H.side_value s₀ hx' (hoff s₀ rfl (-n))
    rw [H.c'_add_int, hv] at hv'
    have hA : ramp (t s₀ - e / 2) (t s₀ + e / 2) (x + (-n : ℤ) * (2 * π)) = 0 ∨
        ramp (t s₀ - e / 2) (t s₀ + e / 2) (x + (-n : ℤ) * (2 * π)) = 1 :=
      (H.ramp_cases s₀ (hoff s₀ rfl (-n)).le).imp And.left And.left
    have hw := H.shift_ne s₀
    rcases hA with h | h <;> rw [h] at hv' <;> exact hw (by linarith)
  rcases hxc with ⟨i, hi, hxi, hxo⟩ | ⟨n, hsk, hxm⟩ <;>
    rcases hyc with ⟨i', hi', hyi, hyo⟩ | ⟨n', hsl, hym⟩
  · have hlt : |d.c k x (fixAxis s₀) - d.c l y (fixAxis s₀)| < 8 * ε := by
      have a1 := abs_lt.1 (H.abs_sub_lt k x (fixAxis s₀))
      have a2 := abs_lt.1 (H.abs_sub_lt l y (fixAxis s₀))
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    obtain ⟨rfl, n, hn⟩ := H.lines k hk l hl s₀ i i' hi hi' x (Ioo_subset_Icc_self hxi) y
      (Ioo_subset_Icc_self hyi) hlt
    have hR := (hr' k hk).rail
    have hy' : y + n * (2 * π) ∈ Ioo ((r k).τ i) ((r k).τ (i + 1)) := by
      rw [hn, show i' + n * (2 * ((r k).m : ℤ)) + 1 = i' + 1 + n * (2 * (r k).m) by ring,
        (H.data.rail k hk).period_int, (H.data.rail k hk).period_int]
      exact ⟨by linarith [hyi.1], by linarith [hyi.2]⟩
    have hy'' : y + n * (2 * π) ∈ Ioo ((r' k).τ (j' + n * (2 * (r' k).m)))
        ((r' k).τ (j' + n * (2 * (r' k).m) + 1)) := by
      rw [show j' + n * (2 * ((r' k).m : ℤ)) + 1 = j' + 1 + n * (2 * (r' k).m) by ring,
        hR.period_int, hR.period_int]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    refine ⟨rfl, n, eq_of_no_time_between hR.strictMono hx hy'' fun p => ?_⟩
    by_contra hbet
    have hin : (r' k).τ p ∈ Ioo ((r k).τ i) ((r k).τ (i + 1)) := by
      rcases not_and_or.1 hbet with h | h <;> rw [not_not] at h
      · exact ⟨hxi.1.trans h.1, h.2.trans hy'.2⟩
      · exact ⟨hy'.1.trans h.1, h.2.trans hxi.2⟩
    rcases (hr' k hk).joint p with ⟨i₂, -, h₂⟩ | ⟨s, m, hs, hcase⟩
    · rw [h₂] at hin
      have := (H.data.rail k hk).strictMono.lt_iff_lt.1 hin.1
      have := (H.data.rail k hk).strictMono.lt_iff_lt.1 hin.2
      omega
    obtain ⟨z, hz, hzp⟩ : ∃ z, |z - t s| = e / 2 ∧ (r' k).τ p = z + m * (2 * π) := by
      rcases hcase with ⟨-, h⟩ | ⟨-, h⟩
      · exact ⟨_, by rw [show t s - e / 2 - t s = -(e / 2) by ring, abs_neg, abs_of_pos
          (by linarith)], h⟩
      · exact ⟨_, by rw [show t s + e / 2 - t s = e / 2 by ring, abs_of_pos (by linarith)], h⟩
    subst hs
    rw [hzp] at hin
    obtain ⟨hi₂, hpar⟩ := (H.turns s).parity_eq (H.mem_middle s (x := z) (by linarith)) hin
    obtain rfl : s = s₀ := Fin.ext (by
      have := H.sites.parity s
      omega)
    have hback : ∀ z', z' ∈ Ioo ((r (S s).circle).τ i) ((r (S s).circle).τ (i + 1)) →
        z' + (-m : ℤ) * (2 * π) ∈
          Ioo ((r (S s).circle).τ (S s).index) ((r (S s).circle).τ ((S s).index + 1)) := fun z' hz' => by
      rw [hi₂, show (S s).index + m * (2 * ((r (S s).circle).m : ℤ)) + 1 =
        (S s).index + 1 + m * (2 * (r (S s).circle).m) by ring,
        turnTimes_add_int (H.turns s).period, turnTimes_add_int (H.turns s).period] at hz'
      push_cast
      exact ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
    have hxo' := hxo s rfl (-m)
    have hyo' : e / 2 < |y + n * (2 * π) + (-m : ℤ) * (2 * π) - t s| := by
      have := hyo s rfl (n + -m)
      rwa [Int.cast_add, add_mul, ← add_assoc] at this
    have vx := H.side_value s (hback _ hxi) hxo'
    have vy := H.side_value s (hback _ hy') hyo'
    rw [H.c'_add_int] at vx
    rw [H.c'_add_int, H.c'_add_int] at vy
    have hz1 := abs_le.1 hz.le
    rw [hzp] at hbet
    have hne : ∀ u v : ℝ, u < z → z < v → e / 2 < |u - t s| → e / 2 < |v - t s| →
        ramp (t s - e / 2) (t s + e / 2) u = 0 ∧ ramp (t s - e / 2) (t s + e / 2) v = 1 :=
      fun u v huz hzv hu hv => by
      rcases lt_abs.1 hu with h | h
      · linarith
      rcases lt_abs.1 hv with h' | h'
      · exact ⟨ramp_of_le (by linarith) (by linarith), ramp_of_ge (by linarith) (by linarith)⟩
      · linarith
    push_cast at hxo' hyo' vx vy
    rcases not_and_or.1 hbet with h | h <;> rw [not_not] at h
    · obtain ⟨e0, e1⟩ := hne _ _ (by linarith [h.1]) (by linarith [h.2]) hxo' hyo'
      rw [e0] at vx
      rw [e1] at vy
      exact H.shift_ne s (by linarith)
    · obtain ⟨e0, e1⟩ := hne _ _ (by linarith [h.1]) (by linarith [h.2]) hyo' hxo'
      rw [e0] at vy
      rw [e1] at vx
      exact H.shift_ne s (by linarith)
  · exact absurd (he.trans (hM hsl hym)) (hOM hk hi hxi hxo)
  · exact absurd (he.symm.trans (hM hsk hxm)) (hOM hl hi' hyi hyo)
  · obtain rfl : k = l := hsk.symm.trans hsl
    have hR := (hr' k hk).rail
    have hy'' : y + (n' - n : ℤ) * (2 * π) ∈ Ioo ((r' k).τ (j' + (n' - n) * (2 * (r' k).m)))
        ((r' k).τ (j' + (n' - n) * (2 * (r' k).m) + 1)) := by
      rw [show j' + (n' - n) * (2 * ((r' k).m : ℤ)) + 1 = j' + 1 + (n' - n) * (2 * (r' k).m) by ring,
        hR.period_int, hR.period_int]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    refine ⟨rfl, n' - n, eq_of_no_time_between hR.strictMono hx hy'' fun p => ?_⟩
    by_contra hbet
    have hin : (r' k).τ p + n * (2 * π) ∈ Ioo (t s₀.rev - e / 2) (t s₀.rev + e / 2) := by
      push_cast at hbet
      rcases not_and_or.1 hbet with h | h <;> rw [not_not] at h
      · exact ⟨by linarith [h.1, hxm.1], by linarith [h.2, hym.2]⟩
      · exact ⟨by linarith [h.1, hym.1], by linarith [h.2, hxm.2]⟩
    have hg := H.mem_middle s₀.rev (x := (r' k).τ p + n * (2 * π))
      (abs_le.2 ⟨by linarith [hin.1], by linarith [hin.2]⟩)
    rw [hsk] at hg
    rcases (hr' k hk).joint p with ⟨i₂, -, h₂⟩ | ⟨s, m, hs, hcase⟩
    · rw [h₂, ← (H.data.rail k hk).period_int] at hg
      have := (H.data.rail k hk).strictMono.lt_iff_lt.1 hg.1
      have := (H.data.rail k hk).strictMono.lt_iff_lt.1 hg.2
      omega
    obtain ⟨z, hz, hzp⟩ : ∃ z, |z - t s| = e / 2 ∧ (r' k).τ p = z + m * (2 * π) := by
      rcases hcase with ⟨-, h⟩ | ⟨-, h⟩
      · exact ⟨_, by rw [show t s - e / 2 - t s = -(e / 2) by ring, abs_neg, abs_of_pos
          (by linarith)], h⟩
      · exact ⟨_, by rw [show t s + e / 2 - t s = e / 2 by ring, abs_of_pos (by linarith)], h⟩
    rw [hzp, add_assoc, ← add_mul, ← Int.cast_add] at hg hin
    subst hs
    obtain ⟨hi₂, hpar⟩ := (H.turns s).parity_eq (H.mem_middle s (x := z) (by linarith)) hg
    have p0 := H.sites.parity s
    have p1 := H.sites.parity s₀.rev
    obtain rfl : s = s₀.rev := Fin.ext (by omega)
    have hm : (0 : ℤ) < 2 * (r (S s₀.rev).circle).m := by
      have := (H.turns s₀.rev).pos
      omega
    have h0 : m + n = 0 := by
      rcases mul_eq_zero.1
        (show (m + n) * (2 * ((r (S s₀.rev).circle).m : ℤ)) = 0 by linarith) with h | h
      exacts [h, absurd h hm.ne']
    rw [h0, Int.cast_zero, zero_mul, add_zero] at hin
    have := abs_lt.2 ⟨show -(e / 2) < z - t s₀.rev by linarith [hin.1],
      show z - t s₀.rev < e / 2 by linarith [hin.2]⟩
    linarith

/-- Next to a common point there is no new turning time. -/
theorem no_joint_near_mark (H : IsJogged g a δ d r ρ ε G S t w e K Δ c') {l : ℕ} {R : Rail}
    (hR : HasJogTimes r S t e ρ c' l R) {i : ℤ} {μ : ℝ} (n : ℤ)
    (hμ : (l + 1 < 2 * g ∧ μ = π + n * (2 * π)) ∨ (0 < l ∧ μ = n * (2 * π)))
    (hgap : ∀ x, |x - μ| ≤ 4 * ρ → x ∈ Ioo ((r l).τ i) ((r l).τ (i + 1))) (hl : l < 2 * g)
    (p : ℤ) : ρ < |R.τ p - μ| := by
  by_contra hle
  rcases hR.joint p with ⟨i₂, -, h₂⟩ | ⟨s, m, rfl, hcase⟩
  · have hg := hgap _ (show |R.τ p - μ| ≤ 4 * ρ by linarith [not_lt.1 hle, H.sites.pos])
    rw [h₂] at hg
    have := (H.data.rail l hl).strictMono.lt_iff_lt.1 hg.1
    have := (H.data.rail l hl).strictMono.lt_iff_lt.1 hg.2
    omega
  obtain ⟨z, hz, hzp⟩ : ∃ z, |z - t s| ≤ e ∧ R.τ p = z + m * (2 * π) := by
    rcases hcase with ⟨-, h⟩ | ⟨-, h⟩
    exacts [⟨_, abs_le.2 ⟨by linarith [H.e_pos], by linarith [H.e_pos]⟩, h⟩,
      ⟨_, abs_le.2 ⟨by linarith [H.e_pos], by linarith [H.e_pos]⟩, h⟩]
  have h1 := H.abs_sub_time_lt s hz
  have h2 := (H.sites.in_window s).1
  have h3 : (S s).radius + ρ < |μ + (-m : ℤ) * (2 * π) - (S s).centre| := by
    rcases hμ with ⟨hl', rfl⟩ | ⟨hl', rfl⟩
    · have := (H.sites.mark_far s (n + -m)).1 hl'
      rwa [Int.cast_add, add_mul, ← add_assoc] at this
    · have := (H.sites.mark_far s (n + -m)).2 hl'
      rwa [Int.cast_add, add_mul] at this
  rw [hzp] at hle
  have h4 := abs_sub_le (μ + (-m : ℤ) * (2 * π)) z (S s).centre
  have h5 := abs_sub_le z (S s).time (S s).centre
  rw [show μ + ((-m : ℤ) : ℝ) * (2 * π) - z = -(z + m * (2 * π) - μ) by push_cast; ring,
    abs_neg] at h4
  linarith [not_lt.1 hle, H.sites.pos]

/-- Next to a common point the kind of the interval is the old one. -/
theorem gap_at_mark (H : IsJogged g a δ d r ρ ε G S t w e K Δ c') {l : ℕ} {R : Rail}
    (hR : HasJogTimes r S t e ρ c' l R) {i : ℤ} {μ : ℝ} (n : ℤ) {s₀ : Fin 2}
    (hi : i % 2 = ((s₀ : ℕ) : ℤ))
    (hμ : (l + 1 < 2 * g ∧ μ = π + n * (2 * π)) ∨ (0 < l ∧ μ = n * (2 * π)))
    (hgap : ∀ x, |x - μ| ≤ 4 * ρ → x ∈ Ioo ((r l).τ i) ((r l).τ (i + 1))) (hl : l < 2 * g)
    {θ : ℝ} (hθ : |θ - μ| ≤ ρ) :
    ∃ p, p % 2 = ((s₀ : ℕ) : ℤ) ∧ θ ∈ Ioo (R.τ p) (R.τ (p + 1)) := by
  obtain ⟨p, hp1, hp2⟩ := turnTimes_exists_gap hR.rail.strictMono hR.rail.period θ
  have hlt : R.τ p < θ := hp1.lt_of_ne fun he => by
    have := H.no_joint_near_mark hR n hμ hgap hl p
    rw [he] at this
    linarith
  refine ⟨p, ?_, hlt, hp2⟩
  by_contra hne
  have hp : p % 2 = ((s₀.rev : ℕ) : ℤ) := parity_rev hne
  have h1 := ((hR.rail.turns ((H.contDiff l).differentiable (by simp))).coord hp
    (θ := θ) ⟨hlt, hp2⟩).2
  rw [← fixAxis_eq, (H.eq_near_mark n hμ hθ).2] at h1
  exact h1 (((H.data.rail l hl).turns (H.data.differentiable_c l)).coord hi
    (hgap θ (by linarith [H.sites.pos]))).1

/-- **Jogged curves are rectilinear data.** -/
theorem isRectilinear (H : IsJogged g a δ d r ρ ε G S t w e K Δ c') {r' : ℕ → Rail}
    (hr' : ∀ l < 2 * g, HasJogTimes r S t e ρ c' l (r' l)) {δ' : ℝ} (hle : δ' ≤ δ)
    (hrad : ∀ k < 2 * g, ∀ θ : ℝ,
      (|(loopX a k θ).re - a (k + 1)| ≤ δ' → ∃ n : ℤ, |θ - (π + n * (2 * π))| < ρ) ∧
      (|(loopX a k θ).re - a k| ≤ δ' → ∃ n : ℤ, |θ - n * (2 * π)| < ρ))
    (hbad : ∀ (s : Fin 2) (n : ℤ), t s - e / 2 ≠ n * π ∧ t s + e / 2 ≠ n * π) :
    IsRectilinear g a δ' { d with c := c' } r' where
  data :=
    { smooth_c := H.contDiff
      smooth_ν := H.data.data.smooth_ν
      periodic_c := H.periodic_c
      periodic_ν := H.data.data.periodic_ν
      compat_fst := fun k hk θ hθ => by
        obtain ⟨n, hn⟩ := (hrad k (by omega) θ).1 hθ
        obtain ⟨e1, e2⟩ := H.eq_near_mark n (Or.inl ⟨hk, rfl⟩) hn.le
        obtain ⟨c1, c2⟩ := H.data.data.compat_fst k hk θ (hθ.trans hle)
        exact ⟨c1.trans e1.symm, by rw [c2, e2]⟩
      compat_snd := fun k hk θ hθ => by
        obtain ⟨n, hn⟩ := (hrad (k + 1) hk θ).2 hθ
        obtain ⟨e1, e2⟩ := H.eq_near_mark n (Or.inr ⟨Nat.succ_pos k, rfl⟩) hn.le
        obtain ⟨c1, c2⟩ := H.data.data.compat_snd k hk θ (hθ.trans hle)
        exact ⟨c1.trans e1.symm, by rw [c2, e2]⟩ }
  rail k hk := (hr' k hk).rail
  inj_X k hk j hj q q' he := by
    rw [← ((hr' k hk).rail.start_vertI q).1, ← ((hr' j hj).rail.start_vertI q').1] at he
    obtain ⟨rfl, n, hn⟩ := H.line_injective hr' hk hj (s₀ := 0) (j := 2 * q) (j' := 2 * q')
      (by simp) (by simp) he
    exact ⟨rfl, n, by linarith⟩
  inj_Y k hk j hj q q' he := by
    rw [← ((hr' k hk).rail.end_vertI q).2, ← ((hr' j hj).rail.end_vertI q').2] at he
    obtain ⟨rfl, n, hn⟩ := H.line_injective hr' hk hj (s₀ := 1) (j := 2 * q + 1)
      (j' := 2 * q' + 1) (by simp [Int.add_emod]) (by simp [Int.add_emod]) he
    exact ⟨rfl, n, by linarith⟩
  window_fst k hk θ hθ := by
    obtain ⟨n, hn⟩ := (hrad k (by omega) θ).1 hθ
    obtain ⟨i, hi, hgap⟩ := H.margin.mark_fst k hk n
    obtain ⟨p, hp, hmem⟩ := H.gap_at_mark (hr' k (by omega)) n (s₀ := 1) (by simpa using hi)
      (Or.inl ⟨hk, rfl⟩) hgap (by omega) hn.le
    obtain ⟨q, rfl⟩ : ∃ q, p = 2 * q + 1 := ⟨p / 2, by simp at hp; omega⟩
    exact ⟨q, by rwa [show 2 * q + 1 + 1 = 2 * q + 2 by ring] at hmem⟩
  window_snd k hk θ hθ := by
    obtain ⟨n, hn⟩ := (hrad (k + 1) hk θ).2 hθ
    obtain ⟨i, hi, hgap⟩ := H.margin.mark_snd k hk n
    obtain ⟨p, hp, hmem⟩ := H.gap_at_mark (hr' (k + 1) hk) n (s₀ := 0) (by simpa using hi)
      (Or.inr ⟨Nat.succ_pos k, rfl⟩) hgap hk hn.le
    obtain ⟨q, rfl⟩ : ∃ q, p = 2 * q := ⟨p / 2, by simp at hp; omega⟩
    exact ⟨q, hmem⟩
  joint_ne k hk i n := by
    rcases (hr' k hk).joint i with ⟨i', -, h'⟩ | ⟨s, m, -, ⟨-, h'⟩ | ⟨-, h'⟩⟩ <;> rw [h']
    · exact H.data.joint_ne k hk i' n
    · exact fun h => (hbad s (n - 2 * m)).1 (by push_cast; linarith)
    · exact fun h => (hbad s (n - 2 * m)).2 (by push_cast; linarith)
  axis_A := H.data.axis_A
  axis_B := H.data.axis_B
  axis_D := H.data.axis_D
  crossing k hk j hj q q' θ hθ φ hφ h0 h1 := by
    rcases H.coincidence hr' hk hj ⟨q, hθ⟩ ⟨q', hφ⟩ h0 h1 with h | h | ⟨θ', φ', hc, a1, a2, -⟩
    exacts [Or.inl h, Or.inr h.ne, Or.inr (H.height_near hc a1 a2).1]

end IsJogged

end Knot.SpineModel

end
