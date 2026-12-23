/-
The curves changed by the two jogs of a crossing.
-/
import Canon.Lemmas.Knot.RectSurface.Ordered.Jog
import Canon.Lemmas.Knot.RectSurface.Ordered.Sites

/-!
# Two jogs at a crossing

`Knot.SpineModel.IsChange` says that curves differ from rectilinear ones by two small jogs at the
sites of a crossing.  Their velocities differ only next to the two times and on the two ways back
(`Knot.SpineModel.IsChange.deriv_cases`); so they have turning times, the old ones and two more on
each of the two sites (`Knot.SpineModel.IsChange.exists_turns`), and next to the two times they
are given by explicit formulas (`Knot.SpineModel.IsChange.apply_near`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Complex
open scoped ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ}

/-- The coordinate kept on the intervals of the kind `s`. -/
def fixAxis (s : Fin 2) : Fin 3 := ![0, 1] s

/-- The coordinate moving on the intervals of the kind `s`. -/
def moveAxis (s : Fin 2) : Fin 3 := ![1, 0] s

/-- The sign of the turn at the beginning of an interval of the kind `s`. -/
def turnSign (s : Fin 2) : ℝ := ![1, -1] s

theorem moveAxis_ne_fixAxis (s : Fin 2) : moveAxis s ≠ fixAxis s := by fin_cases s <;> decide

theorem two_ne_fixAxis (s : Fin 2) : (2 : Fin 3) ≠ fixAxis s := by fin_cases s <;> decide

theorem two_ne_moveAxis (s : Fin 2) : (2 : Fin 3) ≠ moveAxis s := by fin_cases s <;> decide

theorem moveAxis_eq (s : Fin 2) : moveAxis s = fixAxis s.rev := by fin_cases s <;> rfl

theorem fixAxis_eq (s : Fin 2) : fixAxis s = moveAxis s.rev := by fin_cases s <;> rfl

theorem parity_rev {i : ℤ} {s : Fin 2} (h : i % 2 ≠ ((s : ℕ) : ℤ)) :
    i % 2 = ((s.rev : ℕ) : ℤ) := by
  fin_cases s <;> simp at h ⊢ <;> omega

theorem Turns.coord {m : ℕ} {τ : ℤ → ℝ} {c : ℝ → EuclideanSpace ℝ (Fin 3)} (h : Turns m τ c)
    {i : ℤ} {s : Fin 2} (hi : i % 2 = ((s : ℕ) : ℤ)) {θ : ℝ} (hθ : θ ∈ Ioo (τ i) (τ (i + 1))) :
    deriv c θ (fixAxis s) = 0 ∧ deriv c θ (moveAxis s) ≠ 0 := by
  fin_cases s
  exacts [h.vertical i hi θ hθ, h.horizontal i hi θ hθ]

theorem Turns.height {m : ℕ} {τ : ℤ → ℝ} {c : ℝ → EuclideanSpace ℝ (Fin 3)} (h : Turns m τ c)
    {i : ℤ} {s : Fin 2} (hi : i % 2 = ((s : ℕ) : ℤ)) :
    0 < turnSign s * deriv c (τ i) 2 := by
  fin_cases s
  · simpa [turnSign] using h.up i hi
  · simpa [turnSign] using h.down i hi

theorem Turns.parity_eq {m : ℕ} {τ : ℤ → ℝ} {c : ℝ → EuclideanSpace ℝ (Fin 3)} (h : Turns m τ c)
    {i i' : ℤ} {θ : ℝ} {n : ℤ} (hθ : θ ∈ Ioo (τ i) (τ (i + 1)))
    (hθ' : θ + n * (2 * π) ∈ Ioo (τ i') (τ (i' + 1))) :
    i' = i + n * (2 * m) ∧ i' % 2 = i % 2 := by
  have e1 := turnTimes_add_int h.period i n
  have e2 := turnTimes_add_int h.period (i + 1) n
  have h1 := h.strictMono.lt_iff_lt.1
    (show τ (i + n * (2 * m)) < τ (i' + 1) by rw [e1]; linarith [hθ.1, hθ'.2])
  have h2 := h.strictMono.lt_iff_lt.1
    (show τ i' < τ (i + 1 + n * (2 * m)) by rw [e2]; linarith [hθ.2, hθ'.1])
  have e : i' = i + n * (2 * m) := by omega
  refine ⟨e, ?_⟩
  rw [e, show i + n * (2 * (m : ℤ)) = i + n * m * 2 by ring, Int.add_mul_emod_self_right]

/-- Turning times that repeat leave every time in some gap. -/
theorem turnTimes_exists_gap {m : ℕ} {τ : ℤ → ℝ} (hτ : StrictMono τ)
    (hper : ∀ i, τ (i + 2 * m) = τ i + 2 * π) (θ : ℝ) : ∃ i, θ ∈ Ico (τ i) (τ (i + 1)) := by
  obtain ⟨n, hn⟩ := exists_int_gt ((θ - τ 0) / (2 * π))
  obtain ⟨n', hn'⟩ := exists_int_lt ((θ - τ 0) / (2 * π))
  rw [div_lt_iff₀ Real.two_pi_pos] at hn
  rw [lt_div_iff₀ Real.two_pi_pos] at hn'
  have e := turnTimes_add_int hper 0
  simp only [zero_add] at e
  obtain ⟨i, hi, hmax⟩ := Int.exists_greatest_of_bdd (P := fun i => τ i ≤ θ)
    ⟨n * (2 * m), fun i hi => (hτ.lt_iff_lt.1 (hi.trans_lt (by rw [e]; linarith))).le⟩
    ⟨n' * (2 * m), by rw [e]; linarith⟩
  exact ⟨i, hi, not_le.1 fun h' => by linarith [hmax _ h']⟩

theorem Turns.congr {m : ℕ} {τ : ℤ → ℝ} {c c' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : Turns m τ c) (hd : ∀ θ, deriv c' θ = deriv c θ) : Turns m τ c' where
  pos := h.pos
  strictMono := h.strictMono
  period := h.period
  vertical i hi θ hθ := by rw [hd]; exact h.vertical i hi θ hθ
  horizontal i hi θ hθ := by rw [hd]; exact h.horizontal i hi θ hθ
  up i hi := by rw [hd]; exact h.up i hi
  down i hi := by rw [hd]; exact h.down i hi

/-- The curves `c'` differ from those of `d` by the jogs at the times `t` with shifts `w`. -/
structure IsChange (g : ℕ) (a : ℕ → ℝ) (δ : ℝ) (d : SpineData) (r : ℕ → Rail) (ρ : ℝ)
    (S : Fin 2 → Site) (t w : Fin 2 → ℝ) (e K : ℝ) (Δ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3))
    (c' : ℕ → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  data : IsRectilinear g a δ d r
  sites : AreSites g r ρ S
  e_pos : 0 < e
  near : ∀ s, |t s - (S s).time| + e ≤ ρ
  shift_ne : ∀ s, w s ≠ 0
  steep : ∀ s θ, |deriv (d.c (S s).circle) θ 2| < K * deriv Real.smoothTransition (3 / 4)
  gentle : ∀ s, ∀ θ ∈ Icc (S s).low (S s).high, |w s * deriv (ramp (S s).low (S s).high) θ| <
    |deriv (d.c (S s).circle) θ (fixAxis s)|
  smooth : ∀ s, ContDiff ℝ ∞ (Δ s)
  periodic : ∀ s, Periodic (Δ s) (2 * π)
  jog : ∀ s θ, |θ - (S s).centre| ≤ π →
    Δ s θ = jogField (d.c (S s).circle) (fixAxis s) (moveAxis s) (t s) e (S s).low (S s).high (w s)
      (turnSign s * K) θ ∧
    deriv (Δ s) θ = deriv (jogField (d.c (S s).circle) (fixAxis s) (moveAxis s) (t s) e (S s).low
      (S s).high (w s) (turnSign s * K)) θ
  eq : ∀ l θ, c' l θ = d.c l θ + (if (S 0).circle = l then Δ 0 θ else 0) +
    (if (S 1).circle = l then Δ 1 θ else 0)

namespace IsChange

variable {d : SpineData} {r : ℕ → Rail} {ρ e K : ℝ} {S : Fin 2 → Site} {t w : Fin 2 → ℝ}
  {Δ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)} {c' : ℕ → ℝ → EuclideanSpace ℝ (Fin 3)}

theorem turns (H : IsChange g a δ d r ρ S t w e K Δ c') (s : Fin 2) :
    Turns (r (S s).circle).m (r (S s).circle).τ (d.c (S s).circle) :=
  (H.data.rail _ (H.sites.lt s)).turns (H.data.differentiable_c _)

/-- Points next to the time of a site are inside its gap. -/
theorem mem_gap (H : IsChange g a δ d r ρ S t w e K Δ c') (s : Fin 2) {θ : ℝ}
    (hθ : |θ - (S s).time| ≤ 3 * ρ) :
    θ ∈ Ioo ((r (S s).circle).τ (S s).index) ((r (S s).circle).τ ((S s).index + 1)) := by
  obtain ⟨h1, h2⟩ := H.sites.time_mem s
  rw [abs_le] at hθ
  exact ⟨by linarith [H.sites.pos], by linarith [H.sites.pos]⟩

theorem mem_back (H : IsChange g a δ d r ρ S t w e K Δ c') (s : Fin 2) {θ : ℝ}
    (hθ : θ ∈ Icc (S s).low (S s).high) :
    θ ∈ Ioo ((r (S s).circle).τ (S s).back) ((r (S s).circle).τ ((S s).back + 1)) :=
  ⟨by linarith [(H.sites.back_mem s).1, hθ.1, H.sites.pos],
    by linarith [(H.sites.back_mem s).2.2, hθ.2, H.sites.pos]⟩

/-- The time of a jog is next to that of its site. -/
theorem abs_sub_time_lt (H : IsChange g a δ d r ρ S t w e K Δ c') (s : Fin 2) {θ : ℝ}
    (hθ : |θ - t s| ≤ e) : |θ - (S s).time| ≤ ρ := by
  have := abs_sub_le θ (t s) (S s).time
  linarith [H.near s]

theorem periodic_deriv_c (H : IsChange g a δ d r ρ S t w e K Δ c') (l : ℕ) (θ : ℝ) (n : ℤ) :
    deriv (d.c l) (θ + n * (2 * π)) = deriv (d.c l) θ := by
  simpa using (periodic_deriv (H.data.data.periodic_c l)).int_mul n θ

/-- One change moves only next to its time and on its way back. -/
theorem cases_jog (H : IsChange g a δ d r ρ S t w e K Δ c') (s : Fin 2) (θ : ℝ) :
    deriv (Δ s) θ = 0 ∨
    (∃ n : ℤ, θ + n * (2 * π) ∈ Icc (S s).low (S s).high ∧
      deriv (Δ s) θ (fixAxis s) = -(w s * deriv (ramp (S s).low (S s).high) (θ + n * (2 * π))) ∧
      deriv (Δ s) θ (moveAxis s) = 0 ∧ deriv (Δ s) θ 2 = 0) ∨
    ∃ n : ℤ, |θ + n * (2 * π) - t s| < e ∧
      deriv (Δ s) θ (fixAxis s) =
        w s * deriv (ramp (t s - e / 2) (t s + e / 2)) (θ + n * (2 * π)) ∧
      deriv (Δ s) θ (moveAxis s) = deriv (d.c (S s).circle) (pause (t s) e (θ + n * (2 * π)))
        (moveAxis s) * deriv (pause (t s) e) (θ + n * (2 * π)) -
          deriv (d.c (S s).circle) θ (moveAxis s) ∧
      deriv (Δ s) θ 2 = turnSign s * K * deriv (dip (t s) e) (θ + n * (2 * π)) := by
  have hc := H.data.data.smooth_c (S s).circle
  obtain ⟨hb1, hb2, hb3⟩ := H.sites.back_mem s
  obtain ⟨n, hn⟩ := exists_translate θ (S s).centre
  set x := θ + n * (2 * π) with hxdef
  have hd : deriv (Δ s) θ = deriv (jogField (d.c (S s).circle) (fixAxis s) (moveAxis s) (t s) e
      (S s).low (S s).high (w s) (turnSign s * K)) x := by
    rw [← (H.jog s x hn).2]
    exact (by simpa using ((periodic_deriv (H.periodic s)).int_mul n θ).symm)
  by_cases hx : e ≤ |x - t s|
  · by_cases hx' : x ∈ Ioo (S s).low (S s).high
    · refine Or.inr (Or.inl ⟨n, Ioo_subset_Icc_self hx', ?_, ?_, ?_⟩)
      · have hmid : x ∉ Ioo (t s - e / 2) (t s + e / 2) := fun hm => by
          have : |x - t s| < e / 2 := abs_lt.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩
          linarith [H.e_pos]
        rw [hd, deriv_jogField_fst hc, deriv_ramp_eq_zero (by linarith [H.e_pos]) hmid]
        ring
      · rw [hd, deriv_jogField_snd hc (moveAxis_ne_fixAxis s), deriv_pause_eq_one H.e_pos hx,
          pause_of_ge H.e_pos hx]
        ring
      · rw [hd, deriv_jogField_height hc (two_ne_fixAxis s) (two_ne_moveAxis s),
          deriv_dip_eq_zero H.e_pos hx, mul_zero]
    · exact Or.inl (hd.trans (deriv_jogField_eq_zero hc (moveAxis_ne_fixAxis s) (two_ne_fixAxis s)
        (two_ne_moveAxis s) H.e_pos hb2 hx hx' _ _))
  · refine Or.inr (Or.inr ⟨n, not_le.1 hx, ?_, ?_, ?_⟩)
    · have hout : x ∉ Ioo (S s).low (S s).high := fun hm => by
        have := H.sites.apart s s rfl 0 x (Ioo_subset_Icc_self hm)
        simp only [Int.cast_zero, zero_mul, add_zero] at this
        linarith [H.abs_sub_time_lt s (not_le.1 hx).le, H.sites.pos]
      rw [hd, deriv_jogField_fst hc, deriv_ramp_eq_zero hb2 hout, sub_zero]
    · rw [hd, deriv_jogField_snd hc (moveAxis_ne_fixAxis s), ← H.periodic_deriv_c _ θ n]
    · rw [hd, deriv_jogField_height hc (two_ne_fixAxis s) (two_ne_moveAxis s)]

/-- Where one change moves, the other does not. -/
theorem not_both (H : IsChange g a δ d r ρ S t w e K Δ c')
    (hl : (S 0).circle = (S 1).circle) (θ : ℝ) :
    deriv (Δ 0) θ = 0 ∨ deriv (Δ 1) θ = 0 := by
  by_contra hno
  rw [not_or] at hno
  -- the kind of the interval at a moving time
  have key : ∀ s : Fin 2, deriv (Δ s) θ ≠ 0 →
      (∃ n : ℤ, θ + n * (2 * π) ∈ Icc (S s).low (S s).high) ∨
        ∃ n : ℤ, |θ + n * (2 * π) - (S s).time| ≤ ρ := fun s hs => by
    rcases H.cases_jog s θ with h | ⟨n, hn, -⟩ | ⟨n, hn, -⟩
    exacts [absurd h hs, Or.inl ⟨n, hn⟩, Or.inr ⟨n, H.abs_sub_time_lt s hn.le⟩]
  have ht := H.turns 0
  have hshift : ∀ {x : ℝ} (n n' : ℤ), θ + n * (2 * π) = x →
      θ + n' * (2 * π) = x + (n' - n : ℤ) * (2 * π) := fun n n' hx => by
    rw [← hx]; push_cast; ring
  have hzero : ∀ s, (S s).circle = (S 0).circle := fun s => by
    fin_cases s
    exacts [rfl, hl.symm]
  rcases key 0 hno.1 with ⟨n, hn⟩ | ⟨n, hn⟩ <;> rcases key 1 hno.2 with ⟨n', hn'⟩ | ⟨n', hn'⟩
  · have e1 := H.mem_back 1 hn'
    rw [hzero 1, hshift n n' rfl] at e1
    have := (ht.parity_eq (H.mem_back 0 hn) e1).2
    have p0 := H.sites.back_parity 0
    have p1 := H.sites.back_parity 1
    simp at p0 p1
    omega
  · have := H.sites.apart 0 1 hl (n' - n) _ hn
    rw [← hshift n n' rfl] at this
    linarith [H.sites.pos]
  · have := H.sites.apart 1 0 hl.symm (n - n') _ hn'
    rw [← hshift n' n rfl] at this
    linarith [H.sites.pos]
  · have e1 := H.mem_gap 1 (show |θ + n' * (2 * π) - (S 1).time| ≤ 3 * ρ by linarith [H.sites.pos])
    rw [hzero 1, hshift n n' rfl] at e1
    have := (ht.parity_eq (H.mem_gap 0 (show |θ + n * (2 * π) - (S 0).time| ≤ 3 * ρ by
      linarith [H.sites.pos])) e1).2
    have p0 := H.sites.parity 0
    have p1 := H.sites.parity 1
    simp at p0 p1
    omega

theorem deriv_c' (H : IsChange g a δ d r ρ S t w e K Δ c') (l : ℕ) (θ : ℝ) :
    deriv (c' l) θ = deriv (d.c l) θ + (if (S 0).circle = l then deriv (Δ 0) θ else 0) +
      (if (S 1).circle = l then deriv (Δ 1) θ else 0) := by
  have hd : ∀ s, HasDerivAt (fun x => if (S s).circle = l then Δ s x else 0)
      (if (S s).circle = l then deriv (Δ s) θ else 0) θ := fun s => by
    by_cases h : (S s).circle = l
    · simp only [h, if_true]
      exact ((H.smooth s).differentiable (by simp) θ).hasDerivAt
    · simp only [h, if_false]
      exact hasDerivAt_const θ _
  rw [funext (H.eq l)]
  exact (((H.data.differentiable_c l θ).hasDerivAt.add (hd 0)).add (hd 1)).deriv

theorem contDiff (H : IsChange g a δ d r ρ S t w e K Δ c') (l : ℕ) : ContDiff ℝ ∞ (c' l) := by
  rw [funext (H.eq l)]
  have hs : ∀ s, ContDiff ℝ ∞ fun x => if (S s).circle = l then Δ s x else 0 := fun s => by
    split_ifs
    exacts [H.smooth s, contDiff_const]
  exact ((H.data.data.smooth_c l).add (hs 0)).add (hs 1)

theorem periodic_c (H : IsChange g a δ d r ρ S t w e K Δ c') (l : ℕ) :
    Periodic (c' l) (2 * π) := fun θ => by
  simp only [H.eq, H.data.data.periodic_c l θ, H.periodic 0 θ, H.periodic 1 θ]

/-- **Where the velocities change.** -/
theorem deriv_cases (H : IsChange g a δ d r ρ S t w e K Δ c') (l : ℕ) (θ : ℝ) :
    deriv (c' l) θ = deriv (d.c l) θ ∨
    (∃ (s : Fin 2) (n : ℤ), (S s).circle = l ∧
      θ + n * (2 * π) ∈ Icc (S s).low (S s).high ∧
      deriv (c' l) θ (fixAxis s) = deriv (d.c l) θ (fixAxis s) -
        w s * deriv (ramp (S s).low (S s).high) (θ + n * (2 * π)) ∧
      deriv (c' l) θ (moveAxis s) = deriv (d.c l) θ (moveAxis s) ∧
      deriv (c' l) θ 2 = deriv (d.c l) θ 2) ∨
    ∃ (s : Fin 2) (n : ℤ), (S s).circle = l ∧ |θ + n * (2 * π) - t s| < e ∧
      deriv (c' l) θ (fixAxis s) = deriv (d.c l) θ (fixAxis s) +
        w s * deriv (ramp (t s - e / 2) (t s + e / 2)) (θ + n * (2 * π)) ∧
      deriv (c' l) θ (moveAxis s) = deriv (d.c l) (pause (t s) e (θ + n * (2 * π))) (moveAxis s) *
        deriv (pause (t s) e) (θ + n * (2 * π)) ∧
      deriv (c' l) θ 2 = deriv (d.c l) θ 2 +
        turnSign s * K * deriv (dip (t s) e) (θ + n * (2 * π)) := by
  have e' := H.deriv_c' l θ
  obtain h | ⟨s, hs, he⟩ : deriv (c' l) θ = deriv (d.c l) θ ∨
      ∃ s, (S s).circle = l ∧ deriv (c' l) θ = deriv (d.c l) θ + deriv (Δ s) θ := by
    by_cases h0 : (S 0).circle = l <;> by_cases h1 : (S 1).circle = l <;>
      simp only [h0, h1, if_true, if_false, add_zero] at e'
    · rcases H.not_both (h0.trans h1.symm) θ with h | h <;> rw [h, add_zero] at e'
      exacts [Or.inr ⟨1, h1, e'⟩, Or.inr ⟨0, h0, e'⟩]
    · exact Or.inr ⟨0, h0, e'⟩
    · exact Or.inr ⟨1, h1, e'⟩
    · exact Or.inl e'
  · exact Or.inl h
  rcases H.cases_jog s θ with h | ⟨n, hn, h1, h2, h3⟩ | ⟨n, hn, h1, h2, h3⟩
  · exact Or.inl (by rw [he, h, add_zero])
  · refine Or.inr (Or.inl ⟨s, n, hs, hn, ?_, ?_, ?_⟩) <;> rw [he] <;> simp [h1, h2, h3]
    ring
  · refine Or.inr (Or.inr ⟨s, n, hs, hn, ?_, ?_, ?_⟩) <;> rw [he] <;>
      simp [h1, h2, h3, ← hs]

/-- Off the middles the kinds of the intervals are kept. -/
theorem coord_off (H : IsChange g a δ d r ρ S t w e K Δ c') {l : ℕ} (hl : l < 2 * g) {i : ℤ}
    {s₀ : Fin 2} (hi : i % 2 = ((s₀ : ℕ) : ℤ)) {θ : ℝ}
    (hθ : θ ∈ Ioo ((r l).τ i) ((r l).τ (i + 1)))
    (hoff : ∀ s, (S s).circle = l → ∀ n : ℤ, e / 2 < |θ + n * (2 * π) - t s|) :
    deriv (c' l) θ (fixAxis s₀) = 0 ∧ deriv (c' l) θ (moveAxis s₀) ≠ 0 := by
  have ht := (H.data.rail l hl).turns (H.data.differentiable_c l)
  obtain ⟨hfix, hmove⟩ := ht.coord hi hθ
  rcases H.deriv_cases l θ with h | ⟨s, n, rfl, hn, h1, h2, -⟩ | ⟨s, n, rfl, hn, h1, h2, -⟩
  · rw [h]; exact ⟨hfix, hmove⟩
  · have hp := (ht.parity_eq hθ (H.mem_back s hn)).2
    have hs₀ : s₀ = s.rev := by
      have hb := parity_rev (H.sites.back_parity s)
      exact Fin.ext (by omega)
    rw [hs₀] at hfix hmove ⊢
    rw [← moveAxis_eq, ← fixAxis_eq, h1, h2]
    rw [← moveAxis_eq] at hfix
    rw [← fixAxis_eq] at hmove
    refine ⟨hfix, fun h0 => ?_⟩
    have hg := H.gentle s _ hn
    rw [H.periodic_deriv_c] at hg
    rw [sub_eq_zero] at h0
    rw [h0] at hg
    exact lt_irrefl _ hg
  · have hρ := H.abs_sub_time_lt s hn.le
    have hgap := H.mem_gap s (show |θ + n * (2 * π) - (S s).time| ≤ 3 * ρ by linarith [H.sites.pos])
    have hp := (ht.parity_eq hθ hgap).2
    have hs₀ : s₀ = s := by
      have hb := H.sites.parity s
      exact Fin.ext (by omega)
    rw [hs₀] at hfix hmove ⊢
    have hout : θ + n * (2 * π) ∉ Ioo (t s - e / 2) (t s + e / 2) := fun hm => by
      have hlt : |θ + n * (2 * π) - t s| < e / 2 :=
        abs_lt.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩
      linarith [hoff s rfl n]
    rw [h1, h2, hfix, deriv_ramp_eq_zero (by linarith [H.e_pos]) hout]
    refine ⟨by ring, mul_ne_zero ?_ (deriv_pause_pos H.e_pos (hoff s rfl n)).ne'⟩
    refine (ht.coord (H.sites.parity s) (H.mem_gap s ?_)).2
    have := abs_sub_le (pause (t s) e (θ + n * (2 * π))) (t s) (S s).time
    linarith [abs_pause_sub_le (t s) e (θ + n * (2 * π)), H.near s, H.sites.pos]

/-- Next to the time of a site the other change does not move. -/
theorem deriv_other_eq_zero (H : IsChange g a δ d r ρ S t w e K Δ c') (s : Fin 2) {θ : ℝ} {n : ℤ}
    (hθ : |θ + n * (2 * π) - (S s).time| ≤ 2 * ρ) (hl : (S s.rev).circle = (S s).circle) :
    deriv (Δ s.rev) θ = 0 := by
  have hpos := H.sites.pos
  rcases H.cases_jog s.rev θ with h | ⟨n', hn', -⟩ | ⟨n', hn', -⟩
  · exact h
  · have h4 := H.sites.apart s.rev s hl (n - n') _ hn'
    rw [show θ + n' * (2 * π) + ((n - n' : ℤ) : ℝ) * (2 * π) = θ + n * (2 * π) by
      push_cast; ring] at h4
    linarith
  · have h1 := H.mem_gap s (show |θ + n * (2 * π) - (S s).time| ≤ 3 * ρ by linarith)
    have h2 := H.mem_gap s.rev
      (show |θ + n' * (2 * π) - (S s.rev).time| ≤ 3 * ρ by
        linarith [H.abs_sub_time_lt s.rev hn'.le])
    rw [hl, show θ + n' * (2 * π) = θ + n * (2 * π) + ((n' - n : ℤ) : ℝ) * (2 * π) by
      push_cast; ring] at h2
    have := ((H.turns s).parity_eq h1 h2).2
    have p0 := H.sites.parity s
    have p1 := H.sites.parity s.rev
    fin_cases s <;> simp at p0 p1 this ⊢ <;> omega

theorem window_of_near (H : IsChange g a δ d r ρ S t w e K Δ c') (s : Fin 2) {x : ℝ}
    (hx : |x - (S s).time| ≤ 2 * ρ) : |x - (S s).centre| ≤ π := by
  have := abs_sub_le x (S s).time (S s).centre
  linarith [(H.sites.in_window s).1, H.sites.radius_lt s, H.sites.pos]

theorem not_mem_back_of_near (H : IsChange g a δ d r ρ S t w e K Δ c') (s : Fin 2) {x : ℝ}
    (hx : |x - (S s).time| ≤ 2 * ρ) : x ∉ Icc (S s).low (S s).high := fun hm => by
  have h4 := H.sites.apart s s rfl 0 x hm
  simp only [Int.cast_zero, zero_mul, add_zero] at h4
  linarith [H.sites.pos]

theorem deriv_c'_add (H : IsChange g a δ d r ρ S t w e K Δ c') (s : Fin 2) (θ : ℝ) :
    deriv (c' (S s).circle) θ = deriv (d.c (S s).circle) θ + deriv (Δ s) θ +
      if (S s.rev).circle = (S s).circle then deriv (Δ s.rev) θ else 0 := by
  rw [H.deriv_c']
  fin_cases s
  · simp
  · simp [add_right_comm]

/-- In a middle the interval has the other kind. -/
theorem coord_middle (H : IsChange g a δ d r ρ S t w e K Δ c') (s : Fin 2) {θ : ℝ} {n : ℤ}
    (hθ : θ + n * (2 * π) ∈ Ioo (t s - e / 2) (t s + e / 2)) :
    deriv (c' (S s).circle) θ (moveAxis s) = 0 ∧ deriv (c' (S s).circle) θ (fixAxis s) ≠ 0 := by
  have hxe : |θ + n * (2 * π) - t s| ≤ e / 2 :=
    abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hx := H.abs_sub_time_lt s
    (show |θ + n * (2 * π) - t s| ≤ e by linarith [H.e_pos])
  have hρ := H.sites.pos
  have hx2 : |θ + n * (2 * π) - (S s).time| ≤ 2 * ρ := by linarith
  have hfix : deriv (d.c (S s).circle) θ (fixAxis s) = 0 := by
    rw [← H.periodic_deriv_c _ θ n]
    exact ((H.turns s).coord (H.sites.parity s) (H.mem_gap s (by linarith))).1
  have hout : θ + n * (2 * π) ∉ Ioo (S s).low (S s).high := fun hm =>
    H.not_mem_back_of_near s hx2 (Ioo_subset_Icc_self hm)
  have hd : deriv (Δ s) θ = deriv (jogField (d.c (S s).circle) (fixAxis s) (moveAxis s) (t s) e
      (S s).low (S s).high (w s) (turnSign s * K)) (θ + n * (2 * π)) := by
    rw [← (H.jog s _ (H.window_of_near s hx2)).2]
    exact (by simpa using ((periodic_deriv (H.periodic s)).int_mul n θ).symm)
  have e' : deriv (c' (S s).circle) θ = deriv (d.c (S s).circle) θ + deriv (Δ s) θ := by
    rw [H.deriv_c'_add]
    split_ifs with h
    · rw [H.deriv_other_eq_zero s hx2 h, add_zero]
    · rw [add_zero]
  rw [e', PiLp.add_apply, PiLp.add_apply, hd,
    deriv_jogField_snd (H.data.data.smooth_c _) (moveAxis_ne_fixAxis s),
    deriv_jogField_fst (H.data.data.smooth_c _), deriv_pause_eq_zero H.e_pos hxe,
    deriv_ramp_eq_zero (H.sites.back_mem s).2.1 hout, hfix, H.periodic_deriv_c]
  exact ⟨by ring, by simpa using mul_ne_zero (H.shift_ne s) (deriv_ramp_pos hθ).ne'⟩

/-- At the ends of a middle the curve turns. -/
theorem height_middle (H : IsChange g a δ d r ρ S t w e K Δ c') (s : Fin 2) (n : ℤ) :
    turnSign s * deriv (c' (S s).circle) (t s - e / 2 + n * (2 * π)) 2 < 0 ∧
      0 < turnSign s * deriv (c' (S s).circle) (t s + e / 2 + n * (2 * π)) 2 := by
  have he := H.e_pos
  have hρ := H.sites.pos
  have key : ∀ x, |x - t s| ≤ e → deriv (c' (S s).circle) (x + n * (2 * π)) 2 =
      deriv (d.c (S s).circle) x 2 + turnSign s * K * deriv (dip (t s) e) x := fun x hx => by
    have hx2 : |x + n * (2 * π) + (-n : ℤ) * (2 * π) - (S s).time| ≤ 2 * ρ := by
      rw [Int.cast_neg, neg_mul, add_assoc, add_neg_cancel, add_zero]
      linarith [H.abs_sub_time_lt s hx]
    have hx1 : |x - (S s).time| ≤ 2 * ρ := by linarith [H.abs_sub_time_lt s hx]
    have hd : deriv (Δ s) (x + n * (2 * π)) = deriv (jogField (d.c (S s).circle) (fixAxis s)
        (moveAxis s) (t s) e (S s).low (S s).high (w s) (turnSign s * K)) x := by
      rw [← (H.jog s x (H.window_of_near s hx1)).2]
      exact (by simpa using (periodic_deriv (H.periodic s)).int_mul n x)
    rw [H.deriv_c'_add, H.periodic_deriv_c, hd]
    split_ifs with h
    · rw [H.deriv_other_eq_zero s hx2 h]
      simp [deriv_jogField_height (H.data.data.smooth_c _) (two_ne_fixAxis s) (two_ne_moveAxis s)]
    · simp [deriv_jogField_height (H.data.data.smooth_c _) (two_ne_fixAxis s) (two_ne_moveAxis s)]
  have hsq : turnSign s * turnSign s = 1 := by fin_cases s <;> simp [turnSign]
  have h2 : |turnSign s| = 1 := by fin_cases s <;> simp [turnSign]
  have hb : ∀ x, |turnSign s * deriv (d.c (S s).circle) x 2| <
      K * deriv Real.smoothTransition (3 / 4) := fun x => by
    rw [abs_mul, h2, one_mul]
    exact H.steep s x
  constructor
  · rw [key _ (abs_le.2 ⟨by linarith, by linarith⟩), deriv_dip_left he]
    rw [show turnSign s * (deriv (d.c (S s).circle) (t s - e / 2) 2 +
      turnSign s * K * -deriv Real.smoothTransition (3 / 4)) =
      turnSign s * deriv (d.c (S s).circle) (t s - e / 2) 2 -
        turnSign s * turnSign s * (K * deriv Real.smoothTransition (3 / 4)) by ring, hsq, one_mul]
    linarith [(abs_lt.1 (hb (t s - e / 2))).2]
  · rw [key _ (abs_le.2 ⟨by linarith, by linarith⟩), deriv_dip_right he]
    rw [show turnSign s * (deriv (d.c (S s).circle) (t s + e / 2) 2 +
      turnSign s * K * deriv Real.smoothTransition (3 / 4)) =
      turnSign s * deriv (d.c (S s).circle) (t s + e / 2) 2 +
        turnSign s * turnSign s * (K * deriv Real.smoothTransition (3 / 4)) by ring, hsq, one_mul]
    linarith [(abs_lt.1 (hb (t s + e / 2))).1]

end IsChange

/-- The unit shift of a site, with its jump as wide as the margin allows. -/
def shiftAt (S : Site) (ρ θ : ℝ) : ℝ :=
  ramp (S.time - 2 * ρ) (S.time + 2 * ρ) (θ - 2 * π * round ((θ - S.centre) / (2 * π))) -
    ramp S.low S.high (θ - 2 * π * round ((θ - S.centre) / (2 * π)))

/-- The shift of the other site at the time of a site, if they are on one circle. -/
def crossShift (S : Fin 2 → Site) (ρ : ℝ) (s : Fin 2) : ℝ :=
  if (S s.rev).circle = (S s).circle then shiftAt (S s.rev) ρ (S s).time else 0

namespace IsChange

variable {d : SpineData} {r : ℕ → Rail} {ρ e K : ℝ} {S : Fin 2 → Site} {t w : Fin 2 → ℝ}
  {Δ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)} {c' : ℕ → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- Away from the times and ways back the other site has only its shift. -/
theorem other_at_time (H : IsChange g a δ d r ρ S t w e K Δ c') (s : Fin 2)
    (hl : (S s.rev).circle = (S s).circle) :
    Δ s.rev (S s).time (fixAxis s.rev) = w s.rev * shiftAt (S s.rev) ρ (S s).time ∧
      Δ s.rev (S s).time (moveAxis s.rev) = 0 ∧ Δ s.rev (S s).time 2 = 0 := by
  obtain ⟨y, hy, hwin, n, hn⟩ : ∃ y, y = (S s).time -
      2 * π * round (((S s).time - (S s.rev).centre) / (2 * π)) ∧ |y - (S s.rev).centre| ≤ π ∧
      ∃ n : ℤ, y = (S s).time + n * (2 * π) :=
    ⟨_, rfl, Analysis.abs_sub_two_pi_mul_round_sub_le _ _,
      -round (((S s).time - (S s.rev).centre) / (2 * π)), by push_cast; ring⟩
  have hρ := H.sites.pos
  have hfar : 2 * ρ ≤ |y - (S s.rev).time| := by
    by_contra hlt
    have h2 := H.mem_gap s.rev (show |y - (S s.rev).time| ≤ 3 * ρ by linarith)
    rw [hl, hn] at h2
    have := ((H.turns s).parity_eq (H.mem_gap s (show |(S s).time - (S s).time| ≤ 3 * ρ by
      rw [sub_self, abs_zero]; linarith)) h2).2
    have p0 := H.sites.parity s
    have p1 := H.sites.parity s.rev
    fin_cases s <;> simp at p0 p1 this ⊢ <;> omega
  have hfar' : e ≤ |y - t s.rev| := by
    have := abs_sub_le y (t s.rev) (S s.rev).time
    linarith [H.near s.rev]
  have hramp : ramp (t s.rev - e / 2) (t s.rev + e / 2) y =
      ramp ((S s.rev).time - 2 * ρ) ((S s.rev).time + 2 * ρ) y := by
    have ht := abs_le.1 (show |t s.rev - (S s.rev).time| ≤ ρ - e by linarith [H.near s.rev])
    have he := H.e_pos
    rcases le_abs.1 hfar with h | h
    · rw [ramp_of_ge (by linarith) (by linarith), ramp_of_ge (by linarith) (by linarith)]
    · rw [ramp_of_le (by linarith) (by linarith), ramp_of_le (by linarith) (by linarith)]
  have e0 : Δ s.rev (S s).time = Δ s.rev y := by
    rw [hn]
    exact (by simpa using ((H.periodic s.rev).int_mul n (S s).time).symm)
  rw [e0, (H.jog s.rev y hwin).1, jogField_fst, jogField_snd _ (moveAxis_ne_fixAxis _),
    jogField_height _ (two_ne_fixAxis _) (two_ne_moveAxis _), pause_of_ge H.e_pos hfar',
    dip_eq_zero H.e_pos hfar', hramp, shiftAt, ← hy]
  exact ⟨rfl, sub_self _, mul_zero _⟩

/-- **The curves next to the time of a site.** -/
theorem apply_near (H : IsChange g a δ d r ρ S t w e K Δ c') (s : Fin 2) {θ : ℝ}
    (hθ : |θ - (S s).time| ≤ 2 * ρ) :
    c' (S s).circle θ (fixAxis s) = d.c (S s).circle (S s).time (fixAxis s) +
      w s * (ramp (t s - e / 2) (t s + e / 2) θ - ramp (S s).low (S s).high (S s).time) ∧
    c' (S s).circle θ (moveAxis s) = d.c (S s).circle (pause (t s) e θ) (moveAxis s) +
      w s.rev * crossShift S ρ s ∧
    c' (S s).circle θ 2 = d.c (S s).circle θ 2 + turnSign s * K * dip (t s) e θ := by
  have hρ := H.sites.pos
  have hmem : ∀ x ∈ uIcc θ (S s).time, |x - (S s).time| ≤ 2 * ρ := fun x hx => by
    rw [abs_sub_comm] at hθ ⊢
    exact (abs_sub_right_of_mem_uIcc hx).trans hθ
  have hfix : d.c (S s).circle θ (fixAxis s) = d.c (S s).circle (S s).time (fixAxis s) := by
    have hc := H.data.differentiable_c (S s).circle
    have key : ∀ x ∈ Icc ((S s).time - 2 * ρ) ((S s).time + 2 * ρ),
        d.c (S s).circle x (fixAxis s) = d.c (S s).circle ((S s).time - 2 * ρ) (fixAxis s) :=
      fun x hx => coord_eq_left hc _ (fun y hy => ((H.turns s).coord (H.sites.parity s)
        (H.mem_gap s (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩))).1) hx
    rw [abs_le] at hθ
    rw [key θ ⟨by linarith, by linarith⟩, key (S s).time ⟨by linarith, by linarith⟩]
  have hback : ramp (S s).low (S s).high θ = ramp (S s).low (S s).high (S s).time := by
    have hlu := (H.sites.back_mem s).2.1
    rcases le_total θ (S s).time with h | h
    · rcases lt_or_ge (S s).time (S s).low with h' | h'
      · rw [ramp_of_le hlu (by linarith), ramp_of_le hlu h'.le]
      · have h3 : (S s).high < θ := by
          by_contra hle
          exact H.not_mem_back_of_near s (hmem (max θ (S s).low) (by
            rw [uIcc_of_le h]; exact ⟨le_max_left _ _, max_le h h'⟩))
            ⟨le_max_right _ _, max_le (not_lt.1 hle) hlu.le⟩
        rw [ramp_of_ge hlu h3.le, ramp_of_ge hlu (by linarith)]
    · rcases lt_or_ge (S s).high (S s).time with h' | h'
      · rw [ramp_of_ge hlu (by linarith), ramp_of_ge hlu h'.le]
      · have h3 : θ < (S s).low := by
          by_contra hle
          exact H.not_mem_back_of_near s (hmem (min θ (S s).high) (by
            rw [uIcc_of_ge h]; exact ⟨le_min h h', min_le_left _ _⟩))
            ⟨le_min (not_lt.1 hle) hlu.le, min_le_right _ _⟩
        rw [ramp_of_le hlu h3.le, ramp_of_le hlu (by linarith)]
  obtain ⟨hj, -⟩ := H.jog s θ (H.window_of_near s hθ)
  have e' : c' (S s).circle θ = d.c (S s).circle θ + Δ s θ +
      if (S s.rev).circle = (S s).circle then Δ s.rev θ else 0 := by
    rw [H.eq]
    fin_cases s
    · simp
    · simp [add_right_comm]
  have hconst : (S s.rev).circle = (S s).circle → Δ s.rev θ = Δ s.rev (S s).time := fun hl => by
    rw [abs_le] at hθ
    have hd : ∀ y ∈ Ioo ((S s).time - 2 * ρ) ((S s).time + 2 * ρ), deriv (Δ s.rev) y = 0 :=
      fun y hy => H.deriv_other_eq_zero s (n := 0)
        (by rw [Int.cast_zero, zero_mul, add_zero]; exact abs_le.2 ⟨by linarith [hy.1],
          by linarith [hy.2]⟩) hl
    ext i
    have key : ∀ x ∈ Icc ((S s).time - 2 * ρ) ((S s).time + 2 * ρ),
        Δ s.rev x i = Δ s.rev ((S s).time - 2 * ρ) i := fun x hx =>
      coord_eq_left ((H.smooth _).differentiable (by simp)) i (fun y hy => by rw [hd y hy]; rfl) hx
    rw [key θ ⟨by linarith, by linarith⟩, key (S s).time ⟨by linarith, by linarith⟩]
  rw [e', hj]
  simp only [PiLp.add_apply, jogField_fst, jogField_snd _ (moveAxis_ne_fixAxis _),
    jogField_height _ (two_ne_fixAxis _) (two_ne_moveAxis _), hback, hfix, crossShift]
  by_cases hl : (S s.rev).circle = (S s).circle
  · obtain ⟨o1, o2, o3⟩ := H.other_at_time s hl
    rw [← moveAxis_eq] at o1
    rw [← fixAxis_eq] at o2
    simp only [hl, if_true, hconst hl, o1, o2, o3]
    exact ⟨by ring, by ring, by ring⟩
  · simp only [hl, if_false, PiLp.zero_apply]
    exact ⟨by ring, by ring, by ring⟩

/-- Next to the common points the curves are unchanged. -/
theorem eq_near_mark (H : IsChange g a δ d r ρ S t w e K Δ c') {l : ℕ} {θ x : ℝ} (n : ℤ)
    (hmark : (l + 1 < 2 * g ∧ x = π + n * (2 * π)) ∨ (0 < l ∧ x = n * (2 * π)))
    (hθ : |θ - x| ≤ ρ) : c' l θ = d.c l θ ∧ deriv (c' l) θ = deriv (d.c l) θ := by
  have hz : ∀ s, (S s).circle = l → Δ s θ = 0 ∧ deriv (Δ s) θ = 0 := fun s hs => by
    obtain ⟨k, hk⟩ := exists_translate θ (S s).centre
    have hfar : (S s).radius < |θ + k * (2 * π) - (S s).centre| := by
      have h1 : (S s).radius + ρ < |x + k * (2 * π) - (S s).centre| := by
        rcases hmark with ⟨hl, rfl⟩ | ⟨hl, rfl⟩
        · have := (H.sites.mark_far s (n + k)).1 (hs ▸ hl)
          rwa [Int.cast_add, add_mul, ← add_assoc] at this
        · have := (H.sites.mark_far s (n + k)).2 (hs ▸ hl)
          rwa [Int.cast_add, add_mul] at this
      have h2 := abs_sub_le (x + k * (2 * π)) (θ + k * (2 * π)) (S s).centre
      rw [show x + k * (2 * π) - (θ + k * (2 * π)) = -(θ - x) by ring, abs_neg] at h2
      linarith
    obtain ⟨hw1, hw2, hw3⟩ := H.sites.in_window s
    have ht : |t s - (S s).centre| + e ≤ (S s).radius := by
      have := abs_sub_le (t s) (S s).time (S s).centre
      linarith [H.near s, H.sites.pos]
    have hρ := H.sites.pos
    have e1 : Δ s θ = Δ s (θ + k * (2 * π)) := (by
      simpa using ((H.periodic s).int_mul k θ).symm)
    have e2 : deriv (Δ s) θ = deriv (Δ s) (θ + k * (2 * π)) := (by
      simpa using ((periodic_deriv (H.periodic s)).int_mul k θ).symm)
    rw [e1, e2, (H.jog s _ hk).1, (H.jog s _ hk).2]
    refine ⟨jogField_eq_zero H.e_pos (H.sites.back_mem s).2.1 ht (by linarith) (by linarith)
      hfar.le _ _ _ _, deriv_jogField_eq_zero (H.data.data.smooth_c _) (moveAxis_ne_fixAxis s)
        (two_ne_fixAxis s) (two_ne_moveAxis s) H.e_pos (H.sites.back_mem s).2.1 ?_ ?_ _ _⟩
    · have := abs_sub_le (θ + k * (2 * π)) (t s) (S s).centre
      linarith
    · intro hm
      have hm1 := abs_le.1 (show |(S s).low - (S s).centre| ≤ (S s).radius by linarith)
      have hm2 := abs_le.1 (show |(S s).high - (S s).centre| ≤ (S s).radius by linarith)
      exact not_le.2 hfar (abs_le.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩)
  rw [H.eq, H.deriv_c']
  constructor <;> by_cases h0 : (S 0).circle = l <;> by_cases h1 : (S 1).circle = l <;>
    simp [h0, h1, hz]

/-- **The turning times of the changed curves.** -/
theorem exists_turns (H : IsChange g a δ d r ρ S t w e K Δ c') {l : ℕ} (hl : l < 2 * g) :
    ∃ (m : ℕ) (τ : ℤ → ℝ), Turns m τ (c' l) ∧
      (∀ j, (∃ i, j % 2 = i % 2 ∧ τ j = (r l).τ i) ∨ ∃ (s : Fin 2) (n : ℤ), (S s).circle = l ∧
        (j % 2 ≠ ((s : ℕ) : ℤ) ∧ τ j = t s - e / 2 + n * (2 * π) ∨
          j % 2 = ((s : ℕ) : ℤ) ∧ τ j = t s + e / 2 + n * (2 * π))) ∧
      (∀ j, ∀ θ ∈ Ioo (τ j) (τ (j + 1)),
        (∃ i, j % 2 = i % 2 ∧ θ ∈ Ioo ((r l).τ i) ((r l).τ (i + 1)) ∧
          ∀ s, (S s).circle = l → ∀ n : ℤ, e / 2 < |θ + n * (2 * π) - t s|) ∨
        ∃ (s : Fin 2) (n : ℤ), (S s).circle = l ∧ j % 2 ≠ ((s : ℕ) : ℤ) ∧
          θ + n * (2 * π) ∈ Ioo (t s - e / 2) (t s + e / 2)) ∧
      ∀ j, ρ ≤ τ (j + 2) - τ j := by
  classical
  have he := H.e_pos
  have hρ := H.sites.pos
  have hr := H.data.rail l hl
  -- two more times for one site
  have grow : ∀ (s : Fin 2) (m : ℕ) (τ : ℤ → ℝ), 0 < m → StrictMono τ →
      (∀ i, τ (i + 2 * m) = τ i + 2 * π) → (∀ i, ρ ≤ τ (i + 2) - τ i) →
      ((S s).circle = l → ∃ i, i % 2 = ((s : ℕ) : ℤ) ∧
        τ i < (S s).time - 2 * ρ ∧ (S s).time + 2 * ρ < τ (i + 1)) →
      ∃ (m' : ℕ) (τ' : ℤ → ℝ), 0 < m' ∧ StrictMono τ' ∧
        (∀ i, τ' (i + 2 * m') = τ' i + 2 * π) ∧ (∀ i, ρ ≤ τ' (i + 2) - τ' i) ∧
        (∀ j, (∃ i, j % 2 = i % 2 ∧ τ' j = τ i) ∨ ∃ n : ℤ, (S s).circle = l ∧
          (j % 2 ≠ ((s : ℕ) : ℤ) ∧ τ' j = t s - e / 2 + n * (2 * π) ∨
            j % 2 = ((s : ℕ) : ℤ) ∧ τ' j = t s + e / 2 + n * (2 * π))) ∧
        ∀ j, ∀ θ ∈ Ioo (τ' j) (τ' (j + 1)),
          (∃ i, j % 2 = i % 2 ∧ θ ∈ Ioo (τ i) (τ (i + 1)) ∧
            ((S s).circle = l → ∀ n : ℤ, e / 2 < |θ + n * (2 * π) - t s|)) ∨
          ∃ n : ℤ, (S s).circle = l ∧ j % 2 ≠ ((s : ℕ) : ℤ) ∧
            θ + n * (2 * π) ∈ Ioo (t s - e / 2) (t s + e / 2) := by
    intro s m τ hm hτ hper hgap hin
    by_cases hs : (S s).circle = l
    swap
    · exact ⟨m, τ, hm, hτ, hper, hgap, fun j => Or.inl ⟨j, rfl, rfl⟩,
        fun j θ hθ => Or.inl ⟨j, rfl, hθ, fun h => absurd h hs⟩⟩
    obtain ⟨i, hi, hi1, hi2⟩ := hin hs
    have ht := abs_le.1 (show |t s - (S s).time| ≤ ρ - e by linarith [H.near s])
    obtain ⟨τ', hτ', hper', hJ, hI, hG⟩ := exists_insert hm hτ hper (i := i)
      (u := t s - e / 2) (v := t s + e / 2) (by linarith) (by linarith) (by linarith)
    refine ⟨m + 1, τ', by omega, hτ', hper', hG ρ (by linarith) (by linarith) hgap,
      fun j => ?_, fun j θ hθ => ?_⟩
    · rcases hJ j with h | ⟨n, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      exacts [Or.inl h, Or.inr ⟨n, hs, Or.inl ⟨hi ▸ h1, h2⟩⟩, Or.inr ⟨n, hs, Or.inr ⟨hi ▸ h1, h2⟩⟩]
    · rcases hI j θ hθ with ⟨i', h1, h2, h3⟩ | ⟨n, h1, h2⟩
      · refine Or.inl ⟨i', h1, h2, fun _ n => ?_⟩
        by_contra hle
        obtain ⟨a1, a2⟩ := abs_le.1 (not_lt.1 hle)
        exact h3 n ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨n, hs, hi ▸ h1, h2⟩
  have hin0 : (S 0).circle = l → ∃ i, i % 2 = (((0 : Fin 2) : ℕ) : ℤ) ∧
      (r l).τ i < (S 0).time - 2 * ρ ∧ (S 0).time + 2 * ρ < (r l).τ (i + 1) := fun h => by
    subst h
    exact ⟨_, H.sites.parity 0, by linarith [(H.sites.time_mem 0).1],
      by linarith [(H.sites.time_mem 0).2]⟩
  obtain ⟨m₁, τ₁, hm₁, hτ₁, hper₁, hgap₁, hJ₁, hI₁⟩ := grow 0 (r l).m (r l).τ hr.pos
    hr.strictMono hr.period (fun i => by linarith [H.sites.gap l hl i]) hin0
  have hin1 : (S 1).circle = l → ∃ i, i % 2 = (((1 : Fin 2) : ℕ) : ℤ) ∧
      τ₁ i < (S 1).time - 2 * ρ ∧ (S 1).time + 2 * ρ < τ₁ (i + 1) := fun h => by
    subst h
    have hfree : ∀ j, ¬|τ₁ j - (S 1).time| ≤ 2 * ρ := fun j hj => by
      have hg := H.mem_gap 1 (show |τ₁ j - (S 1).time| ≤ 3 * ρ by linarith)
      rcases hJ₁ j with ⟨i, -, e1⟩ | ⟨n, h0, hc⟩
      · rw [e1] at hg
        have := hr.strictMono.lt_iff_lt.1 hg.1
        have := hr.strictMono.lt_iff_lt.1 hg.2
        omega
      · obtain ⟨x, hx, e1⟩ : ∃ x, |x - t 0| ≤ e ∧ τ₁ j = x + n * (2 * π) := by
          rcases hc with ⟨-, e1⟩ | ⟨-, e1⟩
          exacts [⟨_, abs_le.2 ⟨by linarith, by linarith⟩, e1⟩,
            ⟨_, abs_le.2 ⟨by linarith, by linarith⟩, e1⟩]
        rw [e1, ← h0] at hg
        have := ((H.turns 0).parity_eq (H.mem_gap 0 (show |x - (S 0).time| ≤ 3 * ρ by
          linarith [H.abs_sub_time_lt 0 hx])) hg).2
        have p0 := H.sites.parity 0
        have p1 := H.sites.parity 1
        simp at p0 p1
        omega
    obtain ⟨i, hi1, hi2⟩ := turnTimes_exists_gap hτ₁ hper₁ (S 1).time
    refine ⟨i, ?_, ?_, ?_⟩
    · have hlt : τ₁ i < (S 1).time := hi1.lt_of_ne fun e1 => hfree i (by
        rw [e1, sub_self, abs_zero]; linarith)
      rcases hI₁ i _ ⟨hlt, hi2⟩ with ⟨i', h1, h2, -⟩ | ⟨n, h0, -, h2⟩
      · rw [h1, ((H.turns 1).parity_eq (n := 0) h2 (by
          rw [Int.cast_zero, zero_mul, add_zero]
          exact H.mem_gap 1 (by rw [sub_self, abs_zero]; linarith))).2.symm]
        exact H.sites.parity 1
      · exfalso
        have hx : |(S 1).time + n * (2 * π) - t 0| ≤ e :=
          abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩
        have hg := H.mem_gap 0 (show |(S 1).time + n * (2 * π) - (S 0).time| ≤ 3 * ρ by
          linarith [H.abs_sub_time_lt 0 hx])
        rw [h0] at hg
        have := ((H.turns 1).parity_eq (H.mem_gap 1 (show |(S 1).time - (S 1).time| ≤ 3 * ρ by
          rw [sub_self, abs_zero]; linarith)) hg).2
        have p0 := H.sites.parity 0
        have p1 := H.sites.parity 1
        simp at p0 p1
        omega
    · by_contra hle
      exact hfree i (abs_le.2 ⟨by linarith [not_lt.1 hle], by linarith⟩)
    · by_contra hle
      exact hfree (i + 1) (abs_le.2 ⟨by linarith, by linarith [not_lt.1 hle]⟩)
  obtain ⟨m₂, τ₂, hm₂, hτ₂, hper₂, hgap₂, hJ₂, hI₂⟩ := grow 1 m₁ τ₁ hm₁ hτ₁ hper₁ hgap₁ hin1
  have hJ : ∀ j, (∃ i, j % 2 = i % 2 ∧ τ₂ j = (r l).τ i) ∨ ∃ (s : Fin 2) (n : ℤ),
      (S s).circle = l ∧ (j % 2 ≠ ((s : ℕ) : ℤ) ∧ τ₂ j = t s - e / 2 + n * (2 * π) ∨
        j % 2 = ((s : ℕ) : ℤ) ∧ τ₂ j = t s + e / 2 + n * (2 * π)) := fun j => by
    rcases hJ₂ j with ⟨i, h1, h2⟩ | h
    · rcases hJ₁ i with ⟨i', h1', h2'⟩ | ⟨n, h0, h⟩
      · exact Or.inl ⟨i', h1.trans h1', h2.trans h2'⟩
      · refine Or.inr ⟨0, n, h0, ?_⟩
        rw [h1, h2]
        exact h
    · obtain ⟨n, h0, h⟩ := h
      exact Or.inr ⟨1, n, h0, h⟩
  have hI : ∀ j, ∀ θ ∈ Ioo (τ₂ j) (τ₂ (j + 1)),
      (∃ i, j % 2 = i % 2 ∧ θ ∈ Ioo ((r l).τ i) ((r l).τ (i + 1)) ∧
        ∀ s, (S s).circle = l → ∀ n : ℤ, e / 2 < |θ + n * (2 * π) - t s|) ∨
      ∃ (s : Fin 2) (n : ℤ), (S s).circle = l ∧ j % 2 ≠ ((s : ℕ) : ℤ) ∧
        θ + n * (2 * π) ∈ Ioo (t s - e / 2) (t s + e / 2) := fun j θ hθ => by
    rcases hI₂ j θ hθ with ⟨i, h1, h2, h3⟩ | ⟨n, h0, h1, h2⟩
    · rcases hI₁ i θ h2 with ⟨i', h1', h2', h3'⟩ | ⟨n, h0, h1', h2'⟩
      · refine Or.inl ⟨i', h1.trans h1', h2', fun s hs => ?_⟩
        fin_cases s
        exacts [h3' hs, h3 hs]
      · exact Or.inr ⟨0, n, h0, h1 ▸ h1', h2'⟩
    · exact Or.inr ⟨1, n, h0, h1, h2⟩
  -- the signs of the velocity
  have hopen : ∀ (j : ℤ) (s₀ : Fin 2), j % 2 = ((s₀ : ℕ) : ℤ) → ∀ θ ∈ Ioo (τ₂ j) (τ₂ (j + 1)),
      deriv (c' l) θ (fixAxis s₀) = 0 ∧ deriv (c' l) θ (moveAxis s₀) ≠ 0 := fun j s₀ hj θ hθ => by
    rcases hI j θ hθ with ⟨i, h1, h2, h3⟩ | ⟨s, n, h0, h1, h2⟩
    · exact H.coord_off hl (h1 ▸ hj) h2 h3
    · obtain rfl : s₀ = s.rev := by
        have := parity_rev h1
        exact Fin.ext (by omega)
      subst h0
      rw [← moveAxis_eq, ← fixAxis_eq]
      exact H.coord_middle s h2
  have hjoint : ∀ (j : ℤ) (s₀ : Fin 2), j % 2 = ((s₀ : ℕ) : ℤ) →
      0 < turnSign s₀ * deriv (c' l) (τ₂ j) 2 := fun j s₀ hj => by
    rcases hJ j with ⟨i, h1, h2⟩ | ⟨s, n, h0, h⟩
    · rw [h2]
      have hz : deriv (c' l) ((r l).τ i) 2 = deriv (d.c l) ((r l).τ i) 2 := by
        rcases H.deriv_cases l ((r l).τ i) with h | ⟨s, n, -, -, -, -, h⟩ | ⟨s, n, rfl, hn, -⟩
        · rw [h]
        · exact h
        · exfalso
          have hg := H.mem_gap s (show |(r (S s).circle).τ i + n * (2 * π) - (S s).time| ≤ 3 * ρ by
            linarith [H.abs_sub_time_lt s hn.le])
          rw [← turnTimes_add_int (H.turns s).period] at hg
          have := (H.turns s).strictMono.lt_iff_lt.1 hg.1
          have := (H.turns s).strictMono.lt_iff_lt.1 hg.2
          omega
      rw [hz]
      exact (hr.turns (H.data.differentiable_c l)).height (h1 ▸ hj)
    · subst h0
      obtain ⟨hu, hv⟩ := H.height_middle s n
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain rfl : s₀ = s.rev := by
          have := parity_rev h1
          exact Fin.ext (by omega)
        rw [h2]
        fin_cases s <;> simp [turnSign] at hu ⊢ <;> linarith
      · obtain rfl : s₀ = s := Fin.ext (by omega)
        rw [h2]
        exact hv
  exact ⟨m₂, τ₂,
    { pos := hm₂
      strictMono := hτ₂
      period := hper₂
      vertical := fun i hi θ hθ => hopen i 0 (by simpa using hi) θ hθ
      horizontal := fun i hi θ hθ => hopen i 1 (by simpa using hi) θ hθ
      up := fun i hi => by simpa [turnSign] using hjoint i 0 (by simpa using hi)
      down := fun i hi => by simpa [turnSign] using hjoint i 1 (by simpa using hi) },
    hJ, hI, hgap₂⟩

end IsChange

end Knot.SpineModel

end
