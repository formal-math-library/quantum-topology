/-
Jogged data give an isotopic knot with fewer wrong crossings.
-/
import Canon.Lemmas.Knot.RectSurface.Ordered.JogLines

/-!
# The isotopy of a jog

Along the segment from rectilinear curves to jogged ones the velocities keep a direction next to
every time (`Knot.SpineModel.IsJogged.exists_direction`) and the points of the spine stay apart, so
the jogged curves carry an isotopic knot.  Its crossings in the wrong order are next to different
old ones, and the jogged one is not among these (`Knot.SpineModel.IsJogged.exists_fewer`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Complex
open scoped ContDiff Real Topology RealInnerProductSpace

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ}

/-- The horizontal times, one for each period, of the crossings with the horizontal curve above. -/
def wrongCrossings (g : ℕ) (a : ℕ → ℝ) (d : SpineData) (r : ℕ → Rail) : Set (ℕ × ℝ) :=
  {z | z.2 ∈ Ico 0 (2 * π) ∧
    ∃ j φ, IsCrossing g a d r z.1 z.2 j φ ∧ d.c j φ 2 < d.c z.1 z.2 2}

theorem IsRectilinear.finite_wrongCrossings {d : SpineData} {r : ℕ → Rail}
    (h : IsRectilinear g a δ d r) : (wrongCrossings g a d r).Finite :=
  h.finite_crossings.subset fun _ hz => ⟨hz.1, hz.2.imp fun _ => Exists.imp fun _ => And.left⟩

theorem inner_single_one (i : Fin 3) (v : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪EuclideanSpace.single i v, x⟫ = v * x i := by
  simp [EuclideanSpace.inner_single_left]

namespace IsJogged

variable {d : SpineData} {r : ℕ → Rail} {ρ ε G e K : ℝ} {S : Fin 2 → Site} {t w : Fin 2 → ℝ}
  {Δ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)} {c' : ℕ → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- **The velocities keep a direction.** -/
theorem exists_direction (H : IsJogged g a δ d r ρ ε G S t w e K Δ c') {l : ℕ} (hl : l < 2 * g)
    (θ : ℝ) : ∃ L, ∀ x, |x - θ| ≤ ρ → 0 < ⟪L, deriv (d.c l) x⟫ ∧ 0 ≤ ⟪L, deriv (c' l) x⟫ := by
  have hρ := H.sites.pos
  by_cases hA : ∃ (s : Fin 2) (n : ℤ), (S s).circle = l ∧ |θ + n * (2 * π) - (S s).time| ≤ 2 * ρ
  · obtain ⟨s, n, rfl, hθ⟩ := hA
    set v := deriv (d.c (S s).circle) (S s).time (moveAxis s) with hv
    refine ⟨EuclideanSpace.single (moveAxis s) v, fun x hx => ?_⟩
    rw [inner_single_one, inner_single_one]
    have hx3 : |x + n * (2 * π) - (S s).time| ≤ 3 * ρ := by
      have := abs_sub_le (x + n * (2 * π)) (θ + n * (2 * π)) (S s).time
      rw [add_sub_add_right_eq_sub] at this
      linarith
    have hpos := H.move_sign s hx3
    rw [H.periodic_deriv_c] at hpos
    refine ⟨hpos, ?_⟩
    rcases H.deriv_cases (S s).circle x with h | ⟨s', n', hs', hn', -⟩ |
      ⟨s', n', hs', hn', -, h2, -⟩
    · rw [h]
      exact hpos.le
    · exfalso
      have h4 := H.sites.apart s' s hs' (n - n') _ hn'
      rw [show x + n' * (2 * π) + ((n - n' : ℤ) : ℝ) * (2 * π) = x + n * (2 * π) by
        push_cast; ring] at h4
      linarith
    · have hx1 := H.abs_sub_time_lt s' hn'.le
      have hg := H.mem_gap s' (show |x + n' * (2 * π) - (S s').time| ≤ 3 * ρ by linarith)
      rw [hs', show x + n' * (2 * π) = x + n * (2 * π) + ((n' - n : ℤ) : ℝ) * (2 * π) by
        push_cast; ring] at hg
      have hp := ((H.turns s).parity_eq (H.mem_gap s hx3) hg).2
      have p0 := H.sites.parity s
      have p1 := H.sites.parity s'
      obtain rfl : s' = s := Fin.ext (by omega)
      rw [h2, ← mul_assoc]
      refine mul_nonneg (H.move_sign s' ?_).le (deriv_pause_nonneg _ _ _)
      have := abs_sub_le (pause (t s') e (x + n' * (2 * π))) (t s') (S s').time
      linarith [abs_pause_sub_le (t s') e (x + n' * (2 * π)), H.near s']
  · refine ⟨deriv (d.c l) θ, fun x hx => ?_⟩
    set L := deriv (d.c l) θ
    have hL : 0 < ‖L‖ := norm_pos_iff.2 ((H.data.rail l hl).deriv_ne_zero θ)
    have hd := H.margin.velocity l hl x θ (by linarith)
    have hip : ‖L‖ ^ 2 * (3 / 4) ≤ ⟪L, deriv (d.c l) x⟫ := by
      have h1 := (abs_le.1 (abs_real_inner_le_norm L (deriv (d.c l) x - L))).1
      rw [inner_sub_right, real_inner_self_eq_norm_sq] at h1
      nlinarith
    have hLsq : 0 < ‖L‖ ^ 2 := by positivity
    refine ⟨lt_of_lt_of_le (by linarith) hip, ?_⟩
    rcases H.deriv_cases l x with h | ⟨s, n, hs, hn, h1, h2, h3⟩ | ⟨s, n, hs, hn, -⟩
    · rw [h]
      linarith
    · have hb := H.slow s _ hn l hl θ
      set b := w s * deriv (ramp (S s).low (S s).high) (x + n * (2 * π))
      have heq : deriv (c' l) x = deriv (d.c l) x + EuclideanSpace.single (fixAxis s) (-b) := by
        ext i
        have hi : i = fixAxis s ∨ i = moveAxis s ∨ i = 2 := by
          fin_cases s <;> fin_cases i <;> simp [fixAxis, moveAxis]
        rcases hi with rfl | rfl | rfl
        · rw [h1]
          simp [sub_eq_add_neg]
        · rw [h2]
          simp [moveAxis_ne_fixAxis]
        · rw [h3]
          simp [two_ne_fixAxis]
      have h4 : |⟪L, EuclideanSpace.single (fixAxis s) (-b)⟫| ≤ ‖L‖ * (‖L‖ / 4) := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        simp only [PiLp.norm_single, Real.norm_eq_abs, abs_neg]
        exact mul_le_mul_of_nonneg_left hb hL.le
      rw [heq, inner_add_right]
      nlinarith [abs_le.1 h4]
    · exfalso
      refine hA ⟨s, n, hs, ?_⟩
      have h1 := H.abs_sub_time_lt s hn.le
      have h2 := abs_sub_le (θ + n * (2 * π)) (x + n * (2 * π)) (S s).time
      rw [add_sub_add_right_eq_sub, abs_sub_comm θ x] at h2
      linarith

/-- Next to each other along a circle, points stay apart on the segment of curves. -/
theorem segment_ne (H : IsJogged g a δ d r ρ ε G S t w e K Δ c') {l : ℕ} (hl : l < 2 * g) {x y : ℝ}
    (hxy : x < y) (hy : y ≤ x + ρ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (1 - u) • (d.c l x - d.c l y) + u • (c' l x - c' l y) ≠ 0 := by
  obtain ⟨L, hL⟩ := H.exists_direction hl x
  have hd := H.data.differentiable_c l
  have hd' : Differentiable ℝ (c' l) := (H.contDiff l).differentiable (by simp)
  have hder : ∀ z, HasDerivAt (fun z => ⟪L, (1 - u) • d.c l z + u • c' l z⟫)
      ((1 - u) * ⟪L, deriv (d.c l) z⟫ + u * ⟪L, deriv (c' l) z⟫) z := fun z => by
    have h := (hasDerivAt_const z L).inner ℝ
      (((hd z).hasDerivAt.const_smul (1 - u)).add ((hd' z).hasDerivAt.const_smul u))
    simp only [Pi.add_apply, Pi.smul_apply, inner_zero_left, add_zero, inner_add_right,
      real_inner_smul_right] at h ⊢
    exact h
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope _ _ hxy
    (fun z _ => (hder z).continuousAt.continuousWithinAt) fun z _ => hder z
  intro h0
  have h1 : (1 - u) • d.c l y + u • c' l y = (1 - u) • d.c l x + u • c' l x := by
    rw [← sub_eq_zero, ← neg_eq_zero, ← h0]
    simp only [smul_sub]
    abel
  rw [h1, sub_self, zero_div] at he
  obtain ⟨p1, p2⟩ := hL z (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  nlinarith [mul_pos (sub_pos.2 hu.2) p1, mul_nonneg hu.1.le p2]

/-- **The points of the spine stay apart on the segment of curves.** -/
theorem separated_segment (H : IsJogged g a δ d r ρ ε G S t w e K Δ c') (he : IsEmbedded g a d)
    {k j : ℕ} (hk : k < 2 * g) (hj : j < 2 * g) {θ φ : ℝ}
    (hne : loop g a k θ ≠ loop g a j φ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (1 - u) • (d.c k θ - d.c j φ) + u • (c' k θ - c' j φ) ≠ 0 := by
  intro h0
  have hρ := H.sites.pos
  have hlt : ∀ i, |d.c k θ i - d.c j φ i| < 4 * ε := fun i => by
    have hi : (1 - u) * (d.c k θ i - d.c j φ i) + u * (c' k θ i - c' j φ i) = 0 := by
      simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z i) h0
    have a1 := abs_lt.1 (H.abs_sub_lt k θ i)
    have a2 := abs_lt.1 (H.abs_sub_lt j φ i)
    have hε := H.eps_pos
    exact abs_lt.2 ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
  obtain ⟨θ', φ', hnθ, hnφ, e0, e1⟩ := H.meet k hk j hj θ φ
    (by linarith [hlt 0, H.eps_pos]) (by linarith [hlt 1, H.eps_pos])
  have hheight : ∀ {k j : ℕ} {θ φ θ' φ' : ℝ}, IsCrossing g a d r k θ' j φ' →
      |θ - θ'| < ρ / 4 → |φ - φ'| < ρ / 4 → ¬|d.c k θ 2 - d.c j φ 2| < 4 * ε := by
    intro k j θ φ θ' φ' hc h1 h2 h3
    obtain ⟨hlo, hhi⟩ := H.margin.height hc θ φ (by linarith) (by linarith)
    rw [abs_lt] at h3
    rcases lt_or_gt_of_ne (H.data.height_ne hc) with h | h
    · linarith [hlo h, H.eps_le, H.eps_pos]
    · linarith [hhi h, H.eps_le, H.eps_pos]
  rcases H.data.planar_cases hk hj e0 e1 with hloop | hc | hc
  · by_cases hkj : k = j
    · subst hkj
      obtain ⟨n, rfl⟩ := loop_eq_loop_self H.roots hk hloop
      have hne' : θ ≠ φ + n * (2 * π) := fun h => hne (by rw [h, loop_add_int])
      rw [← H.data.data.c_add_int k φ n, ← H.c'_add_int k φ n] at h0
      have hclose : |θ - (φ + n * (2 * π))| < ρ := by
        have := abs_sub_le θ (φ' + n * (2 * π)) (φ + n * (2 * π))
        rw [add_sub_add_right_eq_sub, abs_sub_comm φ' φ] at this
        linarith
      rw [abs_lt] at hclose
      rcases lt_or_gt_of_ne hne' with h | h
      · exact H.segment_ne hk h (by linarith) hu h0
      · refine H.segment_ne hk h (by linarith) hu ?_
        rw [← neg_eq_zero, ← h0]
        simp only [smul_sub]
        abel
    · -- next to a common point nothing moves
      have hfix : c' k θ = d.c k θ ∧ c' j φ = d.c j φ := by
        rcases lt_or_gt_of_ne hkj with hlt' | hlt'
        · obtain ⟨rfl, -, ⟨m, rfl⟩, m', rfl⟩ := loop_eq_loop_of_lt H.roots hlt' hj hloop
          exact ⟨(H.eq_near_mark m (Or.inl ⟨hj, rfl⟩) (by linarith)).1,
            (H.eq_near_mark m' (Or.inr ⟨Nat.succ_pos k, rfl⟩) (by linarith)).1⟩
        · obtain ⟨rfl, -, ⟨m, rfl⟩, m', rfl⟩ :=
            loop_eq_loop_of_lt H.roots hlt' hk hloop.symm
          exact ⟨(H.eq_near_mark m' (Or.inr ⟨Nat.succ_pos j, rfl⟩) (by linarith)).1,
            (H.eq_near_mark m (Or.inl ⟨hk, rfl⟩) (by linarith)).1⟩
      rw [hfix.1, hfix.2, ← add_smul, sub_add_cancel, one_smul, sub_eq_zero] at h0
      exact hne (he.inj k hk j hj θ φ h0)
  · exact hheight hc hnθ hnφ (hlt 2)
  · exact hheight hc hnφ hnθ (by rw [abs_sub_comm]; exact hlt 2)

/-- **The jog removes one crossing in the wrong order.** -/
theorem ncard_lt (H : IsJogged g a δ d r ρ ε G S t w e K Δ c') {r' : ℕ → Rail}
    (hr' : ∀ l < 2 * g, HasJogTimes r S t e ρ c' l (r' l)) {ν : ℕ → ℝ → EuclideanSpace ℝ (Fin 3)} :
    (wrongCrossings g a { d with c := c', ν := ν } r').ncard < (wrongCrossings g a d r).ncard := by
  classical
  obtain ⟨n₀, hn₀⟩ : ∃ n : ℤ, (S 1).time + n * (2 * π) ∈ Ico 0 (2 * π) :=
    ⟨-toIcoDiv Real.two_pi_pos 0 (S 1).time, by
      have := sub_toIcoDiv_zsmul_mem_Ico Real.two_pi_pos 0 (S 1).time
      simpa [zsmul_eq_mul, sub_eq_add_neg] using this⟩
  have hρ := H.sites.pos
  -- each crossing in the wrong order is next to one that is not the jogged one
  have key : ∀ z ∈ wrongCrossings g a { d with c := c', ν := ν } r',
      ∃ (θ' : ℝ) (n : ℤ) (j : ℕ) (φ φ' : ℝ), IsCrossing g a d r z.1 θ' j φ' ∧
        |z.2 - θ'| ≤ ρ ∧ |φ - φ'| ≤ ρ ∧ c' z.1 z.2 0 = c' j φ 0 ∧
        d.c j φ' 2 < d.c z.1 θ' 2 ∧ θ' + n * (2 * π) ∈ Ico 0 (2 * π) ∧
        ¬(z.1 = (S 1).circle ∧ ∃ n : ℤ, θ' + n * (2 * π) = (S 1).time) := by
    rintro ⟨k, θ⟩ ⟨-, j, φ, hc, hwrong⟩
    rcases H.coincidence hr' hc.lt_fst hc.lt_snd hc.hor hc.vert hc.eq_fst hc.eq_snd with
      h | h | ⟨θ', φ', hc', a1, a2, hne⟩
    · exact absurd h hc.ne
    · exact absurd hwrong h.not_gt
    · refine ⟨θ', -toIcoDiv Real.two_pi_pos 0 θ', j, φ, φ', hc', by linarith, by linarith,
        hc.eq_fst, (H.height_near hc' a1 a2).2 hwrong, ?_, hne⟩
      have := sub_toIcoDiv_zsmul_mem_Ico Real.two_pi_pos 0 θ'
      simpa [zsmul_eq_mul, sub_eq_add_neg] using this
  choose! θ' n j φ φ' hc ha ha' he hw hmem hne using key
  refine lt_of_le_of_lt (Set.ncard_le_ncard_of_injOn
      (fun z => (z.1, θ' z + n z * (2 * π))) ?_ ?_
      (H.data.finite_wrongCrossings.subset sdiff_subset))
    (Set.ncard_sdiff_singleton_lt_of_mem
      (show ((S 1).circle, (S 1).time + n₀ * (2 * π)) ∈ wrongCrossings g a d r from ?_)
      H.data.finite_wrongCrossings)
  · intro z hz
    refine ⟨⟨hmem z hz, j z, φ' z + (0 : ℤ) * (2 * π), H.data.shift (hc z hz) _ _, ?_⟩, ?_⟩
    · rw [H.data.data.c_add_int, H.data.data.c_add_int]
      exact hw z hz
    · simp only [mem_singleton_iff, Prod.mk.injEq, not_and]
      exact fun hk heq => hne z hz ⟨hk, n z - n₀, by push_cast; linarith⟩
  · rintro ⟨ka, θa⟩ hza ⟨kb, θb⟩ hzb heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, heq⟩ := heq
    set m : ℤ := n (ka, θa) - n (ka, θb) with hm
    have hsh := H.data.shift (hc _ hza) m 0
    simp only at hsh
    have hθeq : θ' (ka, θa) + m * (2 * π) = θ' (ka, θb) := by
      rw [hm]; push_cast; linarith
    rw [hθeq] at hsh
    obtain ⟨hj, m', hm'⟩ := H.data.crossing_unique_snd hsh (hc _ hzb)
    rw [Int.cast_zero, zero_mul, add_zero] at hm'
    have hu := H.unique_near (hc _ hzb) (hne _ hzb) (θa := θa + m * (2 * π))
      (φa := φ (ka, θa) + (-m' : ℤ) * (2 * π)) (θb := θb) (φb := φ (ka, θb)) ?_ ?_
      (ha _ hzb) (ha' _ hzb) ?_ (he _ hzb)
    · have h1 := hza.1
      have h2 := hzb.1
      have hm0 : m = 0 := by
        have b1 : ((m : ℤ) : ℝ) * (2 * π) < 1 * (2 * π) := by linarith [h1.1, h2.2]
        have b2 : -1 * (2 * π) < (m : ℝ) * (2 * π) := by linarith [h1.2, h2.1]
        have c1 := lt_of_mul_lt_mul_right b1 Real.two_pi_pos.le
        have c2 := lt_of_mul_lt_mul_right b2 Real.two_pi_pos.le
        have d1 : m < 1 := by exact_mod_cast c1
        have d2 : -1 < m := by exact_mod_cast c2
        omega
      rw [hm0, Int.cast_zero, zero_mul, add_zero] at hu
      rw [hu]
    · rw [← hθeq, add_sub_add_right_eq_sub]
      exact ha _ hza
    · have := ha' _ hza
      rw [show φ (ka, θa) + (-m' : ℤ) * (2 * π) - φ' (ka, θb) = φ (ka, θa) - φ' (ka, θa) by
        push_cast; linarith]
      exact this
    · rw [H.c'_add_int, H.c'_add_int, ← hj]
      exact he _ hza
  · refine ⟨hn₀, (S 0).circle, (S 0).time + (0 : ℤ) * (2 * π), H.data.shift H.crossing n₀ 0, ?_⟩
    rw [H.data.data.c_add_int, H.data.data.c_add_int]
    exact H.wrong

/-- **The jogged curves carry an isotopic knot with fewer crossings in the wrong order.** -/
theorem exists_fewer (H : IsJogged g a δ d r ρ ε G S t w e K Δ c') (he : IsEmbedded g a d)
    (hbad : ∀ (s : Fin 2) (n : ℤ), t s - e / 2 ≠ n * π ∧ t s + e / 2 ≠ n * π) :
    ∃ δ' d' r', IsWindow g a δ' ∧ IsRectilinear g a δ' d' r' ∧ IsEmbedded g a d' ∧
      (wrongCrossings g a d' r').ncard < (wrongCrossings g a d r).ncard ∧
      SpineIsotopic g a (realise g a δ d) (realise g a δ' d') := by
  obtain ⟨R, hR₀, hrad⟩ := exists_window_radius H.roots H.sites.pos
  set δ' := min δ R with hδ'
  have h0 : 0 < δ' := lt_min H.window.1 hR₀
  have hle : δ' ≤ δ := min_le_left _ _
  have hw := H.window.mono h0 hle
  have hrad' : ∀ k < 2 * g, ∀ θ : ℝ,
      (|(loopX a k θ).re - a (k + 1)| ≤ δ' → ∃ n : ℤ, |θ - (π + n * (2 * π))| < ρ) ∧
      (|(loopX a k θ).re - a k| ≤ δ' → ∃ n : ℤ, |θ - n * (2 * π)| < ρ) := fun k hk θ =>
    ⟨fun h => (hrad k hk θ).1 (h.trans (min_le_right _ _)),
      fun h => (hrad k hk θ).2 (h.trans (min_le_right _ _))⟩
  obtain ⟨r', hr'⟩ := H.exists_rails
  have hR := H.isRectilinear hr' hle hrad' hbad
  obtain ⟨ν, hdata, hemb, hiso, -⟩ := exists_carried H.roots hw (H.data.data.mono hle) he
    H.contDiff H.periodic_c
    (fun k hk θ hθ => by
      obtain ⟨n, hn⟩ := (hrad' k (by omega) θ).1 hθ
      exact H.eq_near_mark n (Or.inl ⟨hk, rfl⟩) hn.le)
    (fun k hk θ hθ => by
      obtain ⟨n, hn⟩ := (hrad' (k + 1) hk θ).2 hθ
      exact H.eq_near_mark n (Or.inr ⟨Nat.succ_pos k, rfl⟩) hn.le)
    (fun k hk θ => by
      obtain ⟨L, hL⟩ := H.exists_direction hk θ
      exact ⟨((hr' k hk).rail).deriv_ne_zero θ, L,
        hL θ (by rw [sub_self, abs_zero]; exact H.sites.pos.le)⟩)
    (fun k hk j hj θ φ h => hR.inj hk hj h)
    (fun k hk j hj θ φ hne u hu => H.separated_segment he hk hj hne hu)
  exact ⟨δ', _, r', hw, { hR with data := hdata }, hemb, H.ncard_lt hr',
    (spineIsotopic_realise_mono H.roots H.window h0 hle H.data.data he).trans hiso⟩

end IsJogged

end Knot.SpineModel

end
