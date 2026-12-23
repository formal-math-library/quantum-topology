/-
One crossing in the wrong order is removed.
-/
import Canon.Lemmas.Knot.RectSurface.Ordered.JogIsotopy

/-!
# The step of ordering

For a crossing in the wrong order the margins, shifts and widths of two jogs can be chosen small
enough, so the knot is isotopic to one with fewer such crossings
(`Knot.SpineModel.IsRectilinear.exists_fewer_of_not_ordered`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Complex
open scoped ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ}

/-- The values next to one with a nonzero derivative are taken next to its time. -/
theorem exists_value_near {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ c) (i : Fin 3)
    {x p : ℝ} (hp : 0 < p) (hne : deriv c x i ≠ 0) :
    ∃ η > 0, ∀ y, |y - c x i| < η → ∃ z, |z - x| ≤ p ∧ c z i = y := by
  have hs : HasStrictDerivAt (fun z => c z i) (deriv c x i) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hc).contDiffAt.hasStrictDerivAt'
      (Rail.hasDerivAt_coord (hc.differentiable (by simp) x) i) (by simp)
  have hn : (fun z => c z i) '' Metric.closedBall x p ∈ 𝓝 (c x i) := by
    rw [← hs.map_nhds_eq hne]
    exact image_mem_map (Metric.closedBall_mem_nhds x hp)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hn
  refine ⟨η, hη, fun y hy => ?_⟩
  obtain ⟨z, hz, he⟩ := hball (show y ∈ Metric.ball (c x i) η from hy)
  exact ⟨z, hz, he⟩

theorem abs_shiftAt_le (S : Site) (ρ θ : ℝ) : |shiftAt S ρ θ| ≤ 1 := by
  rw [shiftAt, abs_le]
  have h1 := ramp_mem (S.time - 2 * ρ) (S.time + 2 * ρ)
    (θ - 2 * π * round ((θ - S.centre) / (2 * π)))
  have h2 := ramp_mem S.low S.high (θ - 2 * π * round ((θ - S.centre) / (2 * π)))
  exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

namespace IsRectilinear

variable {d : SpineData} {r : ℕ → Rail}

/-- The velocities of the circles are bounded below by one number. -/
theorem exists_speed (h : IsRectilinear g a δ d r) :
    ∃ m > 0, ∀ l < 2 * g, ∀ y, m ≤ ‖deriv (d.c l) y‖ := by
  have hone : ∀ l, ∃ m > 0, l < 2 * g → ∀ y, m ≤ ‖deriv (d.c l) y‖ := fun l => by
    by_cases hl : l < 2 * g
    · obtain ⟨m, hm, hle⟩ := (exists_periodic_bounds
        (contDiff_infty_iff_deriv.1 (h.data.smooth_c l)).2.continuous
        (periodic_deriv (h.data.periodic_c l))).2 (h.rail l hl).deriv_ne_zero
      exact ⟨m, hm, fun _ => hle⟩
    · exact ⟨1, one_pos, fun h' => absurd h' hl⟩
  choose m hm hle using hone
  obtain ⟨l₀, -, hmin⟩ := Finset.exists_min_image (Finset.range (2 * g + 1)) m
    ⟨0, Finset.mem_range.2 (by omega)⟩
  exact ⟨m l₀, hm l₀, fun l hl y => (hmin l (Finset.mem_range.2 (by omega))).trans (hle l hl y)⟩

/-- **A crossing in the wrong order can be removed.** -/
theorem exists_fewer_of_not_ordered (h : IsRectilinear g a δ d r) (hr : IsRoots g a)
    (hδ : IsWindow g a δ) (he : IsEmbedded g a d) (hno : ¬IsOrdered g a d r) :
    ∃ δ' d' r', IsWindow g a δ' ∧ IsRectilinear g a δ' d' r' ∧ IsEmbedded g a d' ∧
      (wrongCrossings g a d' r').ncard < (wrongCrossings g a d r).ncard ∧
      SpineIsotopic g a (realise g a δ d) (realise g a δ' d') := by
  classical
  rw [isOrdered_iff] at hno
  push Not at hno
  obtain ⟨k, θ, j, φ, hc, hle⟩ := hno
  have hwrong : d.c j φ 2 < d.c k θ 2 := lt_of_le_of_ne hle (h.height_ne hc).symm
  obtain ⟨S, rfl, rfl, rfl, rfl, hS⟩ := h.exists_sites hδ hc
  obtain ⟨G, hG, hM⟩ := h.exists_margin hδ S
  obtain ⟨ρ, hS, hM⟩ := (hS.and hM).exists
  have hρ := hS.pos
  obtain ⟨γ, hγ, hlines⟩ := h.exists_line_gap
  obtain ⟨η, hη, hnear⟩ := h.exists_near (show 0 < ρ / 4 by positivity)
  set ε := min (min γ η) G / 8 with hεdef
  have hε : 0 < ε := by positivity
  have hεγ : 8 * ε ≤ γ := by linarith [min_le_left (min γ η) G, min_le_left γ η]
  have hεη : 8 * ε ≤ η := by linarith [min_le_left (min γ η) G, min_le_right γ η]
  have hεG : 8 * ε ≤ G := by linarith [min_le_right (min γ η) G]
  have hdiff := h.differentiable_c
  have hgap : ∀ s, (S s).time ∈
      Ioo ((r (S s).circle).τ (S s).index) ((r (S s).circle).τ ((S s).index + 1)) := fun s =>
    ⟨by linarith [(hS.time_mem s).1], by linarith [(hS.time_mem s).2]⟩
  have hturns : ∀ s, Turns (r (S s).circle).m (r (S s).circle).τ (d.c (S s).circle) := fun s =>
    (h.rail _ (hS.lt s)).turns (hdiff _)
  -- the constants
  choose L hL using fun s : Fin 2 => (exists_periodic_bounds
    (contDiff_infty_iff_deriv.1 (h.data.smooth_c (S s).circle)).2.continuous
    (periodic_deriv (h.data.periodic_c (S s).circle))).1
  set M := max (L 0) (L 1) with hMdef
  have hLM : ∀ s x i, |deriv (d.c (S s).circle) x i| ≤ M := fun s x i => by
    refine (PiLp.norm_apply_le (deriv (d.c (S s).circle) x) i).trans ((hL s x).trans ?_)
    fin_cases s
    exacts [le_max_left _ _, le_max_right _ _]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hLM 0 0 0)
  have hσ : 0 < deriv Real.smoothTransition (3 / 4) :=
    Real.deriv_smoothTransition_pos (by norm_num) (by norm_num)
  set K := (M + 1) / deriv Real.smoothTransition (3 / 4) with hKdef
  have hK : K * deriv Real.smoothTransition (3 / 4) = M + 1 := div_mul_cancel₀ _ hσ.ne'
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨C, hC0, hC⟩ := exists_bound_deriv_smoothTransition
  obtain ⟨m, hm, hspeed⟩ := h.exists_speed
  -- the bound of the shift
  have hback : ∀ s, ∃ b > 0, ∀ o, |o| < b → ∀ x ∈ Icc (S s).low (S s).high,
      |o * deriv (ramp (S s).low (S s).high) x| < |deriv (d.c (S s).circle) x (fixAxis s)| ∧
      |o * deriv (ramp (S s).low (S s).high) x| ≤ m / 4 := by
    intro s
    obtain ⟨hb1, hb2, hb3⟩ := hS.back_mem s
    have hne : ∀ x ∈ Icc (S s).low (S s).high, deriv (d.c (S s).circle) x (fixAxis s) ≠ 0 :=
      fun x hx => by
        rw [fixAxis_eq]
        exact ((hturns s).coord (parity_rev (hS.back_parity s))
          ⟨by linarith [hx.1], by linarith [hx.2]⟩).2
    obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hb2.le)
      ((EuclideanSpace.proj (𝕜 := ℝ) (fixAxis s)).continuous.comp
        (contDiff_infty_iff_deriv.1 (h.data.smooth_c (S s).circle)).2.continuous).abs.continuousOn
    set D := C / ((S s).high - (S s).low) + 1 with hD
    have hD0 : 0 < D := by
      have : 0 ≤ C / ((S s).high - (S s).low) := div_nonneg hC0.le (by linarith)
      linarith
    have hz0 : 0 < |deriv (d.c (S s).circle) z (fixAxis s)| := abs_pos.2 (hne z hz)
    refine ⟨min |deriv (d.c (S s).circle) z (fixAxis s)| (m / 4) / D,
      div_pos (lt_min hz0 (by positivity)) hD0, fun o ho x hx => ?_⟩
    have h1 : |deriv (ramp (S s).low (S s).high) x| ≤ D := by
      linarith [abs_deriv_ramp_le hC hb2 x]
    rw [lt_div_iff₀ hD0] at ho
    have h2 : |o * deriv (ramp (S s).low (S s).high) x| ≤ |o| * D := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    exact ⟨h2.trans_lt (ho.trans_le ((min_le_left _ _).trans (hmin hx))),
      h2.trans (ho.le.trans (min_le_right _ _))⟩
  choose b hb hb' using hback
  choose ξ hξ hval using fun s : Fin 2 => exists_value_near (h.data.smooth_c (S s).circle)
    (moveAxis s) (x := (S s).time) (show 0 < ρ / 2 by positivity)
    ((hturns s).coord (hS.parity s) (hgap s)).2
  set o := min (min (min (b 0) (b 1)) (min (ξ 0) (ξ 1) / 3)) ε / 2 with hodef
  have ho : 0 < o := by
    have := hb 0; have := hb 1; have := hξ 0; have := hξ 1
    positivity
  have hoε : o ≤ ε / 2 := by
    linarith [min_le_right (min (min (b 0) (b 1)) (min (ξ 0) (ξ 1) / 3)) ε]
  have hob : ∀ s, o < b s := fun s => by
    have h1 := min_le_left (min (min (b 0) (b 1)) (min (ξ 0) (ξ 1) / 3)) ε
    have h2 := h1.trans (min_le_left _ _)
    fin_cases s
    · show o < b 0
      linarith [h2.trans (min_le_left _ _)]
    · show o < b 1
      linarith [h2.trans (min_le_right _ _)]
  have hoξ : ∀ s, 3 * o < ξ s := fun s => by
    have h1 := (min_le_left (min (min (b 0) (b 1)) (min (ξ 0) (ξ 1) / 3)) ε).trans
      (min_le_right _ _)
    fin_cases s
    · show 3 * o < ξ 0
      linarith [min_le_left (ξ 0) (ξ 1)]
    · show 3 * o < ξ 1
      linarith [min_le_right (ξ 0) (ξ 1)]
  -- the shifts and the times
  set v : Fin 2 → ℝ := fun s => deriv (d.c (S s).circle) (S s).time (moveAxis s) with hv
  set w : Fin 2 → ℝ := ![o, if 0 < v 0 * v 1 then -o else o] with hwdef
  have hw : ∀ s, |w s| = o := fun s => by
    fin_cases s <;> simp [hwdef, apply_ite abs, abs_of_pos ho]
  have hsign : v 0 * v 1 * (w 0 * w 1) < 0 := by
    have hne : v 0 * v 1 ≠ 0 := mul_ne_zero ((hturns 0).coord (hS.parity 0) (hgap 0)).2
      ((hturns 1).coord (hS.parity 1) (hgap 1)).2
    by_cases hp : 0 < v 0 * v 1
    · simp only [hwdef, hp, if_true, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [mul_pos ho ho]
    · simp only [hwdef, hp, if_false, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact mul_neg_of_neg_of_pos (lt_of_le_of_ne (not_lt.1 hp) hne) (mul_pos ho ho)
  have htime : ∀ s, ∃ t, |t - (S s).time| ≤ ρ / 2 ∧
      d.c (S s).circle t (moveAxis s) = d.c (S s).circle (S s).time (moveAxis s) +
        w s.rev * (1 / 2 - ramp (S s.rev).low (S s.rev).high (S s.rev).time -
          crossShift S ρ s) := fun s => by
    refine hval s _ ?_
    rw [add_sub_cancel_left, abs_mul, hw]
    have h1 := ramp_mem (S s.rev).low (S s.rev).high (S s.rev).time
    have h2 : |crossShift S ρ s| ≤ 1 := by
      rw [crossShift]
      split_ifs
      exacts [abs_shiftAt_le _ _ _, abs_zero.trans_le zero_le_one]
    rw [abs_le] at h2
    calc o * |1 / 2 - ramp (S s.rev).low (S s.rev).high (S s.rev).time - crossShift S ρ s|
        ≤ o * 3 := mul_le_mul_of_nonneg_left
          (abs_le.2 ⟨by linarith [h1.2], by linarith [h1.1]⟩) ho.le
      _ < ξ s := by linarith [hoξ s]
  choose t ht htarget using htime
  -- the width
  set emax := min (ρ / 2) (ε / (2 * (M + K + 1))) with hemax
  have hem : 0 < emax := by positivity
  obtain ⟨e, hE, he1, he2⟩ := (Set.Countable.dense_compl ℝ
    ((Set.countable_range fun p : Fin 2 × ℤ => 2 * (t p.1 - p.2 * π)).union
      (Set.countable_range fun p : Fin 2 × ℤ => 2 * (p.2 * π - t p.1)))).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.2 hem)
  have heρ : e ≤ ρ / 2 := he2.le.trans (min_le_left _ _)
  have hnear' : ∀ s, |t s - (S s).time| + e ≤ ρ := fun s => by linarith [ht s]
  choose Δ hΔs hΔp hΔ using fun s : Fin 2 => exists_jog (s₀ := (S s).centre) (rad := (S s).radius)
    (h.data.smooth_c (S s).circle) (fixAxis s) (moveAxis s) (w s) (turnSign s * K) he1
    (hS.back_mem s).2.1 (hS.radius_lt s)
    (show |t s - (S s).centre| + e ≤ (S s).radius by
      have := abs_sub_le (t s) (S s).time (S s).centre
      linarith [hnear' s, (hS.in_window s).1])
    (by linarith [(hS.in_window s).2.1]) (by linarith [(hS.in_window s).2.2])
  have hgent := fun s => hb' s (w s) (by rw [hw]; exact hob s)
  have hsmall : ∀ s x i, |Δ s x i| < ε := fun s x i => by
    obtain ⟨n, hn⟩ := exists_translate x (S s).centre
    rw [show Δ s x = Δ s (x + n * (2 * π)) by simpa using ((hΔp s).int_mul n x).symm,
      (hΔ s _ hn).1]
    have h1 : |turnSign s * K| = K := by
      fin_cases s <;> simp [turnSign, abs_of_nonneg hK0]
    refine (abs_jogField_le (h.data.smooth_c _) (hLM s) he1 _ _ _ _ _ _ _ _ _).trans_lt ?_
    rw [hw, h1]
    have h2 : e * (2 * (M + K + 1)) < ε :=
      (lt_div_iff₀ (by positivity)).1 (he2.trans_le (min_le_right _ _))
    nlinarith
  refine (IsJogged.exists_fewer (ρ := ρ) (ε := ε) (G := G) (S := S) (t := t) (w := w) (e := e)
    (K := K) (Δ := Δ) (c' := fun l x => d.c l x + (if (S 0).circle = l then Δ 0 x else 0) +
      (if (S 1).circle = l then Δ 1 x else 0)) ?_ he fun s n => ⟨fun hh => ?_, fun hh => ?_⟩)
  · exact
      { data := h
        sites := hS
        e_pos := he1
        near := hnear'
        shift_ne := fun s h0 => ho.ne' (by rw [← hw s, h0, abs_zero])
        steep := fun s x => by rw [hK]; linarith [hLM s x 2]
        gentle := fun s x hx => (hgent s x hx).1
        smooth := hΔs
        periodic := hΔp
        jog := hΔ
        eq := fun _ _ => rfl
        roots := hr
        window := hδ
        margin := hM
        crossing := hc
        wrong := hwrong
        eps_pos := hε
        eps_le := hεG
        small := hsmall
        lines := fun k hk l hl s i i' hi hi' x hx y hy hlt =>
          hlines k hk l hl s i i' hi hi' x hx y hy (hlt.trans_le hεγ)
        meet := fun k hk j hj x y h0 h1 =>
          hnear k hk j hj x y (h0.trans_le hεη) (h1.trans_le hεη)
        target := htarget
        sign := hsign
        slow := fun s x hx l hl y => (hgent s x hx).2.trans (by linarith [hspeed l hl y]) }
  · exact hE (Or.inl ⟨(s, n), by simp only; linarith⟩)
  · exact hE (Or.inr ⟨(s, n), by simp only; linarith⟩)

end IsRectilinear

end Knot.SpineModel

end
