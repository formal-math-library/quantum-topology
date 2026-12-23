/-
Logarithms and discs in the cylinder of a tunnel.
-/
import Canon.Bridge.Proofs.Heegaard.Tunnel.Cylinder
import Canon.Lemmas.FloerAnalysis.SURG.TunnelModelSurface
import Canon.Lemmas.FloerAnalysis.SpinClass.BandRects
import Canon.Lemmas.Topology.ContinuousLog

/-!
# The cylinder of a tunnel

In the chart of a tunnel the closed cylinder `x² + y² ≤ 1`, `|z| ≤ 1` is cut by the side into the
tunnel and a shell.  The shell retracts onto the middle circle of the side, so a function without
zeros has a logarithm there as soon as it has one on that circle, and loops of the tunnel bound
discs of it.

## Main results

* `FloerTheory.NegativeDefinite.exists_log_shell`: the logarithm.
* `FloerTheory.NegativeDefinite.exists_disc_tunnel`: the disc.
-/

open scoped Topology Real
open Set Metric Function Real Manifold3 Manifold3.TunnelFilling FloerAnalysis.Surgery
open Bridge (tunnelCylinder isCompact_tunnelCylinder)

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- The closed cylinder is star-shaped about the origin. -/
theorem starConvex_tunnelCylinder : StarConvex ℝ (0 : E3) tunnelCylinder := by
  rw [starConvex_zero_iff]
  intro q hq a ha ha'
  simp only [tunnelCylinder, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, mul_pow, abs_mul,
    abs_of_nonneg ha]
  have h : a ^ 2 ≤ 1 := pow_le_one₀ ha ha'
  exact ⟨by nlinarith [hq.1, sq_nonneg (q 0), sq_nonneg (q 1)],
    (mul_le_of_le_one_left (abs_nonneg _) ha').trans hq.2⟩

/-- **The logarithm on the shell.**  A function without zeros on the shell has a logarithm there
when it has one on the middle circle of the side. -/
theorem exists_log_shell {ρ : E3 → ℂ}
    (hρ : ContinuousOn ρ (tunnelCylinder ∩ {q | 0 ≤ modelDefect q}))
    (hρ0 : ∀ q ∈ tunnelCylinder ∩ {q | 0 ≤ modelDefect q}, ρ q ≠ 0) {L : E3 → ℂ}
    (hL : ContinuousOn L (range (sidePoint 0)))
    (hLe : ∀ u, Complex.exp (L (sidePoint 0 u)) = ρ (sidePoint 0 u)) :
    ∃ l : E3 → ℂ, ContinuousOn l (tunnelCylinder ∩ {q | 0 ≤ modelDefect q}) ∧
      ∀ q ∈ tunnelCylinder ∩ {q | 0 ≤ modelDefect q}, Complex.exp (l q) = ρ q := by
  classical
  set A : Set E3 := tunnelCylinder ∩ {q | 0 ≤ modelDefect q}
  set r₀ : ℝ := √(sideSq 0)
  have hr₀ : 0 < r₀ ∧ r₀ ≤ 1 :=
    ⟨Real.sqrt_pos.2 (sideSq_pos (by simp)), Real.sqrt_le_one.2 (sideSq_mem 0).2⟩
  have hχ : smoothTransition (r₀ ^ 2) = 1 / 2 := by
    rw [Real.sq_sqrt (sideSq_mem 0).1, smoothTransition_sideSq (by simp)]
    norm_num
  set ra : E3 → ℝ := fun q => ‖((q 0 : ℂ) + q 1 * Complex.I)‖
  have hra : Continuous ra := by fun_prop
  have hsq : ∀ q, ra q ^ 2 = q 0 ^ 2 + q 1 ^ 2 := fun q => by
    simp only [ra, Complex.norm_add_mul_I]
    exact Real.sq_sqrt (by positivity)
  have hr : ∀ q ∈ A, 0 < ra q ∧ ra q ≤ 1 := fun q hq => by
    refine ⟨(norm_nonneg _).lt_of_ne fun e => ?_, ?_⟩
    · have h : 0 ≤ modelDefect q := hq.2
      have e' : ra q = 0 := e.symm
      rw [modelDefect, ← hsq, e', zero_pow two_ne_zero, smoothTransition.zero] at h
      nlinarith [sq_nonneg (q 2)]
    · nlinarith [hsq q, hq.1.1, norm_nonneg ((q 0 : ℂ) + q 1 * Complex.I)]
  set cl : ℝ → ℝ := fun x => max 0 (min 1 x)
  set R : ℝ → E3 → ℝ := fun s q =>
    r₀ + cl (3 * s) * (1 - r₀) + cl (3 * s - 2) * (ra q - 1)
  set G : ℝ → E3 → E3 := fun s q =>
    WithLp.toLp 2 ![R s q / ra q * q 0, R s q / ra q * q 1, cl (3 * s - 1) * q 2]
  have hG : ContinuousOn (fun p : ℝ × E3 => G p.1 p.2) (univ ×ˢ A) := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    have h : ContinuousOn (fun p : ℝ × E3 => R p.1 p.2 / ra p.2) (univ ×ˢ A) :=
      (by fun_prop : Continuous fun p : ℝ × E3 => R p.1 p.2).continuousOn.div
        (hra.comp continuous_snd).continuousOn fun p hp => (hr p.2 hp.2).1.ne'
    fin_cases i <;> simp
    · exact h.mul (by fun_prop)
    · exact h.mul (by fun_prop)
    · fun_prop
  have hcl : ∀ x, 0 ≤ cl x ∧ cl x ≤ 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hGA : ∀ s, ∀ q ∈ A, G s q ∈ A := fun s q hq => by
    obtain ⟨h0, h1⟩ := hr q hq
    have hRb : ra q ≤ R s q ∨ r₀ ≤ R s q := by
      by_cases hs : 3 * s - 2 ≤ 0
      · right
        have : cl (3 * s - 2) = 0 := max_eq_left ((min_le_right _ _).trans hs)
        simp only [R, this]
        nlinarith [(hcl (3 * s)).1]
      · left
        have : cl (3 * s) = 1 := by
          rw [show cl (3 * s) = max 0 (min 1 (3 * s)) from rfl, min_eq_left (by linarith),
            max_eq_right zero_le_one]
        simp only [R, this]
        nlinarith [(hcl (3 * s - 2)).2]
    have hR1 : R s q ≤ 1 := by
      simp only [R]
      nlinarith [(hcl (3 * s)).2, (hcl (3 * s - 2)).1]
    have hR0 : 0 < R s q := hRb.elim h0.trans_le hr₀.1.trans_le
    have hs2 : G s q 0 ^ 2 + G s q 1 ^ 2 = R s q ^ 2 := by
      simp only [G, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
      rw [← mul_add, ← hsq q, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h0.ne')]
    have h2 : G s q 2 = cl (3 * s - 1) * q 2 := by simp [G]
    have hz : |G s q 2| ≤ |q 2| := by
      rw [h2, abs_mul, abs_of_nonneg (hcl _).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hcl _).2
    refine ⟨⟨hs2 ▸ pow_le_one₀ hR0.le hR1, hz.trans hq.1.2⟩, ?_⟩
    show 0 ≤ modelDefect (G s q)
    rw [modelDefect, hs2]
    have hzz : G s q 2 ^ 2 ≤ q 2 ^ 2 := sq_le_sq.2 hz
    by_cases hs : 3 * s - 2 ≤ 0
    · by_cases hs' : 3 * s - 1 ≤ 0
      · rw [h2, show cl (3 * s - 1) = 0 from max_eq_left ((min_le_right _ _).trans hs'), zero_mul]
        have hc2 : cl (3 * s - 2) = 0 := max_eq_left ((min_le_right _ _).trans hs)
        have hle : r₀ ≤ R s q := by
          simp only [R, hc2]
          nlinarith [(hcl (3 * s)).1]
        have := smoothTransition.monotone (pow_le_pow_left₀ hr₀.1.le hle 2)
        linarith
      · have hR : R s q = 1 := by
          simp only [R, show cl (3 * s - 2) = 0 from max_eq_left ((min_le_right _ _).trans hs),
            show cl (3 * s) = 1 by
              rw [show cl (3 * s) = max 0 (min 1 (3 * s)) from rfl, min_eq_left (by linarith),
                max_eq_right zero_le_one]]
          ring
        rw [hR, one_pow, smoothTransition.one]
        nlinarith [(sq_le_one_iff_abs_le_one (q 2)).2 hq.1.2]
    · have hRr : ra q ≤ R s q := by
        simp only [R, show cl (3 * s) = 1 by
          rw [show cl (3 * s) = max 0 (min 1 (3 * s)) from rfl, min_eq_left (by linarith),
            max_eq_right zero_le_one]]
        nlinarith [(hcl (3 * s - 2)).2]
      have := smoothTransition.monotone (pow_le_pow_left₀ h0.le hRr 2)
      rw [hsq] at this
      have h : 0 ≤ modelDefect q := hq.2
      rw [modelDefect] at h
      linarith
  have h1 : ∀ q ∈ A, G 1 q = q := fun q hq => by
    ext i
    fin_cases i <;> norm_num [G, R, cl, (hr q hq).1.ne']
    rfl
  have h0 : ∀ q ∈ A, G 0 q ∈ range (sidePoint 0) := fun q hq => by
    refine ⟨⟨((q 0 : ℂ) + q 1 * Complex.I) / ra q, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact div_self (hr q hq).1.ne'
    ext i
    fin_cases i <;> norm_num [G, R, cl, sidePoint, Complex.div_ofReal_re, Complex.div_ofReal_im]
    <;> simp only [r₀] <;> ring
  have hp : Continuous fun p : unitInterval × A => ρ (G p.1 p.2) :=
    hρ.comp_continuous (hG.comp_continuous (f := fun p : unitInterval × A =>
        ((p.1 : ℝ), (p.2 : E3)))
      (by fun_prop) fun p => ⟨mem_univ _, p.2.2⟩) fun p => hGA _ _ p.2.2
  obtain ⟨U, hU, hUe, -⟩ := Complex.exists_continuous_log_homotopy hp
    (fun p => hρ0 _ (hGA _ _ p.2.2)) (u := fun q : A => L (G 0 q))
    (hL.comp_continuous (hG.comp_continuous (f := fun q : A => ((0 : ℝ), (q : E3)))
      (by fun_prop) fun q => ⟨mem_univ _, q.2⟩) fun q => h0 _ q.2)
    (fun q => by
      obtain ⟨u, hu⟩ := h0 _ q.2
      show Complex.exp (L (G 0 q)) = ρ (G ((0 : unitInterval) : ℝ) q)
      rw [Icc.coe_zero, ← hu, hLe])
  refine ⟨fun q => if h : q ∈ A then U (1, ⟨q, h⟩) else 0, ?_, fun q hq => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (hU.comp ((continuous_const (y := (1 : unitInterval))).prodMk continuous_id)).congr fun q
        => by simp [q.2]
  · show Complex.exp (if h : q ∈ A then U (1, ⟨q, h⟩) else 0) = ρ q
    rw [dif_pos hq, hUe]
    show ρ (G ((1 : unitInterval) : ℝ) q) = ρ q
    rw [Icc.coe_one, h1 q hq]

/-- **A loop of the tunnel bounds a disc of it.** -/
theorem exists_disc_tunnel {γ : Circle → E3} (hγ : Continuous γ)
    (hγm : ∀ u, γ u ∈ tunnelCylinder ∩ tunnelModel) :
    ∃ D : ℂ → E3, Continuous D ∧ MapsTo D (closedBall 0 1) (tunnelCylinder ∩ tunnelModel) ∧
      ∀ u : Circle, D u = γ u := by
  have hc : ∀ i, Continuous fun v : ℂ => ‖v‖ * γ (Circle.exp (Complex.arg v)) i := fun i =>
    continuous_norm_mul_comp_exp_arg (f := fun u => γ u i) (by fun_prop)
  have hden : ∀ v : ℂ, max ‖v‖ (1 / 4) ≠ 0 := fun v =>
    (lt_max_of_lt_right (by norm_num : (0 : ℝ) < 1 / 4)).ne'
  have hden' : ∀ v : ℂ, max 1 (2 * ‖v‖) ≠ 0 := fun v =>
    (lt_max_of_lt_left (zero_lt_one' ℝ)).ne'
  refine ⟨fun v => WithLp.toLp 2
    ![max 0 (2 * ‖v‖ - 1) / max ‖v‖ (1 / 4) * (‖v‖ * γ (Circle.exp (Complex.arg v)) 0),
      max 0 (2 * ‖v‖ - 1) / max ‖v‖ (1 / 4) * (‖v‖ * γ (Circle.exp (Complex.arg v)) 1),
      2 / max 1 (2 * ‖v‖) * (‖v‖ * γ (Circle.exp (Complex.arg v)) 2)], ?_, fun v hv => ?_,
    fun u => ?_⟩
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    have hk := ((by fun_prop : Continuous fun v : ℂ => max 0 (2 * ‖v‖ - 1)).div
      (by fun_prop : Continuous fun v : ℂ => max ‖v‖ (1 / 4)) hden)
    have hk' := ((continuous_const (y := (2 : ℝ))).div
      (by fun_prop : Continuous fun v : ℂ => max 1 (2 * ‖v‖)) hden')
    fin_cases i
    exacts [hk.mul (hc 0), hk.mul (hc 1), hk'.mul (hc 2)]
  · obtain ⟨⟨hg1, hg2⟩, hg3⟩ := hγm (Circle.exp (Complex.arg v))
    have hn := mem_closedBall_zero_iff.1 hv
    have hn0 := norm_nonneg v
    set g := γ (Circle.exp (Complex.arg v))
    rw [mem_tunnelModel_iff] at hg3
    have key : ∀ {l μ : ℝ}, 0 ≤ l → l ≤ 1 → 0 ≤ μ → μ ≤ 1 → l = 0 ∨ μ = 1 →
        WithLp.toLp 2 ![l * g 0, l * g 1, μ * g 2] ∈ tunnelCylinder ∩ tunnelModel := by
      intro l μ hl hl1 hμ hμ1 h
      have hl2 : l ^ 2 ≤ 1 := pow_le_one₀ hl hl1
      refine ⟨⟨?_, ?_⟩, mem_tunnelModel_iff.2 ?_⟩
      · simp
        nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]
      · simp [abs_mul, abs_of_nonneg hμ]
        exact (mul_le_of_le_one_left (abs_nonneg _) hμ1).trans hg2
      · simp only [modelDefect, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_pow]
        rcases h with rfl | rfl
        · simp only [zero_pow two_ne_zero, zero_mul, add_zero, smoothTransition.zero]
          nlinarith [sq_nonneg (μ * g 2)]
        · have := smoothTransition.monotone (show l ^ 2 * g 0 ^ 2 + l ^ 2 * g 1 ^ 2 ≤
            g 0 ^ 2 + g 1 ^ 2 by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)])
          rw [modelDefect] at hg3
          linarith
    rcases le_total ‖v‖ (1 / 2) with h | h
    · convert key (l := 0) (μ := 2 * ‖v‖) le_rfl zero_le_one (by linarith) (by linarith)
        (Or.inl rfl) using 1
      beta_reduce
      rw [max_eq_left (by linarith : 2 * ‖v‖ - 1 ≤ 0), max_eq_left (by linarith : 2 * ‖v‖ ≤ 1)]
      ext i; fin_cases i <;> simp
      ring
    · convert key (l := 2 * ‖v‖ - 1) (μ := 1) (by linarith) (by linarith) zero_le_one le_rfl
        (Or.inr rfl) using 1
      beta_reduce
      rw [max_eq_right (by linarith : 0 ≤ 2 * ‖v‖ - 1), max_eq_left (by linarith : 1 / 4 ≤ ‖v‖),
        max_eq_right (by linarith : 1 ≤ 2 * ‖v‖)]
      ext i; fin_cases i <;> simp [g] <;> field_simp
  · have hu : Circle.exp (Complex.arg (u : ℂ)) = u := Circle.exp_arg u
    simp only [Circle.norm_coe, hu]
    ext i; fin_cases i <;> norm_num
    rfl

end FloerTheory.NegativeDefinite

end
