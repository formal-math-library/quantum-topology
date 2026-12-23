/-
Turns of functions without zeros on a punctured disc and on a strip with one hole.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.BandRects
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.DiscTurning

/-!
# Turns about a puncture and about a hole

A function without zeros on a punctured disc turns along every loop in it the number of its own
turns times those of the loop.  A small circle has the sign of the derivative as the turns of its
image.  On a strip with one hole in each period the turns along the two edges differ by those
round the hole.

## Main results

* `FloerAnalysis.SpinClass.winds_comp_punctured`: turns of composites in a punctured disc.
* `FloerAnalysis.SpinClass.eventually_winds_fderiv`: the turns of the image of a small circle.
* `FloerAnalysis.SpinClass.edges_sub_eq`: the edges of a strip with a hole.
-/

open scoped Topology Real
open Set Filter Metric Function PoleDegree EulerVect ComplexConjugate

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis.SpinClass

/-- Integer powers multiply the turns. -/
theorem winds_zpow {g : ℝ → ℂ} {m : ℤ} (h : Winds g m) (n : ℤ) :
    Winds (fun θ => g θ ^ n) (n * m) := by
  obtain ⟨l, hl, he, hm⟩ := h
  refine ⟨fun θ => n * l θ, continuous_const.mul hl,
    fun θ => by rw [Complex.exp_int_mul, he], ?_⟩
  push_cast
  linear_combination (n : ℂ) * hm

/-- A logarithm of a loop increases by the turns over each period. -/
theorem log_add_two_pi {g : ℝ → ℂ} (hp : Periodic g (2 * π)) {l : ℝ → ℂ} (hl : Continuous l)
    (he : ∀ θ, Complex.exp (l θ) = g θ) {n : ℤ} (h : l (2 * π) - l 0 = n * (2 * π * Complex.I))
    (θ : ℝ) : l (θ + 2 * π) = l θ + n * (2 * π * Complex.I) := by
  have e := log_sub_eq (hl.comp (continuous_add_const (2 * π))) hl
    (fun t => by simp only [comp_apply, he]; exact hp t) θ
  simp only [comp_apply, zero_add] at e
  linear_combination e + h

/-- The boundary circle repeats itself. -/
theorem periodic_rim : Periodic rim (2 * π) := fun θ => by
  simp [rim, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]

/-- **Composites in a punctured disc.** -/
theorem winds_comp_punctured {g : ℂ → ℂ} {ρ : ℝ}
    (hg : ContinuousOn g (closedBall 0 ρ \ {0})) (h0 : ∀ ζ ∈ closedBall (0 : ℂ) ρ \ {0}, g ζ ≠ 0)
    {r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) {n : ℤ} (hn : Winds (fun θ => g (r * rim θ)) n)
    {η : ℝ → ℂ} (hηp : Periodic η (2 * π)) (hηρ : ∀ θ, ‖η θ‖ ≤ ρ)
    {k : ℤ} (hk : Winds η k) : Winds (fun θ => g (η θ)) (n * k) := by
  have hρ : 0 < ρ := hr.trans_le hrρ
  obtain ⟨l, hl, hle, hlk⟩ := hk
  have hlp := log_add_two_pi hηp hl hle hlk
  -- without turns on the circles
  set G : ℂ → ℂ := fun ζ => g ζ * ζ ^ (-n) with hG
  have hGc : ContinuousOn G (closedBall 0 ρ \ {0}) :=
    hg.mul fun ζ hζ => ((continuousAt_zpow₀ ζ (-n)) (Or.inl hζ.2)).continuousWithinAt
  have hrw : Winds (fun θ => G (r * rim θ)) 0 := by
    have h1 : Winds (fun θ => (r : ℂ) * rim θ) 1 := by
      have hc : Winds (fun _ : ℝ => (r : ℂ)) 0 :=
        ⟨fun _ => Complex.log r, continuous_const,
          fun _ => Complex.exp_log (Complex.ofReal_ne_zero.2 hr.ne'), by simp⟩
      simpa using hc.mul winds_rim
    simpa [hG] using hn.mul (winds_zpow h1 (-n))
  obtain ⟨lG, hlG, hlGe, hlGp⟩ := exists_log_loop (fun θ => by simp only [periodic_rim θ]) hrw
  have hbase : Winds (fun θ => G (r * rim ((k : ℝ) * θ))) 0 :=
    ⟨fun θ => lG (k * θ), hlG.comp (continuous_const.mul continuous_id), fun θ => hlGe _, by
      simp [hlGp.int_mul k 0 ▸ (by simp : lG ((k : ℝ) * (2 * π)) = lG (0 + (k : ℝ) * (2 * π)))]⟩
  -- the straight path of logarithms
  set E : ℝ → ℝ → ℂ := fun τ θ =>
    ((1 - τ : ℝ) : ℂ) * ((Real.log r : ℂ) + ((k : ℝ) * θ : ℝ) * Complex.I) + (τ : ℂ) * l θ
  have hE : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ θ, Complex.exp (E τ θ) ∈ closedBall (0 : ℂ) ρ \ {0} := by
    intro τ hτ θ
    refine ⟨?_, Complex.exp_ne_zero _⟩
    rw [mem_closedBall_zero_iff, Complex.norm_exp]
    have h1 : (l θ).re ≤ Real.log ρ := by
      rw [← Real.exp_le_exp, Real.exp_log hρ, ← Complex.norm_exp, hle]
      exact hηρ θ
    have h2 : Real.log r ≤ Real.log ρ := Real.log_le_log hr hrρ
    rw [← Real.exp_log hρ, Real.exp_le_exp]
    simp only [E, Complex.add_re, Complex.ofReal_re, Complex.I_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_im]
    nlinarith [mul_le_mul_of_nonneg_left h1 hτ.1,
      mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hτ.2)]
  have hh := winds_of_homotopy (G := fun τ θ => G (Complex.exp (E τ θ)))
    (hGc.comp (f := fun q : ℝ × ℝ => Complex.exp (E q.1 q.2)) (by fun_prop)
      fun q hq => hE q.1 hq.1 q.2)
    (fun τ hτ θ => mul_ne_zero (h0 _ (hE τ hτ θ)) (zpow_ne_zero _ (Complex.exp_ne_zero _)))
    (fun τ _ θ => by
      have e : E τ (θ + 2 * π) = E τ θ + k * (2 * π * Complex.I) := by
        simp only [E, hlp θ]
        push_cast
        ring
      simp only [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]) (n := 0) (by
      convert hbase using 1
      funext θ
      simp [E, rim, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr])
  have hη' : Winds η k := ⟨l, hl, hle, hlk⟩
  have h1 : Winds (fun θ => G (η θ)) 0 := by simpa [E, hle] using hh
  have h2 := h1.mul (winds_zpow hη' n)
  rw [zero_add] at h2
  refine (congrArg (Winds · (n * k)) (funext fun θ => ?_)).mp h2
  have hne : η θ ≠ 0 := hle θ ▸ Complex.exp_ne_zero _
  simp only [hG, mul_assoc, ← zpow_add₀ hne, neg_add_cancel, zpow_zero, mul_one]

/-- **Small circles.**  The image of a small circle goes once round the image of the centre, with
the sign of the determinant of the derivative. -/
theorem eventually_winds_fderiv {G : ℂ → ℂ} {c : ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 c)
    (hGc : ContinuousOn G U) {A : ℂ →L[ℝ] ℂ} (hG : HasFDerivAt G A c) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hdet : 0 < (σ : ℝ) * (conj (A 1) * A Complex.I).im) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (∀ θ, G (c + t * rim θ) ≠ G c) ∧
      Winds (fun θ => G (c + t * rim θ) - G c) σ := by
  have hinj : Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun v hv => ?_
    have e : v.re • A 1 + v.im • A Complex.I = 0 := by
      rw [← map_smul, ← map_smul, ← map_add, ← hv]
      congr 1
      apply Complex.ext <;> simp
    have hne : (conj (A 1) * A Complex.I).im ≠ 0 := fun e0 => by simp [e0] at hdet
    have e1 := congrArg (fun u => (conj (A 1) * u).im) e
    have e2 := congrArg (fun u => (conj (A Complex.I) * u).im) e
    simp only [mul_add, mul_zero, Complex.zero_im, Complex.add_im, Complex.real_smul] at e1 e2
    have h1 : v.im * (conj (A 1) * A Complex.I).im = 0 := by
      simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im] at e1 ⊢
      linear_combination e1
    have h2 : v.re * (conj (A 1) * A Complex.I).im = 0 := by
      simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im] at e2 ⊢
      linear_combination -e2
    exact Complex.ext ((mul_eq_zero.1 h2).resolve_right hne) ((mul_eq_zero.1 h1).resolve_right hne)
  obtain ⟨K, hK, hanti⟩ := (A : ℂ →ₗ[ℝ] ℂ).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj)
  have hb : ∀ v, ‖v‖ ≤ K * ‖A v‖ := fun v => by simpa using hanti.le_mul_dist v 0
  obtain ⟨d, hd, hsmall⟩ := Metric.eventually_nhds_iff.1
    ((hG.isLittleO.def (show (0 : ℝ) < 1 / (2 * K) by positivity)).and
      (eventually_mem_set.2 hU))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)] with t ht htd
  rw [mem_Ioi] at ht
  have hdist : ∀ θ, dist (c + t * rim θ) c < d := fun θ => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_rim, mul_one, Complex.norm_real,
      Real.norm_of_nonneg ht.le]
    exact htd
  have hne : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ θ, ((1 - τ : ℝ) : ℂ) * A (t * rim θ) +
      (τ : ℂ) * (G (c + t * rim θ) - G c) ≠ 0 := by
    intro τ hτ θ e
    have h1 := (hsmall (hdist θ)).1
    rw [add_sub_cancel_left] at h1
    set v := (t : ℂ) * rim θ with hv
    have hv0 : 0 < ‖v‖ := by
      rw [hv, norm_mul, norm_rim, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.le]
      exact ht
    have e2 : A v = -((τ : ℂ) * (G (c + v) - G c - A v)) := by
      push_cast at e
      linear_combination e
    have h2 : ‖A v‖ ≤ 1 / (2 * K) * ‖v‖ := by
      rw [e2, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans h1
    have h3 := (hb v).trans (mul_le_mul_of_nonneg_left h2 K.2)
    have hKp : (0 : ℝ) < K := hK
    rw [show (K : ℝ) * (1 / (2 * K) * ‖v‖) = ‖v‖ / 2 by field_simp] at h3
    linarith
  refine ⟨fun θ e => hne 1 (right_mem_Icc.2 zero_le_one) θ (by simp [e]), ?_⟩
  have hlin : Winds (fun θ => A ((t : ℂ) * rim θ)) σ := by
    have hc : Winds (fun _ : ℝ => (t : ℂ)) 0 :=
      ⟨fun _ => Complex.log t, continuous_const,
        fun _ => Complex.exp_log (Complex.ofReal_ne_zero.2 ht.ne'), by simp⟩
    have h := winds_linear (Φ := A) (map_add A) (fun r x => by
        rw [← Complex.real_smul, map_smul, Complex.real_smul]) hσ hdet
      (ζ := fun θ => (t : ℂ) * rim θ)
      (continuous_const.mul continuous_rim) (fun θ => mul_ne_zero
        (Complex.ofReal_ne_zero.2 ht.ne') (by simp [rim]))
      (fun θ => by simp only [periodic_rim θ]) (k := 1) (by simpa using hc.mul winds_rim)
    simpa using h
  have h := winds_of_homotopy
    (G := fun τ θ => ((1 - τ : ℝ) : ℂ) * A ((t : ℂ) * rim θ) +
      (τ : ℂ) * (G (c + t * rim θ) - G c))
    (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul
      (A.continuous.comp
        (continuous_const.mul (continuous_rim.comp continuous_snd)))).continuousOn.add
      ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
        ((hGc.comp (f := fun q : ℝ × ℝ => c + t * rim q.2)
          (continuous_const.add (continuous_const.mul
            (continuous_rim.comp continuous_snd))).continuousOn
          fun q _ => (hsmall (hdist q.2)).2).sub continuousOn_const)))
    hne (fun τ _ θ => by simp only [periodic_rim θ]) (n := σ) (by simpa using hlin)
  simpa using h

/-- The turns of a loop told by a logarithm over one period. -/
theorem winds_eq_of_log {g : ℝ → ℂ} (hp : Periodic g (2 * π)) {n : ℤ} (h : Winds g n) {b : ℝ}
    {L : ℝ → ℂ} (hL : Continuous L) (he : ∀ θ ∈ Icc b (b + 2 * π), Complex.exp (L θ) = g θ) :
    L (b + 2 * π) - L b = n * (2 * π * Complex.I) := by
  obtain ⟨l, hl, hle, hln⟩ := h
  have hb : b ≤ b + 2 * π := by linarith [Real.pi_pos]
  set P : ℝ → ℝ := fun t => projIcc b (b + 2 * π) hb t
  have hP : Continuous P := continuous_subtype_val.comp continuous_projIcc
  have e : ∀ t, L (P t) - L (P 0) = l (P t) - l (P 0) :=
    log_sub_eq (hL.comp hP) (hl.comp hP) fun t => by
      simp only [hle]
      exact he _ (projIcc b (b + 2 * π) hb t).2
  have e1 := e b
  have e2 := e (b + 2 * π)
  simp only [P, projIcc_left, projIcc_right] at e1 e2
  linear_combination e2 - e1 + log_add_two_pi hp hl hle hln b

/-- **The edges of a strip with a hole.** -/
theorem edges_sub_eq {G : ℂ → ℂ} {ε ρ : ℝ} (hρ : 0 < ρ) (hρε : ρ ≤ ε) (hρπ : ρ < π)
    (hG : ContinuousOn G ((Icc (-ε) ε ×ℂ Icc (-π) π) \ ball 0 ρ))
    (h0 : ∀ ζ ∈ (Icc (-ε) ε ×ℂ Icc (-π) π) \ ball (0 : ℂ) ρ, G ζ ≠ 0)
    (hper : ∀ ζ, G (ζ + 2 * π * Complex.I) = G ζ) {m₁ m₂ n : ℤ}
    (h₁ : Winds (fun θ => G (ε + θ * Complex.I)) m₁)
    (h₂ : Winds (fun θ => G (-ε + θ * Complex.I)) m₂)
    (hn : Winds (fun θ => G (ρ * rim θ)) n) : m₁ - m₂ = n := by
  have hπ := Real.pi_pos
  have hε : 0 < ε := hρ.trans_le hρε
  set R : Set ℂ := Icc (-ε) ε ×ℂ Icc (-π) π with hR
  -- a comparison function which turns once round the hole and along the right edge
  set ψ : ℂ → ℂ := fun ζ => Complex.exp ζ - 1 with hψ
  have hψ0 : ∀ ζ : ℂ, |ζ.im| ≤ π → ζ ≠ 0 → ψ ζ ≠ 0 := fun ζ hi hne e => by
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (sub_eq_zero.1 e)
    rw [hk] at hi
    simp [abs_mul, abs_of_pos hπ] at hi
    have h2 : |(k : ℝ)| < 1 := by nlinarith [abs_nonneg (k : ℝ)]
    have : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    exact hne (by simp [hk, this])
  have hψball : Winds (fun θ => ψ (ρ * rim θ)) 1 := by
    obtain ⟨t, ⟨-, hw⟩, htρ, ht⟩ := ((eventually_winds_fderiv (c := 0) (U := univ) univ_mem
      (Continuous.continuousOn (by fun_prop : Continuous Complex.exp))
      ((Complex.hasDerivAt_exp 0).complexToReal_fderiv) (σ := 1) (Or.inl rfl) (by simp)).and
      ((eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hρ)).and
        self_mem_nhdsWithin)).exists
    replace ht : 0 < t := ht
    have hball : ∀ ζ ∈ closedBall (0 : ℂ) ρ \ {0}, ψ ζ ≠ 0 := fun ζ hζ =>
      hψ0 ζ ((Complex.abs_im_le_norm ζ).trans ((mem_closedBall_zero_iff.1 hζ.1).trans hρπ.le)) hζ.2
    have h := winds_comp_punctured (g := ψ) (Continuous.continuousOn (by fun_prop)) hball ht htρ
      (n := 1) (by simpa [hψ] using hw) (η := fun θ => (ρ : ℂ) * rim θ)
      (fun θ => by simp only [periodic_rim θ])
      (fun θ => by rw [norm_mul, norm_rim, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le])
      (k := 1) (by
        have hc : Winds (fun _ : ℝ => (ρ : ℂ)) 0 :=
          ⟨fun _ => Complex.log ρ, continuous_const,
            fun _ => Complex.exp_log (Complex.ofReal_ne_zero.2 hρ.ne'), by simp⟩
        simpa using hc.mul winds_rim)
    simpa using h
  have hexpper : ∀ a : ℂ, Periodic (fun θ : ℝ => Complex.exp (a + θ * Complex.I)) (2 * π) :=
    fun a θ => by simp [add_mul, ← add_assoc, Complex.exp_add]
  have hψ₁ : Winds (fun θ : ℝ => ψ (ε + θ * Complex.I)) 1 := by
    have he : Winds (fun θ : ℝ => Complex.exp (ε + θ * Complex.I)) 1 :=
      ⟨fun θ => ε + θ * Complex.I, by fun_prop, fun _ => rfl, by push_cast; ring⟩
    have hre : Winds (fun θ : ℝ => 1 - Complex.exp (-ε + -(θ * Complex.I))) 0 := by
      refine winds_of_re_pos (by fun_prop) (fun θ => ?_) ?_
      · rw [Complex.sub_re, Complex.one_re, sub_pos]
        refine lt_of_le_of_lt (Complex.re_le_norm _) ?_
        rw [Complex.norm_exp]
        simpa using hε
      · simp [Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I]
    have h := he.mul hre
    rw [add_zero] at h
    refine (congrArg (Winds · 1) (funext fun θ => ?_)).mp h
    simp only [hψ, mul_sub, mul_one, ← Complex.exp_add]
    rw [show (ε : ℂ) + θ * Complex.I + (-ε + -(θ * Complex.I)) = 0 by ring, Complex.exp_zero]
  have hψ₂ : Winds (fun θ : ℝ => ψ (-ε + θ * Complex.I)) 0 := by
    have hre : Winds (fun θ : ℝ => 1 - Complex.exp (-ε + θ * Complex.I)) 0 := by
      refine winds_of_re_pos (by fun_prop) (fun θ => ?_) ?_
      · rw [Complex.sub_re, Complex.one_re, sub_pos]
        refine lt_of_le_of_lt (Complex.re_le_norm _) ?_
        rw [Complex.norm_exp]
        simpa using hε
      · simpa using hexpper (-ε) 0
    have hc : Winds (fun _ : ℝ => (-1 : ℂ)) 0 :=
      ⟨fun _ => Complex.log (-1), continuous_const, fun _ => Complex.exp_log (by simp), by simp⟩
    simpa [hψ] using hc.mul hre
  -- without turns round the hole
  set G' : ℂ → ℂ := fun ζ => G ζ * ψ ζ ^ (-n) with hG'
  have hψR : ∀ ζ ∈ R \ ball (0 : ℂ) ρ, ψ ζ ≠ 0 := fun ζ hζ =>
    hψ0 ζ (abs_le.2 hζ.1.2) fun e => hζ.2 (e ▸ mem_ball_self hρ)
  have hG'c : ContinuousOn G' (R \ ball 0 ρ) :=
    hG.mul ((Continuous.continuousOn (by fun_prop)).zpow₀ _ fun ζ hζ => Or.inl (hψR ζ hζ))
  obtain ⟨l, hl, hle⟩ := exists_log_extension (g := fun ζ => G' (ρ * ζ)) (by
    simpa [hG'] using hn.mul (winds_zpow hψball (-n)))
  -- filled
  classical
  set H : ℂ → ℂ := fun ζ => if ζ ∈ ball (0 : ℂ) ρ then Complex.exp (l (ζ / ρ)) else G' ζ with hH
  have hsph : ∀ ζ : ℂ, ‖ζ‖ = ρ → Complex.exp (l (ζ / ρ)) = G' ζ := fun ζ hζ => by
    have hr : ζ / ρ = rim (Complex.arg ζ) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I ζ, hζ]
      rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hρ.ne'), rim]
    rw [hr, hle, ← hr, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hρ.ne')]
  have hHc : ContinuousOn H R := by
    refine ContinuousOn.mono ?_ (show R ⊆ closedBall 0 ρ ∪ R \ ball 0 ρ from fun ζ hζ =>
      (em (ζ ∈ ball (0 : ℂ) ρ)).elim (fun h => Or.inl (ball_subset_closedBall h))
        fun h => Or.inr ⟨hζ, h⟩)
    refine ContinuousOn.union_of_isClosed ?_ (hG'c.congr fun ζ hζ => if_neg hζ.2)
      isClosed_closedBall
      (((isClosed_Icc.preimage Complex.continuous_re).inter
        (isClosed_Icc.preimage Complex.continuous_im)).sdiff isOpen_ball)
    refine ((Complex.continuous_exp.comp
      (hl.comp (continuous_id.div_const (ρ : ℂ)))).continuousOn).congr
      fun ζ hζ => ?_
    simp only [hH, comp_apply, id_eq]
    split_ifs with h
    · rfl
    · exact (hsph ζ (le_antisymm (mem_closedBall_zero_iff.1 hζ)
        (not_lt.1 fun h' => h (mem_ball_zero_iff.2 h')))).symm
  have hH0 : ∀ ζ ∈ R, H ζ ≠ 0 := fun ζ hζ => by
    simp only [hH]
    split_ifs with h
    exacts [Complex.exp_ne_zero _,
      mul_ne_zero (h0 ζ ⟨hζ, h⟩) (zpow_ne_zero _ (hψR ζ ⟨hζ, h⟩))]
  -- a logarithm on the rectangle
  have hin : ∀ p ∈ Icc (-ε) ε ×ˢ Icc (-π) π, ((p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I ∈ R :=
    fun p hp => by simpa [hR, Complex.mem_reProdIm] using And.intro hp.1 hp.2
  obtain ⟨L, hL, hLe⟩ := exists_log_rect (show -ε ≤ ε by linarith) (show -π ≤ π by linarith)
    (f := fun p : ℝ × ℝ => H (p.1 + p.2 * Complex.I))
    (hHc.comp (by fun_prop) hin) fun p hp => hH0 _ (hin p hp)
  have hoff : ∀ a b : ℝ, (|a| = ε ∨ |b| = π) → (a : ℂ) + b * Complex.I ∉ ball (0 : ℂ) ρ :=
    fun a b h hb => by
      have hn := mem_ball_zero_iff.1 hb
      rcases h with h | h
      · have := (Complex.abs_re_le_norm _).trans_lt hn
        simp at this
        linarith
      · have := (Complex.abs_im_le_norm _).trans_lt hn
        simp at this
        linarith
  have hπ2 : -π + 2 * π = π := by ring
  have htop : ∀ a ∈ Icc (-ε) ε, Complex.exp (L (a, π) - L (a, -π)) = 1 := fun a ha => by
    rw [Complex.exp_sub, hLe _ ⟨ha, by linarith, le_rfl⟩, hLe _ ⟨ha, le_rfl, by linarith⟩]
    simp only [hH, if_neg (hoff a π (Or.inr (abs_of_pos hπ))),
      if_neg (hoff a (-π) (Or.inr (by rw [abs_neg, abs_of_pos hπ])))]
    have hG1 : G' (a + π * Complex.I) = G' (a + ((-π : ℝ) : ℂ) * Complex.I) := by
      simp only [hG', hψ]
      rw [show (a : ℂ) + π * Complex.I = (a + ((-π : ℝ) : ℂ) * Complex.I) + 2 * π * Complex.I by
        push_cast; ring, hper, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hG1]
    exact div_self (mul_ne_zero (h0 _ ⟨hin (a, -π) ⟨ha, le_rfl, by linarith⟩,
      hoff a (-π) (Or.inr (by rw [abs_neg, abs_of_pos hπ]))⟩) (zpow_ne_zero _ (hψR _
        ⟨hin (a, -π) ⟨ha, le_rfl, by linarith⟩,
          hoff a (-π) (Or.inr (by rw [abs_neg, abs_of_pos hπ]))⟩)))
  have hdiff : L (ε, π) - L (ε, -π) = L (-ε, π) - L (-ε, -π) := by
    have := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_Icc (a := -ε) (b := ε))
    have e := congrFun (Complex.eq_of_forall_exp_eq_exp (X := ↥(Icc (-ε) ε))
      (f := fun a : ↥(Icc (-ε) ε) => L ((a : ℝ), π) - L ((a : ℝ), -π))
      ((hL.comp (continuous_subtype_val.prodMk continuous_const)).sub
        (hL.comp (continuous_subtype_val.prodMk continuous_const)))
      (continuous_const (y := L (-ε, π) - L (-ε, -π)))
      (fun a => (htop _ a.2).trans (htop _ (left_mem_Icc.2 (by linarith))).symm)
      (x₀ := ⟨-ε, left_mem_Icc.2 (by linarith)⟩) rfl) ⟨ε, right_mem_Icc.2 (by linarith)⟩
    exact e
  have hedge : ∀ (a : ℝ) {m p : ℤ}, |a| = ε → Winds (fun θ => G (a + θ * Complex.I)) m →
      Winds (fun θ : ℝ => ψ (a + θ * Complex.I)) p →
      L (a, π) - L (a, -π) = (m - n * p : ℤ) * (2 * π * Complex.I) := by
    intro a m p ha hm hp
    have h := hm.mul (winds_zpow hp (-n))
    rw [show m + -n * p = m - n * p by ring] at h
    have e := winds_eq_of_log (g := fun θ : ℝ => G' (a + θ * Complex.I)) (fun θ => by
        simp only [hG', hψ]
        rw [show (a : ℂ) + ((θ + 2 * π : ℝ) : ℂ) * Complex.I =
          (a + θ * Complex.I) + 2 * π * Complex.I by push_cast; ring, hper, Complex.exp_add,
          Complex.exp_two_pi_mul_I, mul_one]) h (b := -π) (L := fun θ => L (a, θ))
      (hL.comp (continuous_const.prodMk continuous_id)) fun θ hθ => by
        rw [hπ2] at hθ
        rw [hLe (a, θ) ⟨abs_le.1 ha.le, hθ⟩]
        exact if_neg (hoff a θ (Or.inl ha))
    rwa [hπ2] at e
  have e₁ := hedge ε (abs_of_pos hε) (by simpa using h₁) hψ₁
  have e₂ := hedge (-ε) (by rw [abs_neg, abs_of_pos hε]) (by simpa using h₂)
    (by simpa using hψ₂)
  rw [hdiff, e₂] at e₁
  have := mul_right_cancel₀ Complex.two_pi_I_ne_zero e₁
  norm_cast at this
  linarith

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
