/-
Infinitesimal deformations near the boundary of the half-plane.
-/
import Canon.Lemmas.Analysis.HolderDbar.Periodic
import Canon.Lemmas.FurtherNotions.WeilPetersson.Transport

/-!
# Infinitesimal deformations are real at the boundary

The deck transformations of a hyperbolic surface of finite area change an infinitesimal deformation
of the surface by infinitesimal isometries of the half-plane.  So the deformation differs from an
infinitesimal isometry, at the distance `r` from any point, by at most a multiple of `eʳ`, where the
multiple does not depend on the point: this is clear on a compact part of the surface, and follows
from the periodicity at the punctures.  Infinitesimal isometries are real on the real line, so the
imaginary part of the deformation tends to zero there.

## Main results

* `FurtherNotions.WeilPetersson.exists_forall_nearIsometry`: the uniform bound.
* `FurtherNotions.WeilPetersson.exists_forall_abs_im_slash_lt`: the imaginary part near the real line.
-/

open UpperHalfPlane Teichmuller Topology
open scoped MatrixGroups ModularForm

namespace FurtherNotions.WeilPetersson

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {p : ℍ → S} {ι : S → Sbar}
  {g n : ℕ} {D D' : ℍ → ℂ} {z : ℍ} {C : ℝ}

/-- The vector field `D` differs from an infinitesimal isometry by at most `C eʳ` at the distance
`r` from `z`. -/
def NearIsometry (D : ℍ → ℂ) (z : ℍ) (C : ℝ) : Prop :=
  ∃ a b c : ℝ, ∀ w : ℍ, ‖D w - (a * (w : ℂ) ^ 2 + b * w + c)‖ ≤ C * (w.im * Real.exp (dist z w))

/-- The bound may be larger. -/
theorem monotone_nearIsometry (D : ℍ → ℂ) (z : ℍ) : Monotone (NearIsometry D z) := by
  rintro C C' hC ⟨a, b, c, h⟩
  refine ⟨a, b, c, fun w => (h w).trans ?_⟩
  have := w.im_pos.le
  gcongr

/-- An infinitesimal isometry may be added. -/
theorem NearIsometry.of_sub_eq (h : NearIsometry D z C) {a b c : ℝ}
    (hD : ∀ w : ℍ, D' w - D w = a * (w : ℂ) ^ 2 + b * w + c) : NearIsometry D' z C := by
  obtain ⟨a', b', c', h⟩ := h
  refine ⟨a' + a, b' + b, c' + c, fun w => (h w).trans_eq' (congrArg norm ?_)⟩
  push_cast
  linear_combination -hD w

/-- The property in another coordinate. -/
theorem NearIsometry.slash {m : SL(2, ℝ)} (h : NearIsometry D (m • z) C) :
    NearIsometry (D ∣[(-2 : ℤ)] (m : GL (Fin 2) ℝ)) z C := by
  obtain ⟨a, b, c, h⟩ := h
  obtain ⟨a', b', c', hq⟩ := exists_slash_quadratic m a b c
  refine ⟨a', b', c', fun w => ?_⟩
  have h1 := h (m • w)
  have h2 := congrArg norm (im_smul_mul_denom m w)
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (m • w).im_pos.le, Real.norm_of_nonneg w.im_pos.le] at h2
  rw [← hq w, slash_coe_apply, slash_coe_apply, ← sub_mul, norm_mul, neg_neg, zpow_ofNat, norm_pow,
    ← h2]
  rw [dist_smul] at h1
  calc _ ≤ C * ((m • w).im * Real.exp (dist z w)) * ‖denom m w‖ ^ 2 := by gcongr
    _ = _ := by ring

/-- The property in another coordinate, the other way round. -/
theorem NearIsometry.of_slash {m : SL(2, ℝ)}
    (h : NearIsometry (D ∣[(-2 : ℤ)] (m : GL (Fin 2) ℝ)) z C) : NearIsometry D (m • z) C := by
  have h1 : NearIsometry (D ∣[(-2 : ℤ)] (m : GL (Fin 2) ℝ)) (m⁻¹ • m • z) C := by
    rwa [inv_smul_smul]
  have h2 := h1.slash
  rwa [← SlashAction.slash_mul, ← map_mul, mul_inv_cancel, map_one, SlashAction.slash_one] at h2

/-- A vector field that is bounded for the metric of the Riemann sphere satisfies the bound at every
point. -/
theorem nearIsometry_of_norm_le {K : ℝ} (hK : ∀ z : ℍ, ‖D z‖ ≤ K * (1 + ‖(z : ℂ)‖ ^ 2)) (z : ℍ) :
    NearIsometry D z (2 * K * Real.exp (dist z I)) := by
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hK I)) (by positivity)
  refine ⟨0, 0, 0, fun w => ?_⟩
  have h1 : 1 + ‖(w : ℂ)‖ ^ 2 = 2 * w.im * Real.cosh (dist w I) := by
    have := w.im_pos.ne'
    rw [cosh_dist', ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, coe_re, coe_im, I_re, I_im]
    field_simp
    ring
  have h2 : Real.cosh (dist w I) ≤ Real.exp (dist z I) * Real.exp (dist z w) := by
    rw [← Real.exp_add, Real.cosh_eq]
    have h3 : dist w I ≤ dist z I + dist z w := by
      rw [add_comm, dist_comm z w]
      exact dist_triangle w z I
    have h4 := Real.exp_le_exp.2 h3
    have h5 := Real.exp_le_exp.2 ((neg_le_self (dist_nonneg (x := w) (y := I))).trans h3)
    linarith
  have := w.im_pos.le
  calc _ = ‖D w‖ := by simp
    _ ≤ K * (2 * w.im * Real.cosh (dist w I)) := h1 ▸ hK w
    _ ≤ K * (2 * w.im * (Real.exp (dist z I) * Real.exp (dist z w))) := by gcongr
    _ = _ := by ring

/-- A vector field in the coordinate of a translation. -/
theorem slash_trans_apply (D : ℍ → ℂ) (b : ℝ) (z : ℍ) :
    (D ∣[(-2 : ℤ)] (trans b : GL (Fin 2) ℝ)) z = D (trans b • z) := by
  have h : denom (trans b) z = 1 := by simp [denom, trans_apply]
  rw [slash_coe_apply, h, one_zpow, mul_one]

/-- A vector field of quadratic growth that the translation by `1` changes by an infinitesimal
isometry is periodic after subtracting an infinitesimal isometry. -/
theorem exists_periodic_sub {K : ℝ} (hK : ∀ z : ℍ, ‖D z‖ ≤ K * (1 + ‖(z : ℂ)‖ ^ 2)) {a b c : ℝ}
    (h : ∀ z : ℍ, D (trans 1 • z) - D z = a * (z : ℂ) ^ 2 + b * z + c) :
    ∃ a' b' : ℝ, ∀ z : ℍ, D (trans 1 • z) -
      (a' * ((trans 1 • z : ℍ) : ℂ) ^ 2 + b' * (trans 1 • z : ℍ) + (0 : ℝ)) =
        D z - (a' * (z : ℂ) ^ 2 + b' * z + (0 : ℝ)) := by
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hK I)) (by positivity)
  set β : ℝ := (b - a) / 2 with hβ
  set γ : ℝ := c - a / 3 - β with hγ
  set G : ℍ → ℂ := fun z => D z - (a / 3 * (z : ℂ) ^ 3 + β * (z : ℂ) ^ 2 + γ * z) with hG
  have hper (z : ℍ) : G (trans 1 • z) = G z := by
    have h1 := h z
    simp only [hG, trans_smul_coe, hγ, hβ]
    push_cast
    linear_combination h1
  have hn (n : ℕ) : G (trans n • I) = G I := by
    induction n with
    | zero => simp [trans_zero]
    | succ n ih => rw [Nat.cast_succ, add_comm, trans_add, mul_smul, hper, ih]
  -- a cubic would grow too fast
  have ha : a = 0 := by
    by_contra ha
    set M : ℝ := |a| + 2 * |β| + |γ| + ‖G I‖ + 3 * K with hM
    obtain ⟨n, hn1⟩ := exists_nat_gt (max 1 (3 * M / |a|))
    have hn2 : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn1
    have hn3 : 3 * M < n * |a| := (div_lt_iff₀ (abs_pos.2 ha)).1 ((le_max_right _ _).trans_lt hn1)
    have h1 := hK (trans n • I)
    have h2 : D (trans n • I) = G I +
        ((a / 3 * (n ^ 3 - 3 * n) + β * (n ^ 2 - 1) + γ * n : ℝ) : ℂ) +
          ((a / 3 * (3 * n ^ 2 - 1) + β * (2 * n) + γ : ℝ) : ℂ) * Complex.I := by
      rw [← hn n]
      simp only [hG, trans_smul_coe, coe_I]
      push_cast
      linear_combination (a / 3 * (Complex.I + 3 * n) + β) * Complex.I_sq
    have h3 : (D (trans n • I)).re =
        (G I).re + (a / 3 * (n ^ 3 - 3 * n) + β * (n ^ 2 - 1) + γ * n) := by
      rw [h2, Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
        Complex.I_re, mul_zero, add_zero]
    have h4 : ‖((trans n • I : ℍ) : ℂ)‖ ^ 2 = n ^ 2 + 1 := by
      rw [trans_smul_coe, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp
      ring
    rw [h4] at h1
    have p1 := abs_le.1 ((Complex.abs_re_le_norm _).trans h1)
    have p2 := abs_le.1 (Complex.abs_re_le_norm (G I))
    have p3 : |a * n| = |a| * n := by rw [abs_mul, Nat.abs_cast]
    have p4 : |γ * n| = |γ| * n := by rw [abs_mul, Nat.abs_cast]
    have hn4 : (1 : ℝ) ≤ n ^ 2 := one_le_pow₀ hn2.le
    have p5 : |β * (n ^ 2 - 1)| = |β| * (n ^ 2 - 1) := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hn4)]
    have h5 : |a / 3 * n ^ 3| ≤ M * n ^ 2 := by
      have q3 := abs_le.1 p3.le
      have q4 := abs_le.1 p4.le
      have q5 := abs_le.1 p5.le
      have r1 : |a| * n ≤ |a| * n ^ 2 := by gcongr; nlinarith
      have r2 : |γ| * n ≤ |γ| * n ^ 2 := by gcongr; nlinarith
      have r3 : |β| * (n ^ 2 - 1) ≤ |β| * n ^ 2 := by gcongr; linarith
      have r4 : ‖G I‖ ≤ ‖G I‖ * n ^ 2 := le_mul_of_one_le_right (norm_nonneg _) hn4
      have r5 : K ≤ K * n ^ 2 := le_mul_of_one_le_right hK0 hn4
      have r6 : 0 ≤ |β| * n ^ 2 := by positivity
      rw [h3] at p1
      refine abs_le.2 ⟨?_, ?_⟩ <;> rw [hM] <;> linarith
    rw [abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_of_pos (three_pos : (0 : ℝ) < 3)] at h5
    nlinarith
  refine ⟨β, γ, fun z => ?_⟩
  have h1 := hper z
  simp only [hG, ha] at h1
  simpa using h1

/-- **Infinitesimal deformations at a puncture**: in a coordinate in which the translation by `1` is
a deck transformation, the bound holds with one constant in a horoball. -/
theorem exists_forall_nearIsometry_of_trans
    (hd : ContDiffOn ℝ 1 (D ∘ ofComplex) {z | 0 < z.im}) {K : ℝ}
    (hb : ∀ z : ℍ, ‖beltrami D z‖ ≤ C ∧ ‖D z‖ ≤ K * (1 + ‖(z : ℂ)‖ ^ 2)) {a b c : ℝ}
    (h : ∀ z : ℍ, D (trans 1 • z) - D z = a * (z : ℂ) ^ 2 + b * z + c) :
    ∃ M, ∀ z ∈ {z : ℍ | 1 < z.im}, NearIsometry D z M := by
  obtain ⟨a', b', hper⟩ := exists_periodic_sub (fun z => (hb z).2) h
  set F : ℍ → ℂ := fun z => D z - (a' * (z : ℂ) ^ 2 + b' * z + (0 : ℝ)) with hF
  have hq : ContDiff ℝ 1 fun w : ℂ => (a' * w ^ 2 + b' * w + (0 : ℝ) : ℂ) := by fun_prop
  have key := HolderDbar.exists_norm_le_mul_one_add_im (u := F ∘ ofComplex) (C := 2 * C)
    (K := K + |a'| + |b'|) ?_ ?_ ?_
  · obtain ⟨M, hM⟩ := key
    refine ⟨2 * M, fun z hz => ⟨a', b', 0, fun w => ?_⟩⟩
    have h1 := hM w w.im_pos
    rw [Function.comp_apply, ofComplex_apply] at h1
    have hM0 : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1)
      (add_pos one_pos w.im_pos)
    have h2 : 1 ≤ w.im * Real.exp (dist z w) := hz.le.trans (im_le_im_mul_exp_dist z w)
    have h3 : w.im ≤ w.im * Real.exp (dist z w) :=
      le_mul_of_one_le_right w.im_pos.le (Real.one_le_exp dist_nonneg)
    calc _ ≤ M * (1 + w.im) := h1
      _ ≤ M * (w.im * Real.exp (dist z w) + w.im * Real.exp (dist z w)) := by gcongr
      _ = _ := by ring
  · refine (hd.sub hq.contDiffOn).congr fun w hw => ?_
    simp only [Function.comp_apply, hF]
    rw [ofComplex_apply_of_im_pos hw]
  · intro w hw
    have h1 := hper ⟨w, hw⟩
    have h2 : trans 1 • (⟨w, hw⟩ : ℍ) = ⟨w + 1, by simpa using hw⟩ :=
      UpperHalfPlane.ext (by simp [trans_smul_coe])
    rw [h2] at h1
    rw [Function.comp_apply, Function.comp_apply, ofComplex_apply_of_im_pos hw,
      ofComplex_apply_of_im_pos (by simpa using hw)]
    exact h1
  · intro w hw
    lift w to ℍ using hw
    have h1 : HolderDbar.dbar (F ∘ ofComplex) w = 2 * beltrami D w := by
      have h2 := beltrami_sub ((hd.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds
        w.im_pos)).differentiableAt one_ne_zero)
        ((differentiableAt_quadratic a' b' 0 w).restrictScalars ℝ)
      rw [beltrami_eq_zero (differentiableAt_quadratic a' b' 0 w), sub_zero] at h2
      rw [← h2, beltrami, mul_div_cancel₀ _ two_ne_zero]
      rfl
    rw [h1, Function.comp_apply, ofComplex_apply, norm_mul, Complex.norm_two]
    refine ⟨by linarith [(hb w).1], (norm_sub_le _ _).trans ?_⟩
    have h2 := norm_quadratic_le a' b' 0 w
    rw [abs_zero, add_zero] at h2
    linarith [(hb w).2]

/-- **Infinitesimal deformations are near infinitesimal isometries**, uniformly on the surface. -/
theorem exists_forall_nearIsometry (hp : IsFiniteAreaUniformization p)
    (hι : Surface.IsPuncturedSurface ι g n)
    (hd : ContDiffOn ℝ 1 (D ∘ ofComplex) {z | 0 < z.im})
    (hb : ∃ C : ℝ, ∀ z : ℍ, ‖beltrami D z‖ ≤ C ∧ ‖D z‖ ≤ C * (1 + ‖(z : ℂ)‖ ^ 2))
    (hi : ∀ γ ∈ deckGroup p, ∃ a b c : ℝ, ∀ z : ℍ,
      (D ∣[(-2 : ℤ)] (γ : GL (Fin 2) ℝ)) z - D z = a * (z : ℂ) ^ 2 + b * z + c) :
    ∃ M, ∀ z, NearIsometry D z M := by
  obtain ⟨C, hb⟩ := hb
  obtain ⟨Δ, hΔ⟩ := hp.1
  have hu := isUniformization_deckGroup hΔ
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb I).1
  refine exists_forall_of_horoball hu hι (monotone_nearIsometry D) (fun γ hγ z M h => ?_)
    (fun z => ⟨2 * C * Real.exp (1 + dist z I), ?_⟩) fun v hv => ?_
  · obtain ⟨a, b, c, hq⟩ := hi γ hγ
    exact (h.of_sub_eq hq).of_slash
  · filter_upwards [Metric.ball_mem_nhds z one_pos] with w hw
    refine monotone_nearIsometry D w ?_ (nearIsometry_of_norm_le (fun z => (hb z).2) w)
    have h := (dist_triangle w z I).trans (add_le_add_left (Metric.mem_ball.1 hw).le _)
    gcongr
  · obtain ⟨c, hc⟩ := hu.exists_isCuspChart hι (sheet_spec hΔ).1 (sheet_spec hΔ).2.image_eq
      (volume_sheet_lt_top hp) hv
    obtain ⟨K, hK⟩ := exists_norm_slash_le (fun z => (hb z).2) c
    obtain ⟨a, b, e, hT⟩ := exists_slash_sub_slash_eq c (hi _ (conj_trans_mem_deckGroup hc))
    obtain ⟨M, hM⟩ := exists_forall_nearIsometry_of_trans (contDiffOn_slash c hd) (fun z => ⟨by
      rw [norm_beltrami_slash c ((hd.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds
        (c • z).im_pos)).differentiableAt one_ne_zero)]
      exact (hb _).1, hK z⟩) fun z => (slash_trans_apply _ _ _ ▸ hT z)
    refine ⟨c, hc, 1, M, fun z hz => ?_⟩
    simpa using (hM _ hz).of_slash

/-- The imaginary part of a vector field near infinitesimal isometries, close to the real line. -/
theorem exists_abs_im_slash_le {K : ℝ} (hK : ∀ z : ℍ, ‖D z‖ ≤ K * (1 + ‖(z : ℂ)‖ ^ 2))
    (hD : ∀ z, NearIsometry D z C) (m : SL(2, ℝ)) : ∃ M, ∀ z : ℍ, z.im ≤ 1 →
      |((D ∣[(-2 : ℤ)] (m : GL (Fin 2) ℝ)) z).im| ≤ M * (1 + z.re ^ 2) * √z.im := by
  obtain ⟨K', hK'⟩ := exists_norm_slash_le hK m
  set f := D ∣[(-2 : ℤ)] (m : GL (Fin 2) ℝ)
  have hK0 : 0 ≤ K' := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hK' I)) (by positivity)
  have hC0 : 0 ≤ C := by
    obtain ⟨a, b, c, h⟩ := hD I
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h I)) (by positivity)
  refine ⟨2 * K' + 2 * C, fun z hz => ?_⟩
  have hs := Real.sqrt_pos.2 z.im_pos
  set s := √z.im with hs'
  have hss : s * s = z.im := Real.mul_self_sqrt z.im_pos.le
  -- a higher point over the same point of the real line
  let z₀ : ℍ := ⟨⟨z.re, s⟩, hs⟩
  obtain ⟨a, b, c, h⟩ := (hD (m • z₀)).slash
  have hq (y : ℝ) :
      (a * ((⟨z.re, y⟩ : ℂ)) ^ 2 + b * (⟨z.re, y⟩ : ℂ) + c : ℂ).im = y * (2 * a * z.re + b) := by
    simp [pow_two]
    ring
  have h0 := abs_le.1 ((Complex.abs_im_le_norm _).trans (h z₀))
  have h1 := abs_le.1 ((Complex.abs_im_le_norm _).trans (h z))
  rw [Complex.sub_im, hq s, dist_self, Real.exp_zero, mul_one] at h0
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 hz
  have hdist : Real.exp (dist z₀ z) = s⁻¹ := by
    have h2 : dist z₀ z = -Real.log s := by
      rw [dist_of_re_eq (show z₀.re = z.re from rfl), ← hss, Real.log_mul hs.ne' hs.ne',
        Real.dist_eq]
      change |Real.log s - (Real.log s + Real.log s)| = _
      rw [sub_add_cancel_left, abs_neg, abs_of_nonpos (Real.log_nonpos hs.le hs1)]
    rw [h2, Real.exp_neg, Real.exp_log hs]
  rw [Complex.sub_im, show (z : ℂ) = ⟨z.re, z.im⟩ from rfl, hq z.im, hdist, ← hss,
    mul_inv_cancel_right₀ hs.ne'] at h1
  have h2 := abs_le.1 ((Complex.abs_im_le_norm _).trans (hK' z₀))
  have h3 : ‖(z₀ : ℂ)‖ ^ 2 = z.re ^ 2 + s * s := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [h3] at h2
  change -(C * s) ≤ (f z₀).im - _ ∧ (f z₀).im - _ ≤ C * s at h0
  change _ ≤ (f z).im - _ ∧ (f z).im - _ ≤ _ at h1
  generalize (f z₀).im = u at *
  generalize 2 * a * z.re + b = t at *
  have hx := sq_nonneg z.re
  have h4 : |s * t| ≤ 2 * K' * (1 + z.re ^ 2) + C := by
    have h5 : K' * (1 + (z.re ^ 2 + s * s)) ≤ 2 * K' * (1 + z.re ^ 2) := by
      nlinarith [mul_nonneg hK0 hx]
    have h6 : C * s ≤ C := mul_le_of_le_one_right hC0 hs1
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h7 := abs_le.1 h4
  have h8 := mul_le_mul_of_nonneg_left h7.1 hs.le
  have h9 := mul_le_mul_of_nonneg_left h7.2 hs.le
  have h10 := mul_nonneg (mul_nonneg hC0 hs.le) hx
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Infinitesimal deformations are real at the boundary**: in every coordinate the imaginary part
tends to zero at the real line, uniformly on bounded sets. -/
theorem exists_forall_abs_im_slash_lt (hp : IsFiniteAreaUniformization p)
    (hι : Surface.IsPuncturedSurface ι g n)
    (hd : ContDiffOn ℝ 1 (D ∘ ofComplex) {z | 0 < z.im})
    (hb : ∃ C : ℝ, ∀ z : ℍ, ‖beltrami D z‖ ≤ C ∧ ‖D z‖ ≤ C * (1 + ‖(z : ℂ)‖ ^ 2))
    (hi : ∀ γ ∈ deckGroup p, ∃ a b c : ℝ, ∀ z : ℍ,
      (D ∣[(-2 : ℤ)] (γ : GL (Fin 2) ℝ)) z - D z = a * (z : ℂ) ^ 2 + b * z + c)
    (m : SL(2, ℝ)) (R : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ z : ℍ, ‖(z : ℂ)‖ ≤ R → z.im < δ →
      |((D ∣[(-2 : ℤ)] (m : GL (Fin 2) ℝ)) z).im| < ε := by
  obtain ⟨C, hC⟩ := exists_forall_nearIsometry hp hι hd hb hi
  obtain ⟨K, hK⟩ := hb
  obtain ⟨M, hM⟩ := exists_abs_im_slash_le (fun z => (hK z).2) hC m
  have hpos : 0 < |M| * (1 + R ^ 2) + 1 := by positivity
  refine ⟨min 1 ((ε / (|M| * (1 + R ^ 2) + 1)) ^ 2), by positivity, fun z hz hzδ => ?_⟩
  have h1 : √z.im < ε / (|M| * (1 + R ^ 2) + 1) :=
    (Real.sqrt_lt' (by positivity)).2 (hzδ.trans_le (min_le_right _ _))
  have h2 : z.re ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm z).trans hz) 2
  calc _ ≤ M * (1 + z.re ^ 2) * √z.im := hM z (hzδ.trans_le (min_le_left _ _)).le
    _ ≤ |M| * (1 + R ^ 2) * √z.im := by
      gcongr
      exact le_abs_self M
    _ ≤ (|M| * (1 + R ^ 2) + 1) * √z.im := by
      gcongr
      linarith
    _ < ε := by rwa [← lt_div_iff₀' hpos]

end FurtherNotions.WeilPetersson
