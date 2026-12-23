/-
From a condition to a clock, through a family of conditions.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.NearbyClocks

/-!
# From a family of conditions to a clock

Let `h x` be a family of conditions with complex values, and let a clock `c` tell for which `x` a
trajectory satisfies the condition `h x`.  Then the trajectories which satisfy the condition `h 0`
are counted by the zeros of the clock, in a region to whose border they do not come.

## Main result

* `FurtherProofs.MonopoleKnot.CountedDatum.clockEntries_eq_of_family`
-/

open scoped ComplexConjugate ContDiff Real
open Complex Module Relation

noncomputable section

namespace FurtherProofs.MonopoleKnot.CountedDatum

/-- **The path from a function to a clock.**  The functions on the path are combinations of a
function `f`, of a value `g` at the point `Y` of a family and of the clock `c`. -/
private theorem exists_clockPath {R η δ : ℝ} (hη : 0 < η) (hηR : η < R) (hδ : 0 < δ) :
    ∃ (F : ℝ × (ℂ × ℂ) × ℂ → ℂ) (Y : ℝ × ℂ → ℂ), ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ Y ∧
      (∀ l c, ‖Y (l, c)‖ ≤ R) ∧ (∀ f g c, F (0, (f, g), c) = f) ∧
      (∀ l f g c, δ < ‖c‖ → F (l, (f, g), c) = 0 → g ≠ 0 → Y (l, c) = 0 ∧ (f * conj g).re ≤ 0) ∧
      (∀ f g c, ‖c‖ < δ / 4 → F (1, (f, g), c) = c) ∧
      ∀ f g c, F (1, (f, g), c) = 0 → c ≠ 0 → η ≤ ‖Y (1, c)‖ ∧ (Y (1, c) * conj c).re < 0 ∧
        (δ < ‖c‖ → g = 0) ∧ (‖c‖ ≤ δ → (g * conj (Y (1, c))).re ≤ 0) := by
  obtain ⟨s, hs, hs0, hs1, hs2, hs3⟩ : ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧ (∀ x ≤ 0, s x = 0) ∧
      (∀ x ≥ 1, s x = 1) ∧ (∀ x, 0 ≤ s x) ∧ ∀ x, s x ≤ 1 :=
    ⟨Real.smoothTransition, Real.smoothTransition.contDiff, fun x =>
      Real.smoothTransition.zero_of_nonpos, fun x => Real.smoothTransition.one_of_one_le,
      Real.smoothTransition.nonneg, Real.smoothTransition.le_one⟩
  have hre (a b : ℝ) (x y z : ℂ) : ((a • x + b • y) * conj z).re =
      a * (x * conj z).re + b * (y * conj z).re := by
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, add_re, smul_re, smul_re, smul_eq_mul, smul_eq_mul]
  have hn (z : ℂ) : (z * conj z).re = ‖z‖ ^ 2 := by rw [mul_conj', ← ofReal_pow, ofReal_re]
  let A := (R ^ 2 - η ^ 2) * δ ^ 2 / (4 * η ^ 2)
  have hR : 0 < R := hη.trans hηR
  have hA0 : 0 < R ^ 2 - η ^ 2 := by nlinarith
  have hA : 0 < A := by positivity
  let p (c : ℂ) : ℝ := R / √(A + ‖c‖ ^ 2)
  have hp (c : ℂ) : 0 < p c := by positivity
  have hps : ContDiff ℝ ∞ p := contDiff_const.div
    ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun c => by positivity) fun c => by positivity
  let u (c : ℂ) : ℝ := 16 / δ ^ 2 * ‖c‖ ^ 2
  have hu : ContDiff ℝ ∞ u := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hu0 (c : ℂ) : u c = (4 * ‖c‖ / δ) ^ 2 := by
    simp only [u]
    ring
  have hu1 {r : ℝ} (hr : 0 ≤ r) {c : ℂ} (hc : r * δ / 4 ≤ ‖c‖) : r ^ 2 ≤ u c := by
    rw [hu0]
    refine pow_le_pow_left₀ hr ((le_div_iff₀ hδ).2 (by linarith)) 2
  have hu2 {r : ℝ} {c : ℂ} (hc : ‖c‖ ≤ r * δ / 4) : u c ≤ r ^ 2 := by
    rw [hu0]
    refine pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hδ).2 (by linarith)) 2
  let E (c : ℂ) : ℂ := exp ((π * s (u c - 1)) • I) * c
  have hE : ContDiff ℝ ∞ E := by
    have h1 : ContDiff ℝ ∞ fun c => π * s (u c - 1) :=
      contDiff_const.mul (hs.comp (hu.sub contDiff_const))
    exact (h1.smul contDiff_const).cexp.mul contDiff_id
  let χ (l : ℝ) (c : ℂ) : ℝ := s (3 * l - 2) * s (5 - u c)
  let F (q : ℝ × (ℂ × ℂ) × ℂ) : ℂ := (1 - χ q.1 q.2.2) • ((1 - s (3 * q.1)) • q.2.1.1 +
    s (3 * q.1) • q.2.1.2) + χ q.1 q.2.2 • E q.2.2
  let Y (q : ℝ × ℂ) : ℂ := -((s (3 * q.1 - 1) * p q.2) • q.2)
  refine ⟨F, Y, ?_, ?_, fun l c => ?_, fun f g c => ?_, fun l f g c hc hF hg => ?_,
    fun f g c hc => ?_, fun f g c hF hc => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℂ) × ℂ => χ q.1 q.2.2 :=
      (hs.comp (by fun_prop)).mul (hs.comp (contDiff_const.sub (hu.comp (by fun_prop))))
    have h2 : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℂ) × ℂ => s (3 * q.1) := hs.comp (by fun_prop)
    exact ((contDiff_const.sub h1).smul (((contDiff_const.sub h2).smul (by fun_prop)).add
      (h2.smul (by fun_prop)))).add (h1.smul (hE.comp (by fun_prop)))
  · exact (((hs.comp (by fun_prop)).mul (hps.comp contDiff_snd)).smul contDiff_snd).neg
  · have h1 : p c * ‖c‖ ≤ R := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by linarith)) hR.le
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (mul_nonneg (hs2 _) (hp c).le), mul_assoc]
    exact (mul_le_of_le_one_left (by have := hp c; positivity) (hs3 _)).trans h1
  · simp [F, χ, hs0]
  · have h1 : χ l c = 0 := by
      have h2 := hu1 (r := 4) (by norm_num) (c := c) (by linarith)
      simp only [χ, hs0 (5 - u c) (by linarith), mul_zero]
    simp only [F, h1, sub_zero, one_smul, zero_smul, add_zero] at hF
    have h2 : s (3 * l) < 1 := (hs3 _).lt_of_ne fun h => hg (by simpa [h] using hF)
    refine ⟨?_, ?_⟩
    · have h3 : 3 * l < 1 := not_le.1 fun h => h2.ne (hs1 _ h)
      simp only [Y, hs0 (3 * l - 1) (by linarith), zero_mul, zero_smul, neg_zero]
    · have h3 : (1 - s (3 * l)) * (f * conj g).re = -(s (3 * l) * ‖g‖ ^ 2) := by
        have h4 := congrArg (fun x => (x * conj g).re) hF
        simp only [hre, hn, zero_mul, zero_re] at h4
        linarith
      refine nonpos_of_mul_nonpos_right (h3.trans_le ?_) (sub_pos.2 h2)
      have := hs2 (3 * l)
      simp only [Left.neg_nonpos_iff]
      positivity
  · have h1 := hu2 (r := 1) (c := c) (by linarith)
    simp [F, χ, E, hs1 (5 - u c) (by linarith), hs0 (u c - 1) (by linarith),
      hs1 (3 - 2) (by norm_num)]
  · have h0 : F (1, (f, g), c) = (1 - s (5 - u c)) • g + s (5 - u c) • E c := by
      simp [F, χ, hs1 (3 - 2) (by norm_num), hs1 3 (by norm_num)]
    have h1 : Y (1, c) = -(p c • c) := by simp [Y, hs1 (3 - 1) (by norm_num)]
    have hc0 := norm_pos_iff.2 hc
    have h2 : δ / 2 ≤ ‖c‖ := by
      by_contra! h2
      have h3 := hu2 (r := 2) (c := c) (by linarith)
      rw [h0, hs1 (5 - u c) (by linarith), sub_self, zero_smul, zero_add, one_smul] at hF
      exact hc ((mul_eq_zero.1 hF).resolve_left (exp_ne_zero _))
    have h3 := hu1 (r := 2) (by norm_num) (c := c) (by linarith)
    have h4 : E c = -c := by
      have h5 : exp ((π * s (u c - 1)) • I) = -1 := by
        rw [hs1 (u c - 1) (by linarith), mul_one, real_smul, exp_pi_mul_I]
      simp only [E, h5, neg_one_mul]
    rw [h0, h4] at hF
    have h5 (x : ℂ) : (x * conj (Y (1, c))).re = -(p c * (x * conj c).re) := by
      rw [h1, real_smul, map_neg, map_mul, conj_ofReal, mul_neg, neg_re, mul_left_comm,
        re_ofReal_mul]
    refine ⟨?_, ?_, fun h => ?_, fun _ => ?_⟩
    · rw [h1, norm_neg, norm_smul, Real.norm_of_nonneg (hp c).le, div_mul_eq_mul_div,
        le_div_iff₀ (by positivity)]
      refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
      have h6 : η ^ 2 * A = (R ^ 2 - η ^ 2) * (δ / 2) ^ 2 := by
        simp only [A]
        field_simp
        norm_num
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_add, h6, mul_pow]
      have h7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 2) hA0.le
      linarith
    · rw [h1, neg_mul, neg_re, smul_mul_assoc, smul_re, hn, smul_eq_mul]
      have := hp c
      exact neg_neg_of_pos (by positivity)
    · have h6 := hu1 (r := 4) (by norm_num) (c := c) (by linarith)
      simpa [hs0 (5 - u c) (by linarith)] using hF
    · have h6 : s (5 - u c) < 1 := (hs3 _).lt_of_ne fun h => hc (by simpa [h] using hF)
      have h7 := congrArg (fun x => (x * conj c).re) hF
      simp only [smul_neg, ← neg_smul, hre, hn, zero_mul, zero_re] at h7
      rw [h5, Left.neg_nonpos_iff]
      have := hs2 (5 - u c)
      have h8 : 0 ≤ s (5 - u c) * ‖c‖ ^ 2 := by positivity
      exact mul_nonneg (hp c).le (nonneg_of_mul_nonneg_right (a := 1 - s (5 - u c)) (by linarith)
        (sub_pos.2 h6))

variable {N : CountedDatum} {s t : N.CriticalClass} {b : (ℝ × N.Slice → PairSpace) → ℝ}
  (hb : N.spinc.theory.IsCondition fun _ : Unit => b)

include hb

/-- **From a section to clocks.** -/
theorem clockEntries_eq_of_family {f c : (ℝ × N.Slice → PairSpace) → ℂ}
    {h : ℂ → (ℝ × N.Slice → PairSpace) → ℂ} (hf : N.spinc.theory.IsCondition fun _ : Unit => f)
    (hc : N.spinc.theory.IsCondition fun _ : Unit => c) (hh : N.spinc.theory.IsCondition h)
    (hN : ∀ {a c k l z}, ReflTransGen N.IsLower (s, 2) (a, k + l) →
      ReflTransGen N.IsLower (c, l) (t, 0) → N.IsTrajectoryOfIndex a c k z →
        b (N.pathEquiv (0, z)) ≤ 0 → 2 ≤ k) {R η δ β : ℝ}
    (hη : 0 < η) (hηR : η < R) (hδ : 0 < δ) (hβ : 0 < β)
    (hfh : ∀ {z}, N.IsTrajectoryOfIndex s t 2 z → b (N.pathEquiv (0, z)) = 0 →
      0 < (f (N.pathEquiv (0, z)) * conj (h 0 (N.pathEquiv (0, z)))).re)
    (hhc : ∀ {z}, N.IsTrajectoryOfIndex s t 2 z → b (N.pathEquiv (0, z)) ≤ 0 → ∀ x, ‖x‖ ≤ R →
      h x (N.pathEquiv (0, z)) = 0 → b (N.pathEquiv (0, z)) < 0 ∧
        (η ≤ ‖x‖ → 0 < (x * conj (c (N.pathEquiv (0, z)))).re))
    (hcδ : ∀ {z}, N.IsTrajectoryOfIndex s t 2 z → b (N.pathEquiv (0, z)) ≤ 0 →
      ‖c (N.pathEquiv (0, z))‖ ≤ δ → b (N.pathEquiv (0, z)) ≤ -β ∧ ∀ x, η ≤ ‖x‖ → ‖x‖ ≤ R →
        0 < (h x (N.pathEquiv (0, z)) * conj x).re)
    (hr : ∀ {z}, N.IsTrajectoryOfIndex s t 2 z → b (N.pathEquiv (0, z)) < 0 →
      (f (N.pathEquiv (0, z)) = 0 →
        ((N.family Unit).problem fun _ => f).IsRegular ((), N.pathEquiv (0, z))) ∧
      (c (N.pathEquiv (0, z)) = 0 →
        ((N.family Unit).problem fun _ => c).IsRegular ((), N.pathEquiv (0, z)))) :
    N.clockEntries f b s t = N.clockEntries c b s t := by
  obtain ⟨F, Y, hF, hY, hYR, hF0, hFb, hF1, hF1'⟩ := exists_clockPath hη hηR hδ
  have h2 : ((finrank ℝ ℂ : ℕ) : ℤ) = 2 := by rw [Complex.finrank_real_complex]; rfl
  let G (l : ℝ) (v : ℝ × N.Slice → PairSpace) : ℂ := F (l, (f v, h (Y (l, c v)) v), c v)
  have hc' : N.spinc.theory.IsCondition fun _ : ℝ => c :=
    hc.precomp (f := fun _ => ()) contDiff_const
  have hG : N.spinc.theory.IsCondition G :=
    (((hf.precomp (f := fun _ : ℝ => ()) contDiff_const).prodMk
      (hh.subst (hc'.comp hY))).prodMk hc').comp hF
  have h3 {z} (hz : N.IsTrajectoryOfIndex s t 2 z) (hzb : b (N.pathEquiv (0, z)) < 0)
      (h0 : G 1 (N.pathEquiv (0, z)) = 0) : c (N.pathEquiv (0, z)) = 0 := by
    by_contra h3
    obtain ⟨k1, k2, k3, k4⟩ := hF1' _ _ _ h0 h3
    rcases le_or_gt ‖c (N.pathEquiv (0, z))‖ δ with h4 | h4
    · exact (k4 h4).not_gt ((hcδ hz hzb.le h4).2 _ k1 (hYR _ _))
    · exact k2.not_gt ((hhc hz hzb.le _ (hYR _ _) (k3 h4)).2 k1)
  have h4 (v : ℝ × N.Slice → PairSpace) (hv : ‖c v‖ < δ / 4) : G 1 v = c v := hF1 _ _ _ hv
  have h6 : G 0 = f := funext fun v => hF0 _ _ _
  have h5 := clockEntries_eq_of_ne_zero hb (s := s) (t := t)
    (fun h k hz hzb => h2.trans_le (hN (h2 ▸ h) k hz hzb)) hG (fun l _ {z} hz hzb h0 => ?_)
    (fun l hl {z} hz hzb h0 => ?_)
  · rw [← h6, h5]
    exact clockEntries_congr hb (hG.precomp (f := fun _ => 1) contDiff_const) hc (by positivity) h4
      fun hz => h3 (h2 ▸ hz)
  · have hz' := h2 ▸ hz
    have h5 : δ < ‖c (N.pathEquiv (0, z))‖ := by
      by_contra! h5
      linarith [(hcδ hz' hzb.le h5).1]
    by_cases h6 : h (Y (l, c (N.pathEquiv (0, z)))) (N.pathEquiv (0, z)) = 0
    · exact (hhc hz' hzb.le _ (hYR _ _) h6).1.ne hzb
    · obtain ⟨h7, h8⟩ := hFb l _ _ _ h5 h0 h6
      rw [h7] at h8
      exact h8.not_gt (hfh hz' hzb)
  · have hz' := h2 ▸ hz
    rcases hl with rfl | rfl
    · rw [h6] at h0 ⊢
      exact (hr hz' hzb).1 h0
    · have h7 := h3 hz' hzb h0
      exact (isRegular_iff_of_eq (h := G 1) (z := ((), N.pathEquiv (0, z))) hc
        (by positivity : 0 < δ / 4) h4 (hz.isField N.isRegular) h7).1.2 ((hr hz' hzb).2 h7)

end FurtherProofs.MonopoleKnot.CountedDatum
