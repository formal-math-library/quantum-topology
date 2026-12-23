/-
The level -1 on the double of a map to the circle is linked next to the seams.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Double.Connected
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Lines
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.SheetCopy

/-!
# Levels next to the seams

Let `F` be the angle of the double and `G` a map that next to the two seams `F = i` and `F = -i` is
a crossing map times a large odd power of `F`.  Next to `i` there is an angle `F₀` whose power is
`-1`.  There the level `-1` of `G` is `{g' = 1}`, and at `-F₀` it is the circle `{g = -1}`.  The
lines through `F = 1` arrive at the one forwards and at the other backwards.

## Main results

* `FurtherProofs.PropertyP.exists_isLinked_double`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

/-- Next to a quarter of a turn there is, for large `k`, an angle whose power of order `2k + 1` is
half a turn. -/
private theorem exists_half_turn {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℕ, ∀ k ≥ K, ∃ θ : ℝ,
    |θ - Real.pi / 2| ≤ δ ∧ exp (θ * I) ^ (2 * k + 1) = -1 := by
  refine ⟨⌈Real.pi / δ⌉₊, fun k hk => ?_⟩
  have hk1 : Real.pi ≤ k * δ := by
    rw [← div_le_iff₀ hδ]
    exact (Nat.le_ceil _).trans (Nat.cast_le.2 hk)
  -- the odd one of `k` and `k + 1`
  obtain ⟨m, hm, hmk⟩ : ∃ m : ℕ, Odd m ∧ |(2 * m : ℝ) - (2 * k + 1)| = 1 := by
    rcases Nat.even_or_odd k with h | h
    · exact ⟨k + 1, h.add_one, by push_cast; rw [show (2 * (k + 1) - (2 * k + 1) : ℝ) = 1 by ring,
        abs_one]⟩
    · exact ⟨k, h, by rw [show (2 * k - (2 * k + 1) : ℝ) = -1 by ring, abs_neg, abs_one]⟩
  have hn : (0 : ℝ) < 2 * k + 1 := by positivity
  refine ⟨Real.pi * m / (2 * k + 1), ?_, ?_⟩
  · have h1 : Real.pi * m / (2 * k + 1) - Real.pi / 2 =
        Real.pi / (2 * (2 * k + 1)) * (2 * m - (2 * k + 1)) := by
      field_simp
    rw [h1, abs_mul, hmk, mul_one, abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
    nlinarith
  · rw [← exp_nat_mul]
    have h1 : ((2 * k + 1 : ℕ) : ℂ) * ((Real.pi * m / (2 * k + 1) : ℝ) * I) =
        m * (Real.pi * I) := by
      have h2 : (2 * k + 1 : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      push_cast
      field_simp
    rw [h1, exp_nat_mul, exp_pi_mul_I, hm.neg_one_pow]

/-- Along a line from `F = 1` on which `-F²` has the sign of a turn of `E` and then its value, `F`
turns half as fast. -/
private theorem angle_line {F E : ℝ → ℂ} (hF : Continuous F) (h0 : F 0 = 1) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hE : ∀ s ∈ Ico 0 (3 * Real.pi / 2), E s = -exp (σ * s * I))
    (hre : ∀ s, 0 ≤ (E s).re → E s = -F s ^ 2)
    (him : ∀ s, ∃ r > 0, (E s).im = r * (-F s ^ 2).im) {t : ℝ}
    (ht : t ∈ Ico (Real.pi / 2) (3 * Real.pi / 2)) : F t = exp (σ * t / 2 * I) := by
  have hp := Real.pi_pos
  have hexp : ∀ s : ℝ, exp (-(σ * s / 2 * I)) ^ 2 * exp (σ * s * I) = 1 := fun s => by
    rw [← exp_nat_mul, ← exp_add, ← exp_zero]
    congr 1
    push_cast
    ring
  have hsq : ∀ s ∈ Ico (Real.pi / 2) (3 * Real.pi / 2), (F s * exp (-(σ * s / 2 * I))) ^ 2 = 1 :=
    fun s hs => by
    have h1 := hE s ⟨by linarith [hs.1], hs.2⟩
    have h2 := hre s (by
      rw [h1, neg_re, ← ofReal_mul, exp_ofReal_mul_I_re, neg_nonneg,
        show Real.cos (σ * s) = Real.cos s by rcases hσ with rfl | rfl <;> simp]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hs.1 (by linarith [hs.2]))
    rw [h1, neg_inj] at h2
    rw [mul_pow, ← h2, mul_comm, hexp]
  -- the cosine of the difference does not vanish
  have hne : ∀ s ∈ Icc 0 t, (F s * exp (-(σ * s / 2 * I))).re ≠ 0 := fun s hs h => by
    obtain ⟨y, hy⟩ : ∃ y : ℝ, F s * exp (-(σ * s / 2 * I)) = y * I :=
      ⟨(F s * exp (-(σ * s / 2 * I))).im, Complex.ext (by rw [h, re_ofReal_mul, I_re, mul_zero])
        (by rw [im_ofReal_mul, I_im, mul_one])⟩
    rcases lt_or_ge s (Real.pi / 2) with h1 | h1
    · have h2 : -F s ^ 2 = (y ^ 2 : ℝ) * exp (σ * s * I) := by
        have h3 : F s ^ 2 = (F s * exp (-(σ * s / 2 * I))) ^ 2 * exp (σ * s * I) := by
          rw [mul_pow, mul_assoc, hexp, mul_one]
        rw [h3, hy, mul_pow, I_sq]
        push_cast
        ring
      obtain ⟨r, hr, h4⟩ := him s
      rw [h2, hE s ⟨hs.1, by linarith⟩, neg_im, im_ofReal_mul, ← ofReal_mul,
        exp_ofReal_mul_I_im] at h4
      have h5 : Real.sin (σ * s) = 0 := by
        have h6 : Real.sin (σ * s) * (1 + r * y ^ 2) = 0 := by linarith
        exact (mul_eq_zero.1 h6).resolve_right (by positivity)
      have h6 : Real.sin s = 0 := by rcases hσ with rfl | rfl <;> simpa using h5
      have h7 : s = 0 := hs.1.antisymm' (not_lt.1 fun h7 =>
        (Real.sin_pos_of_pos_of_lt_pi h7 (by linarith)).ne' h6)
      rw [h7, h0] at h
      simp at h
    · have h2 := hsq s ⟨h1, hs.2.trans_lt ht.2⟩
      rw [hy, mul_pow, I_sq] at h2
      have h3 : y ^ 2 * -1 = 1 := by exact_mod_cast h2
      nlinarith [sq_nonneg y]
  have hpos : 0 < (F t * exp (-(σ * t / 2 * I))).re := by
    by_contra! h
    have hc : Continuous fun s : ℝ => (F s * exp (-(σ * s / 2 * I))).re := by fun_prop
    obtain ⟨s, hs, h1⟩ := intermediate_value_Icc' (by linarith [ht.1] : 0 ≤ t) hc.continuousOn
      (⟨h, by simp [h0]⟩ : (0 : ℝ) ∈ Icc _ _)
    exact hne s hs h1
  have h1 : F t * exp (-(σ * t / 2 * I)) = 1 :=
    (sq_eq_one_iff.1 (hsq t ht)).resolve_right fun h => by
      rw [h] at hpos
      norm_num at hpos
  rw [exp_neg, ← div_eq_mul_inv, div_eq_one_iff_eq (exp_ne_zero _)] at h1
  exact h1

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h : N → ℝ} {E Φ : N → ℂ} {r ρ : ℝ} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {J : S × ℝ → N}

omit [IsManifold (𝓡 3) ∞ N] in
/-- Next to the seams the fibres of the angle of the double are parametrised by the collar. -/
private theorem exists_seamMap (H : IsFold 3 E r) (hJ : IsCollar E J ρ) {A : Set ℝ}
    (hA : ∀ φ ∈ A, Real.pi - ρ < r * Real.sin φ ∧ 0 < Real.sin φ) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) : ∃ q : S × A → H.Double, Continuous q ∧
      (∀ s φ, H.proj (q (s, φ)) = J (s, σ * (r * Real.sin φ - Real.pi)) ∧
        H.angle (q (s, φ)) = σ * exp ((φ : ℝ) * I)) ∧
      ∀ y (φ : A), H.angle y = σ * exp ((φ : ℝ) * I) → ∃ s, q (s, φ) = y := by
  have hr0 := H.mem_Ioo.1
  have hlt : ∀ φ : A, r * Real.sin φ < Real.pi := fun φ => by
    nlinarith [H.mem_Ioo.2, Real.sin_le_one (φ : ℝ)]
  have habs : ∀ φ : A, |σ * (r * Real.sin φ - Real.pi)| = Real.pi - r * Real.sin φ := fun φ => by
    have h1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    rw [abs_mul, h1, one_mul, abs_of_neg (sub_neg.2 (hlt φ)), neg_sub]
  have hexp : ∀ φ : A, exp ((σ * (r * Real.sin φ - Real.pi) : ℝ) * I) =
      -exp ((σ * (r * Real.sin φ) : ℝ) * I) := fun φ => by
    have h1 : exp (σ * Real.pi * I) = -1 := by rcases hσ with rfl | rfl <;> simp
    rw [show ((σ * (r * Real.sin φ - Real.pi) : ℝ) * I : ℂ) =
      (σ * (r * Real.sin φ) : ℝ) * I - σ * Real.pi * I by push_cast; ring, exp_sub, h1, div_neg,
      div_one]
  have harg : ∀ s (φ : A),
      arg (-E (J (s, σ * (r * Real.sin φ - Real.pi)))) = σ * (r * Real.sin φ) := fun s φ => by
    rw [hJ.apply_eq s _ (abs_lt.1 ((habs φ).trans_lt (by linarith [(hA φ φ.2).1]))), hexp,
      IsFold.arg_neg_neg_exp]
    rw [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> simp, one_mul,
      abs_of_pos (mul_pos hr0 (hA φ φ.2).2)]
    exact hlt φ
  refine ⟨fun p => H.pointOf (J (p.1, σ * (r * Real.sin p.2 - Real.pi))) (σ * (r * Real.cos p.2))
    (by
      rw [harg]
      have h1 : σ ^ 2 = 1 := sq_eq_one_iff.2 hσ
      linear_combination (r ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2)) * h1 +
        r ^ 2 * Real.sin_sq_add_cos_sq p.2), ?_, fun s φ => ⟨rfl, ?_⟩, fun y φ hy => ?_⟩
  · exact H.regularZero.isClosedEmbedding_incl.isInducing.continuous_iff.2
      ((hJ.contMDiff.continuous.comp (by fun_prop)).prodMk (by fun_prop))
  · refine Complex.ext ?_ ?_
    · show σ * (r * Real.cos φ) / r = _
      rw [re_ofReal_mul, exp_ofReal_mul_I_re, mul_left_comm, mul_div_cancel_left₀ _ hr0.ne']
    · show arg (-E (J (s, _))) / r = _
      rw [harg, im_ofReal_mul, exp_ofReal_mul_I_im, mul_left_comm, mul_div_cancel_left₀ _ hr0.ne']
  · have h1 : arg (E (H.proj y)) = σ * (r * Real.sin φ - Real.pi) := by
      have h2 : (r : ℂ) * (H.angle y).im = (σ * (r * Real.sin φ) : ℝ) := by
        rw [hy, im_ofReal_mul, exp_ofReal_mul_I_im, ← ofReal_mul, mul_left_comm]
      rw [H.apply_proj, h2, ← hexp, ← neg_neg (exp _), IsFold.arg_neg_neg_exp]
      rw [habs]
      linarith [mul_pos hr0 (hA φ φ.2).2]
    obtain ⟨s, hs⟩ := hJ.exists_eq (H.proj y) (by rw [h1, habs]; linarith [(hA φ φ.2).1])
    rw [h1] at hs
    refine ⟨s, H.regularZero.ext_double hs ?_⟩
    have h2 := congrArg re hy
    rw [re_ofReal_mul, exp_ofReal_mul_I_re] at h2
    show σ * (r * Real.cos φ) = H.height y
    rw [mul_left_comm, ← h2]
    exact mul_div_cancel₀ _ hr0.ne'

omit [IsManifold (𝓡 3) ∞ N] in
/-- The level `-1` next to one seam is connected. -/
private theorem isPreconnected_seamLevel (H : IsFold 3 E r) (hJ : IsCollar E J ρ)
    (hEh : ∀ x, 0 ≤ h x → (E x).re < 0) {E₁ : H.Double → ℂ} (hE₁ : Continuous E₁)
    (hE₁1 : ∀ y, ‖E₁ y‖ = 1) (hE₁0 : ∀ y, 0 ≤ (E₁ y).re → E₁ y = -H.angle y ^ 2)
    (hE₁i : ∀ y, E₁ y = -1 ↔ -H.angle y ^ 2 = -1)
    (hE₁s : ∀ y, ∃ r > 0, (E₁ y).im = r * (-H.angle y ^ 2).im) {δ θ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < Real.pi / 4) (hδ : ∀ φ, |φ - Real.pi / 2| ≤ δ →
      Real.pi - ρ < r * Real.sin φ ∧ Real.pi / 2 < r * Real.sin φ) (hθ : |θ - Real.pi / 2| ≤ δ)
    {k : ℕ} (hθk : exp (θ * I) ^ (2 * k + 1) = -1) {G : H.Double → ℂ} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {γ : S → ℂ} (hγ : IsPreconnected {s | γ s = σ})
    (hGγ : ∀ y s, H.proj y = J (s, σ * (r * Real.sin θ - Real.pi)) →
      G y = γ s * H.angle y ^ (2 * k + 1)) :
    IsPreconnected {y | h (H.proj y) < 0 ∧ E₁ y = -exp ((2 * θ : ℝ) * I) ∧ G y = -1 ∧
      H.angle y = σ * exp (θ * I)} := by
  have hp := Real.pi_pos
  have hr0 := H.mem_Ioo.1
  have hθ1 := abs_le.1 hθ
  obtain ⟨q, hq, hqv, hqs⟩ := exists_seamMap H hJ
    (A := Icc (Real.pi / 2 - δ) (Real.pi / 2 + δ)) (fun φ hφ => by
      have h1 := hδ φ (abs_le.2 ⟨by linarith [hφ.1], by linarith [hφ.2]⟩)
      exact ⟨h1.1, pos_of_mul_pos_right (by linarith) hr0.le⟩) hσ
  have hσ2 : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast sq_eq_one_iff.2 hσ
  have hsq : ∀ s φ, -H.angle (q (s, φ)) ^ 2 = -exp ((2 * φ : ℝ) * I) := fun s φ => by
    rw [(hqv s φ).2, mul_pow, hσ2, one_mul, ← exp_nat_mul]
    push_cast
    ring_nf
  have hcos : ∀ φ : Icc (Real.pi / 2 - δ) (Real.pi / 2 + δ), Real.cos (2 * φ) < 0 := fun φ =>
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [φ.2.1]) (by linarith [φ.2.2])
  -- there the map to the circle is the square of the angle, as it is at the seam
  have hval : ∀ s φ, E₁ (q (s, φ)) = -exp ((2 * φ : ℝ) * I) := fun s φ => by
    suffices h1 : 0 ≤ (E₁ (q (s, φ))).re by rw [hE₁0 _ h1, hsq]
    by_contra! h1
    have : PreconnectedSpace (Icc (Real.pi / 2 - δ) (Real.pi / 2 + δ)) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
    obtain ⟨φ', h2⟩ := mem_range_of_exists_le_of_exists_ge (c := 0)
      (f := fun φ => (E₁ (q (s, φ))).re) (by fun_prop) ⟨φ, h1.le⟩
      ⟨⟨Real.pi / 2, by linarith, by linarith⟩, by
        have h2 := hsq s ⟨Real.pi / 2, by linarith, by linarith⟩
        rw [mul_div_cancel₀ _ two_ne_zero, exp_pi_mul_I, neg_neg] at h2
        obtain ⟨t, -, h3⟩ := hE₁s (q (s, ⟨Real.pi / 2, by linarith, by linarith⟩))
        rw [h2, one_im, mul_zero] at h3
        by_contra! h4
        have h5 := (abs_re_eq_norm.2 h3).trans (hE₁1 _)
        rw [abs_of_neg h4] at h5
        have h6 := (hE₁i _).1 (Complex.ext (by rw [neg_re, one_re]; linarith) (by simp [h3]))
        rw [h2] at h6
        norm_num at h6⟩
    have h3 := congrArg re (hE₁0 _ h2.ge)
    rw [hsq, neg_re, exp_ofReal_mul_I_re] at h3
    linarith [hcos φ']
  let T : Icc (Real.pi / 2 - δ) (Real.pi / 2 + δ) := ⟨θ, by linarith, by linarith⟩
  have hqT : ∀ s, H.proj (q (s, T)) = J (s, σ * (r * Real.sin θ - Real.pi)) ∧
    H.angle (q (s, T)) = σ * exp (θ * I) := fun s => hqv s T
  have hGq : ∀ s, G (q (s, T)) = -(γ s * σ) := fun s => by
    rw [hGγ _ s (hqT s).1, (hqT s).2, mul_pow, hθk, pow_succ, pow_mul, hσ2]
    ring
  convert hγ.image (fun s => q (s, T)) (hq.comp (by fun_prop)).continuousOn using 1
  ext y
  constructor
  · rintro ⟨-, -, h1, h2⟩
    obtain ⟨s, rfl⟩ := hqs y T h2
    refine ⟨s, ?_, rfl⟩
    rw [hGq] at h1
    show γ s = σ
    linear_combination (-σ) * h1 - γ s * hσ2
  · rintro ⟨s, hs : γ s = σ, rfl⟩
    refine ⟨not_le.1 fun h1 => (hEh _ h1).not_ge ?_, hval s T, ?_, (hqT s).2⟩
    · have h2 : (r : ℂ) * (H.angle (q (s, T))).im = (σ * (r * Real.sin θ) : ℝ) := by
        rw [(hqT s).2, im_ofReal_mul, exp_ofReal_mul_I_im, ← ofReal_mul, mul_left_comm]
      rw [H.apply_proj, h2, neg_re, exp_ofReal_mul_I_re, neg_nonneg,
        show Real.cos (σ * (r * Real.sin θ)) = Real.cos (r * Real.sin θ) by
          rcases hσ with rfl | rfl <;> simp]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (hδ θ hθ).2.le
        (by nlinarith [H.mem_Ioo.2, Real.sin_le_one θ])
    · rw [hGq, hs, ← sq, hσ2]

omit [IsManifold (𝓡 3) ∞ N] in
/-- Each of the two copies of the level `-1` is connected and has a closed curve on which the new
map has the degree of the old one. -/
private theorem exists_copyCurve (H : IsFold 3 E r) (hA : IsPreconnected {x | h x < 0 ∧ E x = -1})
    {c : ℝ → N} {n : ℤ} (hc : IsClosedCurve {x | h x < 0 ∧ E x = -1} c) (hcn : HasDegree Φ c n)
    {G : H.Double → ℂ} {α : H.Double → ℝ} (hα : Continuous α)
    (hG : ∀ y, h (H.proj y) < 0 → H.angle y ^ 2 = 1 →
      G y = Φ (H.proj y) * H.angle y * exp (α y * I)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsPreconnected {y | h (H.proj y) < 0 ∧ H.angle y = σ} ∧
      ∃ c', IsClosedCurve {y | h (H.proj y) < 0 ∧ H.angle y = σ} c' ∧ HasDegree G c' n := by
  have hr0 := H.mem_Ioo.1
  have hσ2 : σ ^ 2 = 1 := sq_eq_one_iff.2 hσ
  have hroot : ∀ x, E x = -1 → (σ * r) ^ 2 + arg (-E x) ^ 2 = r ^ 2 := fun x hx => by
    rw [hx, neg_neg, arg_one]
    linear_combination r ^ 2 * hσ2
  have hang : ∀ x (hx : E x = -1), H.angle (H.pointOf x (σ * r) (hroot x hx)) = σ := fun x hx =>
    Complex.ext (mul_div_cancel_right₀ _ hr0.ne') (by
      show arg (-E x) / r = _
      rw [hx, neg_neg, arg_one, zero_div, ofReal_im])
  let c' : ℝ → H.Double := fun t => H.pointOf (c t) (σ * r) (hroot _ (hc.mem t).2)
  have hc' : IsClosedCurve {y | h (H.proj y) < 0 ∧ H.angle y = σ} c' :=
    ⟨H.regularZero.isClosedEmbedding_incl.isInducing.continuous_iff.2
      (hc.continuous.prodMk continuous_const),
      fun t => H.regularZero.ext_double (hc.periodic t) rfl,
      fun t => ⟨(hc.mem t).1, hang _ (hc.mem t).2⟩⟩
  refine ⟨H.regularZero.isClosedEmbedding_incl.isInducing.isPreconnected_image.1 ?_, c', hc', ?_⟩
  · convert hA.image (fun x => (x, σ * r)) (by fun_prop) using 1
    ext ⟨x, t⟩
    constructor
    · rintro ⟨y, ⟨hy, hy1⟩, hxt⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hxt
      refine ⟨H.proj y, ⟨hy, ?_⟩, Prod.ext rfl ?_⟩
      · rw [H.apply_proj, hy1]
        simp
      · have h1 := congrArg re hy1
        exact ((div_eq_iff hr0.ne').1 h1).symm
    · rintro ⟨y, ⟨hy, hy1⟩, hxt⟩
      exact ⟨H.pointOf y (σ * r) (hroot y hy1), ⟨hy, hang y hy1⟩, hxt⟩
  · obtain ⟨θ, hθ, hθ1, hθ2⟩ := hcn
    have hc'c := hc'.continuous
    refine ⟨fun t => θ t + α (c' t) / (2 * Real.pi) + (1 - σ) / 4, by fun_prop, fun t => ?_,
      fun t => ?_⟩
    · beta_reduce
      rw [hθ1, hc'.periodic]
      ring
    · have h1 : exp (2 * Real.pi * ((1 - σ) / 4) * I) = σ := by
        rcases hσ with rfl | rfl
        · simp
        · rw [show (2 * Real.pi * ((1 - ((-1 : ℝ) : ℂ)) / 4) * I : ℂ) = Real.pi * I by
            push_cast; ring, exp_pi_mul_I]
          simp
      rw [hG _ (hc'.mem t).1 (by rw [(hc'.mem t).2]; exact_mod_cast hσ2), (hc'.mem t).2, ← h1,
        show H.proj (c' t) = c t from rfl, hθ2, ← exp_add, ← exp_add]
      congr 1
      have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      push_cast
      field_simp
      ring

/-- The lines through `F = 1` arrive at the angle half the time later. -/
private theorem angle_lines (H : IsFold 3 E r) {E₁ : H.Double → ℂ}
    (hE₁0 : ∀ y, 0 ≤ (E₁ y).re → E₁ y = -H.angle y ^ 2)
    (hE₁i : ∀ y, E₁ y = -1 ↔ -H.angle y ^ 2 = -1)
    (hE₁s : ∀ y, ∃ r > 0, (E₁ y).im = r * (-H.angle y ^ 2).im) {Θ : ℝ → H.Double → H.Double}
    (L : HasLines (h ∘ H.proj) E₁ Θ) {x : H.Double} (hx : h (H.proj x) < 0) (hx1 : H.angle x = 1)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {t : ℝ} (ht : t ∈ Ico (Real.pi / 2) (3 * Real.pi / 2)) :
    h (H.proj (Θ (σ * t) x)) < 0 ∧ E₁ (Θ (σ * t) x) = -exp (σ * t * I) ∧
      H.angle (Θ (σ * t) x) = exp (σ * t / 2 * I) := by
  have hp := Real.pi_pos
  have hx0 : E₁ x = -1 := (hE₁i x).2 (by rw [hx1, one_pow])
  have h1 : ∀ s, 0 < s → s < 3 * Real.pi / 2 →
      h (H.proj (Θ (σ * s) x)) < 0 ∧ E₁ (Θ (σ * s) x) = -exp (σ * s * I) := fun s hs hs1 => by
    rcases hσ with rfl | rfl
    · simpa using L.forward x hx.le 0 s le_rfl hs (by linarith) (by simp [hx0])
    · simpa using L.backward x hx.le 0 s le_rfl hs (by linarith) (by simp [hx0])
  have ht0 : 0 < t := by linarith [ht.1]
  have hΘ : Continuous fun s => Θ (σ * s) x :=
    L.continuous.comp ((continuous_const.mul continuous_id).prodMk continuous_const)
  refine ⟨(h1 t ht0 ht.2).1, (h1 t ht0 ht.2).2,
    angle_line (F := fun s => H.angle (Θ (σ * s) x)) (E := fun s => E₁ (Θ (σ * s) x))
      (H.contMDiff_angle.continuous.comp hΘ) (by simp [L.zero, hx1]) hσ (fun s hs => ?_)
      (fun s => hE₁0 _) (fun s => hE₁s _) ht⟩
  rcases hs.1.eq_or_lt with rfl | h2
  · simp [L.zero, hx0]
  · exact (h1 s h2 hs.2).2

/-- **The link.**  Let `G` be next to the seams a crossing map times a large odd power of the angle
of the double.  Then its level `-1` is linked by lines along which the square of the angle turns. -/
theorem exists_isLinked_double (H : IsFold 3 E r) (hr : Real.pi - ρ < r) (hr' : Real.pi ≤ √2 * r)
    (hJ : IsCollar E J ρ) (hEh : ∀ x, 0 ≤ h x → (E x).re < 0)
    (hA : IsPreconnected {x | h x < 0 ∧ E x = -1}) {c : ℝ → N} {n : ℤ}
    (hc : IsClosedCurve {x | h x < 0 ∧ E x = -1} c) (hn : n ≠ 0) (hcn : HasDegree Φ c n)
    {g g' b' : S → ℂ} (hg : IsCrossing g b') (hg' : IsCrossing g' b') {E₁ : H.Double → ℂ}
    (hE₁ : Continuous E₁) (hE₁1 : ∀ y, ‖E₁ y‖ = 1)
    (hE₁0 : ∀ y, 0 ≤ (E₁ y).re → E₁ y = -H.angle y ^ 2)
    (hE₁i : ∀ y, E₁ y = -1 ↔ -H.angle y ^ 2 = -1)
    (hE₁s : ∀ y, ∃ r > 0, (E₁ y).im = r * (-H.angle y ^ 2).im) {Θ : ℝ → H.Double → H.Double}
    (L : HasLines (h ∘ H.proj) E₁ Θ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ G : H.Double → ℂ,
      (∀ y s, ∀ t ∈ Ioo 0 ρ, H.proj y = J (s, t) → G y = g s * H.angle y ^ (2 * k + 1)) →
      (∀ y s, ∀ t ∈ Ioo (-ρ) 0, H.proj y = J (s, t) → G y = g' s * H.angle y ^ (2 * k + 1)) →
      (∃ α : H.Double → ℝ, Continuous α ∧ ∀ y, h (H.proj y) < 0 → H.angle y ^ 2 = 1 →
        G y = Φ (H.proj y) * H.angle y * exp (α y * I)) →
      ∃ v, IsLinked (h ∘ H.proj) E₁ G Θ v := by
  have hp := Real.pi_pos
  have hr0 := H.mem_Ioo.1
  -- a neighbourhood of the quarter of a turn
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ > 0, δ < Real.pi / 4 ∧ ∀ φ, |φ - Real.pi / 2| ≤ δ →
      Real.pi - ρ < r * Real.sin φ ∧ Real.pi / 2 < r * Real.sin φ := by
    have h1 : Real.pi / 2 < r := by
      nlinarith [Real.sq_sqrt (zero_le_two (α := ℝ)), Real.sqrt_nonneg 2]
    have h2 : ContinuousAt (fun φ => r * Real.sin φ) (Real.pi / 2) := by fun_prop
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1
      ((h2.eventually_const_lt (by simpa using hr)).and
        (h2.eventually_const_lt (by simpa using h1)))
    exact ⟨min (ε / 2) (Real.pi / 5), by positivity, (min_le_right _ _).trans_lt (by linarith),
      fun φ hφ => h3 ((hφ.trans (min_le_left _ _)).trans_lt (half_lt_self hε))⟩
  obtain ⟨K, hK⟩ := exists_half_turn hδ0
  refine ⟨K, fun k hk G hG hG' hα => ?_⟩
  obtain ⟨α, hα, hGα⟩ := hα
  obtain ⟨θ, hθ, hθk⟩ := hK k hk
  have hθ1 := abs_le.1 hθ
  have hsub : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ y, H.angle y = σ → E₁ y = -1 := fun σ hσ y hy => by
    rw [hE₁i, hy, neg_inj]
    exact_mod_cast sq_eq_one_iff.2 hσ
  obtain ⟨-, c₁, hc₁, hcn₁⟩ := exists_copyCurve H hA hc hcn hα hGα (Or.inl rfl)
  refine ⟨2 * θ, ⟨by linarith, by linarith⟩,
    ⟨_, _, isPreconnected_seamLevel H hJ hEh hE₁ hE₁1 hE₁0 hE₁i hE₁s hδ0 hδ1 hδ hθ hθk (Or.inl rfl)
        (γ := g') (by simpa using hg'.isConnected.isPreconnected) fun y s hy => hG' y s _ ?_ hy,
      isPreconnected_seamLevel H hJ hEh hE₁ hE₁1 hE₁0 hE₁i hE₁s hδ0 hδ1 hδ hθ hθk (Or.inr rfl)
        (γ := g) ?_ fun y s hy => hG y s _ ?_ hy, ?_,
      c₁, n, ⟨hc₁.continuous, hc₁.periodic, fun t => ⟨(hc₁.mem t).1, hsub 1 (Or.inl rfl) _
        (hc₁.mem t).2⟩⟩, hn, hcn₁, fun t => ⟨fun hG1 => ?_, fun hG1 => ?_⟩⟩, fun x hx hx1 => ?_⟩
  · have h1 := (hδ θ hθ).1
    exact ⟨by linarith, by nlinarith [H.mem_Ioo.2, Real.sin_le_one θ]⟩
  · obtain ⟨c₀, hc₀, -, hc₁, -⟩ := hg.exists_curve
    have h1 : {s | g s = ((-1 : ℝ) : ℂ)} = range c₀ := by simpa using hc₁.symm
    rw [h1]
    exact isPreconnected_range hc₀.continuous
  · have h1 := (hδ θ hθ).1
    exact ⟨by nlinarith [H.mem_Ioo.2, Real.sin_le_one θ], by linarith⟩
  · ext x
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h4 := hE₁0 x (by
        rw [h2, neg_re, exp_ofReal_mul_I_re, neg_nonneg]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith))
      have h5 : H.angle x ^ 2 = exp (θ * I) ^ 2 := by
        rw [← neg_inj, ← h4, h2, ← exp_nat_mul]
        push_cast
        ring_nf
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h5 with h6 | h6
      · exact Or.inl ⟨h1, h2, h3, by rw [h6, ofReal_one, one_mul]⟩
      · exact Or.inr ⟨h1, h2, h3, by rw [h6, ofReal_neg, ofReal_one, neg_one_mul]⟩
    · rintro (⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩)
      exacts [⟨h1, h2, h3⟩, ⟨h1, h2, h3⟩]
  · obtain ⟨h1, h2, h3⟩ := angle_lines H hE₁0 hE₁i hE₁s L (hc₁.mem t).1
      ((hc₁.mem t).2.trans ofReal_one) (Or.inl rfl) (t := 2 * θ) ⟨by linarith, by linarith⟩
    rw [one_mul] at h1 h2 h3
    refine ⟨h1, h2.trans (by simp), hG1, h3.trans ?_⟩
    push_cast
    ring_nf
  · obtain ⟨h1, h2, h3⟩ := angle_lines H hE₁0 hE₁i hE₁s L (hc₁.mem t).1
      ((hc₁.mem t).2.trans ofReal_one) (Or.inr rfl) (t := 2 * Real.pi - 2 * θ)
      ⟨by linarith, by linarith⟩
    rw [neg_one_mul, neg_sub] at h1 h2 h3
    refine ⟨h1, h2.trans ?_, hG1, h3.trans ?_⟩
    · rw [show (((-1 : ℝ) : ℂ) * ((2 * Real.pi - 2 * θ : ℝ) : ℂ) * I) =
        (2 * θ : ℝ) * I - 2 * Real.pi * I by push_cast; ring, exp_sub, exp_two_pi_mul_I, div_one]
    · rw [show (((-1 : ℝ) : ℂ) * ((2 * Real.pi - 2 * θ : ℝ) : ℂ) / 2 * I) =
        θ * I - Real.pi * I by push_cast; ring, exp_sub, exp_pi_mul_I, div_neg, div_one, ofReal_neg,
        ofReal_one, neg_one_mul]
  · have h1 : H.angle x ^ 2 = 1 := neg_inj.1 ((hE₁i x).1 hx1)
    obtain ⟨σ, hσ, hσx⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ H.angle x = σ := by
      rcases sq_eq_one_iff.1 h1 with h2 | h2
      exacts [⟨1, Or.inl rfl, by simpa using h2⟩, ⟨-1, Or.inr rfl, by simpa using h2⟩]
    obtain ⟨hpre, c', hc', hcn'⟩ := exists_copyCurve H hA hc hcn hα hGα hσ
    exact ⟨_, fun y hy => ⟨hy.1, hsub σ hσ y hy.2⟩, hpre, ⟨hx, hσx⟩, c', n, hc', hn, hcn'⟩

end FurtherProofs.PropertyP

end
