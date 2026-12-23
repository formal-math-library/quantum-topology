/-
Operators with one end in a coordinate that moves the point at infinity.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NearCaps
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.CappedPlane

/-!
# Bent coefficients

The coordinate `z / (1 + s * z)` moves the point at infinity to `1 / s`.  Where `s * z` is small
it is near `z` at the scale of the point.  So coefficients near an operator with one end are near it
in this coordinate, too.

## Main definition

* `KnotContact.Coefficients.bent T s`: the coefficients in the coordinate `z / (1 + s * z)`.

## Main result

* `KnotContact.EndOperator.IsCap.exists_isNearBy_bent`

Role: lemma.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

open ScaledHalfPlane (abs_scale_sub_le one_le_scale_cap scale)

/-- The coefficients in the coordinate `z / (1 + s * z)`. -/
def Coefficients.bent (T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)) (s : ℝ) :
    Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec) :=
  (fun x => T.1 (x / (1 + s * x)),
    fun z => ((starRingEnd ℂ) (1 + s * z) ^ 2)⁻¹ • T.2 (z / (1 + s * z)))

namespace EndOperator.IsCap

variable {C : EndOperator} {v : Vec} {η : ℝ}

/-- The coefficients change little when the point moves by little, at the scale. -/
private theorem exists_near_moved (h : C.IsCap v) (hη : 0 < η) : ∃ ε > 0,
    (∀ s u : ℝ, |u - s| ≤ ε * (|s| + 1) → ‖C.frame u - C.frame s‖ ≤ η ∧
      (|s| + 1) * ‖deriv C.frame u - deriv C.frame s‖ ≤ η) ∧
    ∀ z ∈ upperHalf, ∀ w ∈ upperHalf, ‖w - z‖ ≤ ε * (‖z‖ + 1) →
      (‖z‖ + 1) * ‖C.potential w - C.potential z‖ ≤ η := by
  obtain ⟨R₀, hR⟩ := h.exists_isStatic
  replace hR := hR.mono (le_max_left R₀ 1)
  set R := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have hF := h.isFramed.1
  have hB := h.isFramed.2.2.1.continuousOn
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.uniformContinuousOn_iff_le.1
    ((isCompact_closedBall (0 : ℝ) (4 * R)).uniformContinuousOn_of_continuous
      (hF.continuous.prodMk (hF.continuous_deriv (by simp))).continuousOn) (η / (2 * R + 1))
    (by positivity)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.uniformContinuousOn_iff_le.1
    (((isCompact_closedBall (0 : ℂ) (4 * R)).inter_left
      ScaledHalfPlane.isClosed_upperHalf).uniformContinuousOn_of_continuous
        (hB.mono inter_subset_left)) (η / (2 * R + 1)) (by positivity)
  obtain ⟨ε₀, hε₀, h3⟩ := hR.exists_norm_potential_sub_le hB (half_pos hη)
  obtain ⟨ε, hε, hε1, hε2, hε3, hε4⟩ : ∃ ε > 0, ε ≤ 1 / 4 ∧ 2 * ε ≤ ε₀ ∧
      ε * (2 * R + 1) ≤ δ₁ ∧ ε * (2 * R + 1) ≤ δ₂ := by
    refine ⟨min (1 / 4) (min (ε₀ / 2) (min δ₁ δ₂ / (2 * R + 1))), by positivity, min_le_left _ _,
      ?_, ?_, ?_⟩
    · linarith [(min_le_right (1 / 4) _).trans (min_le_left (ε₀ / 2) (min δ₁ δ₂ / (2 * R + 1)))]
    all_goals
      rw [← le_div_iff₀ (by positivity)]
      refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
      gcongr
    exacts [min_le_left _ _, min_le_right _ _]
  have hle {a b : ℝ} (ha : a ≤ 2 * R) (hb : b ≤ η / (2 * R + 1)) (hb0 : 0 ≤ b) :
      b ≤ η ∧ (a + 1) * b ≤ η := by
    rw [le_div_iff₀ (by positivity)] at hb
    constructor <;> nlinarith
  refine ⟨ε, hε, fun s u hus => ?_, fun z hz w hw hwz => ?_⟩
  · rcases le_or_gt |s| (2 * R) with hs | hs
    · have h4 := abs_sub_abs_le_abs_sub u s
      have h5 := h1 u (by rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; nlinarith) s
        (by rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; linarith)
        (by rw [Real.dist_eq]; nlinarith)
      rw [Prod.dist_eq, max_le_iff, dist_eq_norm, dist_eq_norm] at h5
      exact ⟨(hle hs h5.1 (norm_nonneg _)).1, (hle hs h5.2 (norm_nonneg _)).2⟩
    · have h4 := abs_sub_abs_le_abs_sub s u
      rw [abs_sub_comm] at h4
      have h5 : |u - s| ≤ 1 / 2 * |s| := by nlinarith
      rw [hR.frame_eq_of_abs_sub_lt (s := s) (u := u) (by linarith) (by linarith) (by linarith),
        hR.deriv_frame_eq_zero (s := u) (by linarith),
        hR.deriv_frame_eq_zero (s := s) (by linarith)]
      simp [hη.le]
  · rcases le_or_gt ‖z‖ (2 * R) with hs | hs
    · have h4 := norm_sub_norm_le w z
      have h5 := h2 w ⟨hw, by rw [mem_closedBall_zero_iff]; nlinarith⟩ z
        ⟨hz, by rw [mem_closedBall_zero_iff]; linarith⟩ (by rw [dist_eq_norm]; nlinarith)
      rw [dist_eq_norm] at h5
      exact (hle hs h5 (norm_nonneg _)).2
    · have h5 := h3 z hz w hw hs.le (by nlinarith)
      nlinarith [norm_nonneg (C.potential w - C.potential z)]

/-- The coefficients are bounded at the scale. -/
private theorem exists_norm_le (h : C.IsCap v) : ∃ A : ℝ,
    (∀ s : ℝ, scale {-Complex.I} s * ‖deriv C.frame s‖ ≤ A) ∧
      ∀ z ∈ upperHalf, (‖z‖ + 1) * ‖C.potential z‖ ≤ A := by
  obtain ⟨R, hR⟩ := h.exists_isStatic
  let Z : EndFamily C := .const C.toProblem ⟨h.isFramed.1, h.isFramed.2.1, h.isFramed.2.2.1, 0,
    fun _ _ => rfl, fun _ _ _ => rfl⟩ (fun j => j.elim0) ⟨0, fun j => j.elim0⟩
      h.isFramed.2.2.2.2.1
  obtain ⟨A, hA⟩ := Z.exists_isTameFrame hR isCompact_singleton
  obtain ⟨B, hB⟩ := Z.exists_norm_potential_le hR isCompact_singleton
  exact ⟨max A B, fun s => ((hA 0 rfl).norm_deriv_le s
    (notMem_neg_I (Complex.ofReal_im s).ge)).trans (le_max_left _ _),
    fun z hz => (hB 0 rfl z hz).trans (le_max_right _ _)⟩

end EndOperator.IsCap

/-- The bent coordinate where `s * z` is small. -/
theorem norm_bend {s ε : ℝ} {z : ℂ} (hε : ε ≤ 1 / 8) (h : |s| * ‖z‖ ≤ ε) :
    1 + s * z ≠ 0 ∧ ‖z / (1 + s * z) - z‖ ≤ 2 * ε * ‖z‖ ∧ ‖((1 + s * z) ^ 2)⁻¹‖ ≤ 4 ∧
      ‖((1 + s * z) ^ 2)⁻¹ - 1‖ ≤ 12 * ε := by
  set w : ℂ := 1 + s * z with hw
  have h0 : ‖w - 1‖ ≤ ε := by
    rwa [hw, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : 1 / 2 ≤ ‖w‖ := by
    have := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one, norm_sub_rev] at this
    linarith
  have h2 : ‖w‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
  have h3 : ‖(w ^ 2)⁻¹‖ ≤ 4 := by
    rw [norm_inv, norm_pow, ← inv_pow]
    nlinarith [inv_nonneg.2 (norm_nonneg w)]
  refine ⟨hw0, ?_, h3, ?_⟩
  · rw [show z / w - z = -(w - 1) * w⁻¹ * z by field_simp; ring, norm_mul, norm_mul, norm_neg,
      norm_inv, mul_comm 2]
    gcongr
    exact (norm_nonneg _).trans h0
  · rw [show (w ^ 2)⁻¹ - 1 = (w ^ 2)⁻¹ * (-(w - 1) * (2 + (w - 1))) by field_simp; ring, norm_mul,
      norm_mul, norm_neg]
    have h4 : ‖2 + (w - 1)‖ ≤ 3 := (norm_add_le _ _).trans (by
      rw [Complex.norm_ofNat]
      linarith)
    have h5 := mul_le_mul h0 h4 (norm_nonneg _) ((norm_nonneg _).trans h0)
    have h6 := mul_le_mul h3 h5 (by positivity) (by norm_num)
    linarith

/-- Bent coordinates keep the half plane. -/
theorem bend_mem {z : ℂ} (hz : z ∈ upperHalf) (s : ℝ) : z / (1 + s * z) ∈ upperHalf := by
  have h : (z / (1 + s * z)).im = z.im / Complex.normSq (1 + s * z) := by
    rw [Complex.div_im, ← sub_div]
    congr 1
    simp
    ring
  exact (div_nonneg hz (Complex.normSq_nonneg _)).trans_eq h.symm

/-- A multiple of a vector by a number near one. -/
private theorem mul_norm_smul_sub_le {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {a b c : E} {m : 𝕜} {d ε δ A : ℝ} (hd : 0 ≤ d) (hm : ‖m‖ ≤ 4)
    (hm' : ‖m - 1‖ ≤ 12 * ε) (hab : d * ‖a - b‖ ≤ δ) (hbc : d * ‖b - c‖ ≤ δ) (hc : d * ‖c‖ ≤ A) :
    d * ‖m • a - c‖ ≤ 8 * δ + 12 * ε * A := by
  have h1 : m • a - c = m • (a - b) + m • (b - c) + (m - 1) • c := by module
  calc d * ‖m • a - c‖ ≤ d * (‖m‖ * ‖a - b‖ + ‖m‖ * ‖b - c‖ + ‖m - 1‖ * ‖c‖) := by
        rw [h1, ← norm_smul, ← norm_smul, ← norm_smul]
        gcongr
        exact norm_add₃_le
    _ = ‖m‖ * (d * ‖a - b‖) + ‖m‖ * (d * ‖b - c‖) + ‖m - 1‖ * (d * ‖c‖) := by ring
    _ ≤ 4 * δ + 4 * δ + 12 * ε * A := by
        gcongr
        exact (norm_nonneg _).trans hm'
    _ = 8 * δ + 12 * ε * A := by ring

/-- **Coefficients near an operator with one end** are near it in a bent coordinate. -/
theorem EndOperator.IsCap.exists_isNearBy_bent {C : EndOperator} {v : Vec} (h : C.IsCap v)
    {η : ℝ} (hη : 0 < η) : ∃ η' > 0, ∃ ε > 0,
      ∀ (T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)) (s L : ℝ), ContDiff ℝ ∞ T.1 →
        |s| * (L + 1) ≤ ε →
        IsNearBy (scale {-Complex.I}) {z | ‖z‖ ≤ L} η' (C.frame, C.potential) T →
        IsNearBy (scale {-Complex.I}) {z | ‖z‖ ≤ L / 2} η (C.frame, C.potential) (T.bent s) := by
  obtain ⟨ε₀, hε₀, hF, hB⟩ := h.exists_near_moved (η := η / 32) (by positivity)
  obtain ⟨A, hA, hA'⟩ := h.exists_norm_le
  obtain ⟨ε, hε, hε1, hε2, hε3⟩ : ∃ ε > 0, ε ≤ 1 / 8 ∧ 2 * ε ≤ ε₀ ∧ 12 * ε * A ≤ η / 4 := by
    refine ⟨min (1 / 8) (min (ε₀ / 2) (η / (48 * (|A| + 1)))), by positivity, min_le_left _ _, ?_,
      ?_⟩
    · linarith [(min_le_right (1 / 8) _).trans (min_le_left (ε₀ / 2) (η / (48 * (|A| + 1))))]
    · have h1 := (min_le_right (1 / 8) _).trans (min_le_right (ε₀ / 2) (η / (48 * (|A| + 1))))
      rw [le_div_iff₀ (by positivity)] at h1
      have h2 : 0 < min (1 / 8) (min (ε₀ / 2) (η / (48 * (|A| + 1)))) := by positivity
      nlinarith [le_abs_self A]
  refine ⟨η / 64, by positivity, ε, hε, fun T s L hT hsL hN => ?_⟩
  have key {z : ℂ} (hz : z ∈ upperHalf) (hzL : ‖z‖ ≤ L / 2) : |s| * ‖z‖ ≤ ε ∧
      ‖z / (1 + s * z)‖ ≤ L ∧ ‖z / (1 + s * z) - z‖ ≤ ε₀ * (‖z‖ + 1) ∧
        0 ≤ scale {-Complex.I} z ∧ scale {-Complex.I} z ≤ ‖z‖ + 1 ∧
          scale {-Complex.I} z ≤ 2 * scale {-Complex.I} (z / (1 + s * z)) := by
    have h0 : |s| * ‖z‖ ≤ ε := (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg z])
      (abs_nonneg s)).trans hsL
    obtain ⟨-, h1, -⟩ := norm_bend hε1 h0
    have h2 : ‖z / (1 + s * z) - z‖ ≤ 1 / 4 * ‖z‖ := h1.trans (by gcongr; linarith)
    have hI {w : ℂ} : scale {-Complex.I} w = ‖w + Complex.I‖ := by
      rw [scale_singleton, sub_neg_eq_add]
    have h3 := one_le_scale_cap hz
    have h4 := abs_le.1 (abs_scale_sub_le (Finset.singleton_nonempty (-Complex.I))
      (notMem_neg_I (bend_mem hz s)) (notMem_neg_I hz))
    have h5 := norm_sub_norm_le (z / (1 + s * z)) z
    have h6 := norm_add_le z Complex.I
    have h7 := norm_le_norm_add_norm_sub' z (z + Complex.I)
    rw [Complex.norm_I, ← hI] at h6
    rw [sub_add_cancel_left, norm_neg, Complex.norm_I, ← hI] at h7
    refine ⟨h0, by linarith, h1.trans ?_, by linarith, h6, by linarith⟩
    gcongr
    linarith
  have hR (x : ℝ) : (x : ℂ) ∈ upperHalf := (Complex.ofReal_im x).ge
  have hc (x : ℝ) : ((x / (1 + s * x) : ℝ) : ℂ) = x / (1 + s * x) := by push_cast; rfl
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun z hz => ?_⟩
  · obtain ⟨-, h1, h2, -⟩ := key (hR x) hx
    have h3 := hN.frame (x / (1 + s * x)) (by rw [hc]; exact h1)
    rw [← hc, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real] at h2
    have h4 := (hF x (x / (1 + s * x)) h2).1
    have h5 := norm_sub_le_norm_sub_add_norm_sub (T.1 (x / (1 + s * x))) (C.frame (x / (1 + s * x)))
      (C.frame x)
    change ‖T.1 (x / (1 + s * x)) - C.frame x‖ ≤ η
    linarith
  · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := key (hR x) hx
    obtain ⟨h6, -, h7, h8⟩ := norm_bend hε1 h0
    have h9 := hN.deriv (x / (1 + s * x)) (by rw [hc]; exact h1)
    rw [← hc, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real] at h2
    rw [← hc] at h5
    have h10 := (hF x (x / (1 + s * x)) h2).2
    have e : ((1 + s * x : ℂ) ^ 2)⁻¹ = (((1 + s * x) ^ 2)⁻¹ : ℝ) := by push_cast; rfl
    rw [e, Complex.norm_real] at h7
    rw [e, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real] at h8
    have h11 : HasDerivAt (fun x : ℝ => x / (1 + s * x)) ((1 + s * x) ^ 2)⁻¹ x := by
      have := (hasDerivAt_id' x).div (((hasDerivAt_id' x).const_mul s).const_add 1)
        (by exact_mod_cast h6)
      rwa [show 1 * (1 + s * x) - x * (s * 1) = 1 by ring, one_div] at this
    have h12 := ((hT.differentiable (by simp) _).hasDerivAt.scomp x h11).deriv
    change _ * ‖deriv (T.1 ∘ fun x : ℝ => x / (1 + s * x)) x - deriv C.frame x‖ ≤ η
    rw [h12]
    refine (mul_norm_smul_sub_le (b := deriv C.frame (x / (1 + s * x))) h3 h7 h8
      ((mul_le_mul_of_nonneg_right h5 (norm_nonneg _)).trans ?_)
      ((mul_le_mul_of_nonneg_right h4 (norm_nonneg _)).trans ?_) (hA x)).trans
        (show 8 * (η / 32) + 12 * ε * A ≤ η by linarith)
    · rw [mul_assoc]
      linarith
    · rwa [Complex.norm_real]
  · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := key hz.2 hz.1
    obtain ⟨-, -, h7, h8⟩ := norm_bend hε1 h0
    have e : ((starRingEnd ℂ) (1 + s * z) ^ 2)⁻¹ = (starRingEnd ℂ) ((1 + s * z) ^ 2)⁻¹ := by
      rw [map_inv₀, map_pow]
    change _ * ‖((starRingEnd ℂ) (1 + s * z) ^ 2)⁻¹ • T.2 (z / (1 + s * z)) - C.potential z‖ ≤ η
    refine (mul_norm_smul_sub_le h3 (by rwa [e, RCLike.norm_conj])
      (by rwa [e, ← RCLike.norm_conj, map_sub, map_one, Complex.conj_conj])
      ((mul_le_mul_of_nonneg_right h5 (norm_nonneg _)).trans ?_)
      ((mul_le_mul_of_nonneg_right h4 (norm_nonneg _)).trans (hB z hz.2 _ (bend_mem hz.2 s) h2))
      ((mul_le_mul_of_nonneg_right h4 (norm_nonneg _)).trans (hA' z hz.2))).trans
        (show 8 * (η / 32) + 12 * ε * A ≤ η by linarith)
    rw [mul_assoc]
    linarith [hN.potential _ ⟨h1, bend_mem hz.2 s⟩]

end KnotContact
