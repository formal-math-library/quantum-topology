/-
Quaternions which commute up to sign.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Cover

/-!
# Quaternions which commute up to sign

Quaternions with squares `1` or `-1` which commute up to sign are, up to sign, products of two
anticommuting quaternions with square `-1`.

## Main results

* `FurtherProofs.PropertyP.eq_re_of_commute`: quaternions which commute with two anticommuting
  ones are real.
* `FurtherProofs.PropertyP.exists_quaternion_pair`: the two quaternions.
-/

open scoped Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

/-- The quaternions whose square is `-1` are the imaginary ones of norm one. -/
theorem mul_self_eq_neg_one_iff {p : ℍ[ℝ]} :
    p * p = -1 ↔ p.re = 0 ∧ p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2 = 1 := by
  rw [Quaternion.ext_iff]
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
    Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have h0 : p.re = 0 := by
      by_contra h
      have h5 : p.imI = 0 := mul_left_cancel₀ h (by linarith)
      have h6 : p.imJ = 0 := mul_left_cancel₀ h (by linarith)
      have h7 : p.imK = 0 := mul_left_cancel₀ h (by linarith)
      rw [h5, h6, h7] at h1
      nlinarith [mul_self_nonneg p.re]
    rw [h0] at h1
    exact ⟨h0, by linarith⟩
  · rintro ⟨h1, h2⟩
    rw [h1]
    refine ⟨by linarith, ?_, ?_, ?_⟩ <;> ring

/-- Every quaternion whose square is `-1` anticommutes with another one. -/
theorem exists_anticommuting {p : ℍ[ℝ]} (hp : p * p = -1) :
    ∃ p' : ℍ[ℝ], p' * p' = -1 ∧ p' * p = -(p * p') := by
  obtain ⟨h0, h1⟩ := mul_self_eq_neg_one_iff.1 hp
  by_cases h : p.imJ ^ 2 + p.imK ^ 2 = 0
  · have hJ : p.imJ = 0 := by nlinarith [sq_nonneg p.imJ, sq_nonneg p.imK]
    have hK : p.imK = 0 := by nlinarith [sq_nonneg p.imJ, sq_nonneg p.imK]
    refine ⟨unitJ, unitJ_mul_self, ?_⟩
    ext <;> simp [h0, hJ, hK] <;> simp [unitJ]
  · set r := √(p.imJ ^ 2 + p.imK ^ 2)
    have hr : r ^ 2 = p.imJ ^ 2 + p.imK ^ 2 := Real.sq_sqrt (by positivity)
    have hr0 : r ≠ 0 := fun h2 => h (by rw [← hr, h2]; ring)
    obtain ⟨p', h2, h3, h4, h5⟩ : ∃ p' : ℍ[ℝ], p'.re = 0 ∧ p'.imI = 0 ∧ p'.imJ = p.imK / r ∧
      p'.imK = -p.imJ / r := ⟨⟨0, 0, p.imK / r, -p.imJ / r⟩, rfl, rfl, rfl, rfl⟩
    refine ⟨p', mul_self_eq_neg_one_iff.2 ⟨h2, ?_⟩, ?_⟩
    · rw [h3, h4, h5]
      field_simp
      linarith
    · ext <;> simp [h0, h2, h3, h4, h5] <;> ring

/-- Quaternions which commute with two anticommuting ones are real. -/
theorem eq_re_of_commute {p p' x : ℍ[ℝ]} (hp : p * p = -1) (hp' : p' * p' = -1)
    (hpp' : p' * p = -(p * p')) (h : x * p = p * x) (h' : x * p' = p' * x) : x = x.re := by
  have h1 : ∀ z : ℍ[ℝ], z * z = -1 → x * z = z * x → ∃ r : ℝ, x.im = r • z := fun z hz hxz => by
    have h2 : star z = -z := Quaternion.star_eq_neg.2 (mul_self_eq_neg_one_iff.1 hz).1
    have h3 : x.im * z = z * x.im := by
      rw [← Quaternion.sub_re_self, sub_mul, mul_sub, hxz, Quaternion.coe_commutes]
    have h4 : star (x.im * z) = x.im * z := by
      rw [star_mul, h2, Quaternion.star_im, neg_mul_neg, h3]
    refine ⟨-(x.im * z).re, ?_⟩
    have h5 := congrArg (· * -z) (Quaternion.star_eq_self.1 h4)
    simp only [mul_assoc, mul_neg, hz, neg_neg, mul_one, Quaternion.coe_mul_eq_smul] at h5
    rw [neg_smul]
    exact h5
  obtain ⟨r, hr⟩ := h1 p hp h
  obtain ⟨t, ht⟩ := h1 p' hp' h'
  have h2 : t • (p * p') = 0 := by
    have h3 := congrArg (p * ·) (hr.symm.trans ht)
    have h4 := congrArg (· * p) (hr.symm.trans ht)
    simp only [mul_smul_comm, smul_mul_assoc, hp, hpp'] at h3 h4
    have h5 := h3.symm.trans h4
    rw [smul_neg, eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h5
    exact (smul_eq_zero.1 h5).resolve_left two_ne_zero
  have h3 : p * p' ≠ 0 := fun h3 => by
    have h4 := congrArg (p * ·) h3
    simp only [← mul_assoc, hp, mul_zero, neg_mul, one_mul, neg_eq_zero] at h4
    rw [h4, mul_zero] at hp'
    simp at hp'
  rw [(smul_eq_zero.1 h2).resolve_right h3, zero_smul] at ht
  rw [← Quaternion.re_add_im x, ht]
  simp

/-- Quaternions with squares `±1` which commute up to sign are, up to sign, products of two
anticommuting ones. -/
theorem exists_quaternion_pair {ι : Type*} {q : ι → ℍ[ℝ]}
    (hq : ∀ g, q g * q g = 1 ∨ q g * q g = -1)
    (hqq : ∀ g h, q h * q g = q g * q h ∨ q h * q g = -(q g * q h)) :
    ∃ p p' : ℍ[ℝ], p * p = -1 ∧ p' * p' = -1 ∧ p' * p = -(p * p') ∧
      ∀ g, ∃ c ∈ ({1, p, p', p * p'} : Set ℍ[ℝ]), q g = c ∨ q g = -c := by
  have hnorm : ∀ {x : ℍ[ℝ]}, x * x = 1 ∨ x * x = -1 → ‖x‖ = 1 := fun {x} h => by
    have h1 : ‖x‖ * ‖x‖ = 1 := by
      rw [← norm_mul]
      rcases h with h | h <;> simp [h]
    nlinarith [norm_nonneg x, mul_self_eq_one_iff.1 h1]
  -- quaternions with a real product
  have hdiv : ∀ {x z : ℍ[ℝ]}, (x * x = 1 ∨ x * x = -1) → (z * z = 1 ∨ z * z = -1) →
      x * z = (x * z).re → x = z ∨ x = -z := fun {x z} hx hz h => by
    have h1 : |(x * z).re| = 1 := by
      have h2 := congrArg norm h
      rw [norm_mul, hnorm hx, hnorm hz, Quaternion.norm_coe, one_mul, Real.norm_eq_abs] at h2
      exact h2.symm
    have h2 : x * z = 1 ∨ x * z = -1 := by
      rw [h]
      rcases eq_or_eq_neg_of_abs_eq h1 with h3 | h3 <;> simp [h3]
    have h3 : x * (z * z) = z ∨ x * (z * z) = -z := by
      rw [← mul_assoc]
      rcases h2 with h2 | h2 <;> simp [h2]
    rcases hz with hz | hz
    · rwa [hz, mul_one] at h3
    · rw [hz, mul_neg_one, neg_inj] at h3
      exact h3.symm.imp_right neg_eq_iff_eq_neg.1
  have hneg : ∀ {x : ℍ[ℝ]}, x * x = -1 → x ≠ -x := fun {x} hx h => by
    rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h
    rw [(smul_eq_zero.1 h).resolve_left two_ne_zero, mul_zero] at hx
    simp at hx
  have hp0 : ∃ p p' : ℍ[ℝ], p * p = -1 ∧ p' * p' = -1 ∧ p' * p = -(p * p') ∧
      ∀ g, (q g * p = p * q g ∨ q g * p = -(p * q g)) ∧
        (q g * p' = p' * q g ∨ q g * p' = -(p' * q g)) := by
    by_cases h0 : ∀ g, q g * q g = 1
    · refine ⟨unitI, unitJ, unitI_mul_self, unitJ_mul_self, unitJ_mul_unitI, fun g => ?_⟩
      rcases mul_self_eq_one_iff.1 (h0 g) with h | h <;> simp [h]
    obtain ⟨g₀, hg₀⟩ := not_forall.1 h0
    have hp := (hq g₀).resolve_left hg₀
    by_cases h1 : ∃ h, q h * q g₀ = -(q g₀ * q h)
    · obtain ⟨h, hh⟩ := h1
      refine ⟨q g₀, q h, hp, (hq h).resolve_left fun h2 => ?_, hh, fun g => ⟨hqq g₀ g, hqq h g⟩⟩
      rcases mul_self_eq_one_iff.1 h2 with h2 | h2
      · exact hneg hp (by simpa [h2] using hh)
      · exact hneg hp (by simpa [h2] using hh.symm)
    · push Not at h1
      obtain ⟨p', hp', hpp'⟩ := exists_anticommuting hp
      have h2 := fun g => (hqq g₀ g).resolve_right (h1 g)
      refine ⟨q g₀, p', hp, hp', hpp', fun g => ⟨.inl (h2 g), ?_⟩⟩
      rcases hq g with h3 | h3
      · rcases mul_self_eq_one_iff.1 h3 with h3 | h3 <;> simp [h3]
      · have h4 : q g * q g₀ * (q g * q g₀) = 1 := by
          rw [mul_assoc, ← mul_assoc (q g₀), ← h2, mul_assoc, hp, ← mul_assoc, h3]
          simp
        have h5 : q g * q g₀ = (q g * q g₀).re := by
          rcases mul_self_eq_one_iff.1 h4 with h4 | h4 <;> rw [h4] <;> simp
        rcases hdiv (hq g) (.inr hp) h5 with h6 | h6 <;> rw [h6] <;> simp [hpp']
  obtain ⟨p, p', hp, hp', hpp', h⟩ := hp0
  refine ⟨p, p', hp, hp', hpp', fun g => ?_⟩
  obtain ⟨h1, h2⟩ := h g
  have key : ∀ c ∈ ({1, p, p', p * p'} : Set ℍ[ℝ]), (c * c = 1 ∨ c * c = -1) →
      q g * c * p = p * (q g * c) → q g * c * p' = p' * (q g * c) →
      ∃ c ∈ ({1, p, p', p * p'} : Set ℍ[ℝ]), q g = c ∨ q g = -c := fun c hc hcc h3 h4 =>
    ⟨c, hc, hdiv (hq g) hcc (eq_re_of_commute hp hp' hpp' h3 h4)⟩
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact key 1 (by simp) (by simp) (by simpa using h1) (by simpa using h2)
  · refine key p (by simp) (.inr hp) ?_ ?_
    · rw [h1, mul_assoc, h1]
    · rw [h1, mul_assoc, h2, mul_neg, ← mul_assoc, ← mul_assoc, hpp', neg_mul]
  · refine key p' (by simp) (.inr hp') ?_ ?_
    · rw [mul_assoc, hpp', mul_neg, ← mul_assoc, h1, neg_mul, neg_neg, mul_assoc]
    · rw [h2, mul_assoc, h2]
  · have h3 : p * p' * p = p' := by
      rw [mul_assoc, hpp', mul_neg, ← mul_assoc, hp, neg_one_mul, neg_neg]
    have h4 : p * p' * p' = -p := by rw [mul_assoc, hp', mul_neg_one]
    refine key (p * p') (by simp) (.inr ?_) ?_ ?_
    · rw [← mul_assoc, h3, hp']
    · rw [mul_assoc, h3, ← mul_assoc, ← neg_eq_iff_eq_neg.2 h1, neg_mul, mul_assoc, ← mul_assoc p,
        hp, neg_one_mul, mul_neg, neg_neg]
    · rw [mul_assoc, h4, ← mul_assoc p', ← neg_eq_iff_eq_neg.2 h2, neg_mul, mul_assoc (q g),
        ← mul_assoc p', hpp', neg_mul, h4]
      simp

end FurtherProofs.PropertyP
