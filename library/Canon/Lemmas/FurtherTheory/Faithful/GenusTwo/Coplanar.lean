/-
Quadruples of quaternions with coplanar imaginary parts.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Quadruple
import Canon.Lemmas.Gauge.SeifertRigid.UnitQuaternion

/-!
# Coplanar quadruples

When the sum of the two vector products of the imaginary parts of four quaternions vanishes, the
imaginary parts are orthogonal to one vector.  So the quadruple is conjugate to one without fourth
coordinates.

## Main results

* `FurtherTheory.Faithful.Tip.exists_conj_imK_eq_zero`
-/

open Quaternion

noncomputable section

namespace FurtherTheory.Faithful.Tip

/-- The scalar product of the imaginary parts. -/
def dotIm (p q : ℍ[ℝ]) : ℝ := p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK

theorem alt_parts (p q : ℍ[ℝ]) : (alt p q).imI = p.imJ * q.imK - p.imK * q.imJ ∧
    (alt p q).imJ = p.imK * q.imI - p.imI * q.imK ∧
    (alt p q).imK = p.imI * q.imJ - p.imJ * q.imI := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [alt] <;> ring

/-- A vector orthogonal to one of two parallel vectors is orthogonal to the other. -/
theorem dotIm_eq_zero_of_alt {u v n : ℍ[ℝ]} (h : alt u v = 0) (hu : dotIm u u ≠ 0)
    (hn : dotIm n u = 0) : dotIm n v = 0 := by
  obtain ⟨h1, h2, h3⟩ := alt_parts u v
  rw [h] at h1 h2 h3
  simp only [Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero] at h1 h2 h3
  refine (mul_eq_zero.1 (?_ : dotIm u u * dotIm n v = 0)).resolve_left hu
  simp only [dotIm] at hn ⊢
  linear_combination (u.imI * v.imI + u.imJ * v.imJ + u.imK * v.imK) * hn +
    (n.imJ * u.imK - n.imK * u.imJ) * h1 + (n.imK * u.imI - n.imI * u.imK) * h2 +
    (n.imI * u.imJ - n.imJ * u.imI) * h3

theorem eq_coe_of_dotIm_self {u : ℍ[ℝ]} (h : dotIm u u = 0) : u = ((u.re : ℝ) : ℍ[ℝ]) := by
  simp only [dotIm] at h
  have h1 : u.imI = 0 := by nlinarith [sq_nonneg u.imI, sq_nonneg u.imJ, sq_nonneg u.imK]
  have h2 : u.imJ = 0 := by nlinarith [sq_nonneg u.imI, sq_nonneg u.imJ, sq_nonneg u.imK]
  have h3 : u.imK = 0 := by nlinarith [sq_nonneg u.imI, sq_nonneg u.imJ, sq_nonneg u.imK]
  ext
  exacts [rfl, h1, h2, h3]

theorem dotIm_self_eq_zero {u : ℍ[ℝ]} (h : dotIm u u = 0) (n : ℍ[ℝ]) : dotIm n u = 0 := by
  rw [eq_coe_of_dotIm_self h]
  simp [dotIm]

/-- Vectors orthogonal to a suitable one of two parallel vectors are orthogonal to both. -/
theorem exists_dotIm_of_alt {u v : ℍ[ℝ]} (h : alt u v = 0) :
    ∃ d, ∀ n, dotIm n d = 0 → dotIm n u = 0 ∧ dotIm n v = 0 := by
  by_cases hu : dotIm u u = 0
  · exact ⟨v, fun n hn => ⟨dotIm_self_eq_zero hu n, hn⟩⟩
  · exact ⟨u, fun n hn => ⟨hn, dotIm_eq_zero_of_alt h hu hn⟩⟩

theorem dotIm_alt_left (u v : ℍ[ℝ]) : dotIm (alt u v) u = 0 := by
  obtain ⟨h1, h2, h3⟩ := alt_parts u v
  rw [dotIm, h1, h2, h3]
  ring

theorem dotIm_alt_right (u v : ℍ[ℝ]) : dotIm (alt u v) v = 0 := by
  obtain ⟨h1, h2, h3⟩ := alt_parts u v
  rw [dotIm, h1, h2, h3]
  ring

/-- Two vectors have a common orthogonal vector. -/
theorem exists_orthogonal (u v : ℍ[ℝ]) :
    ∃ n : ℍ[ℝ], n.re = 0 ∧ n ≠ 0 ∧ dotIm n u = 0 ∧ dotIm n v = 0 := by
  by_cases h : alt u v = 0
  · obtain ⟨d, hd⟩ := exists_dotIm_of_alt h
    obtain ⟨x, y, z, h1, h2⟩ := Quaternion.exists_unit_orthogonal d.imI d.imJ d.imK
    refine ⟨⟨0, x, y, z⟩, rfl, fun h0 => ?_, hd _ h2⟩
    have h3 := congrArg (·.imI) h0
    have h4 := congrArg (·.imJ) h0
    have h5 := congrArg (·.imK) h0
    simp only [Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero] at h3 h4 h5
    rw [h3, h4, h5] at h1
    norm_num at h1
  · exact ⟨alt u v, re_alt u v, h, dotIm_alt_left u v, dotIm_alt_right u v⟩

/-- The imaginary parts of a quadruple with vanishing sum of the vector products have a common
orthogonal vector. -/
theorem exists_orthogonal_of_altSum {b : Quadruple} (h : altSum b = 0) :
    ∃ n : ℍ[ℝ], n.re = 0 ∧ n ≠ 0 ∧ ∀ x, dotIm n (b x) = 0 := by
  have h1 : alt (b (1, 0)) (b (1, 1)) = -alt (b (0, 0)) (b (0, 1)) :=
    (neg_eq_of_add_eq_zero_right h).symm
  by_cases h0 : alt (b (0, 0)) (b (0, 1)) = 0
  · rw [h0, neg_zero] at h1
    obtain ⟨d, hd⟩ := exists_dotIm_of_alt h0
    obtain ⟨d', hd'⟩ := exists_dotIm_of_alt h1
    obtain ⟨n, hn, hn0, h2, h3⟩ := exists_orthogonal d d'
    refine ⟨n, hn, hn0, ?_⟩
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j
    exacts [(hd n h2).1, (hd n h2).2, (hd' n h3).1, (hd' n h3).2]
  · refine ⟨_, re_alt _ _, h0, ?_⟩
    have h2 := dotIm_alt_left (b (1, 0)) (b (1, 1))
    have h3 := dotIm_alt_right (b (1, 0)) (b (1, 1))
    rw [h1] at h2 h3
    have h4 (p q : ℍ[ℝ]) (h : dotIm (-p) q = 0) : dotIm p q = 0 := by
      simp only [dotIm, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg] at h ⊢
      linarith
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j
    exacts [dotIm_alt_left _ _, dotIm_alt_right _ _, h4 _ _ h2, h4 _ _ h3]

/-- **Coplanar quadruples** are conjugate to quadruples without fourth coordinates. -/
theorem exists_conj_imK_eq_zero {b : Quadruple} (h : altSum b = 0) :
    ∃ k : ℍ[ℝ], ‖k‖ = 1 ∧ ∀ x, (conjQuad k b x).imK = 0 := by
  obtain ⟨n, hn, hn0, hnb⟩ := exists_orthogonal_of_altSum h
  -- a quaternion that conjugates `n` to a multiple of the last basis vector
  obtain ⟨k, hk0, hk⟩ : ∃ k : ℍ[ℝ], k ≠ 0 ∧
      ∀ q : ℍ[ℝ], dotIm n q = 0 → (k * q * star k).imK = 0 := by
    have hN := Quaternion.normSq_eq_norm_mul_self n
    rw [Quaternion.normSq_def', hn] at hN
    by_cases h0 : ‖n‖ + n.imK = 0
    · rw [eq_neg_of_add_eq_zero_left h0] at hN
      have h1 : n.imI = 0 := by nlinarith [sq_nonneg n.imI, sq_nonneg n.imJ]
      have h2 : n.imJ = 0 := by nlinarith [sq_nonneg n.imI, sq_nonneg n.imJ]
      have h3 : n.imK ≠ 0 := fun h3 => hn0 (by ext <;> simp [hn, h1, h2, h3])
      refine ⟨1, one_ne_zero, fun q hq => ?_⟩
      rw [dotIm, h1, h2, zero_mul, zero_mul, zero_add, zero_add] at hq
      simpa using (mul_eq_zero.1 hq).resolve_left h3
    · obtain ⟨k, k0, k1, k2, k3⟩ : ∃ k : ℍ[ℝ], k.re = ‖n‖ + n.imK ∧ k.imI = n.imJ ∧
        k.imJ = -n.imI ∧ k.imK = 0 := ⟨⟨_, _, _, _⟩, rfl, rfl, rfl, rfl⟩
      refine ⟨k, fun h1 => h0 (by rw [← k0, h1, Quaternion.re_zero]), fun q hq => ?_⟩
      rw [dotIm] at hq
      simp only [Quaternion.imK_mul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, k0, k1,
        k2, k3]
      linear_combination 2 * (‖n‖ + n.imK) * hq - q.imK * hN
  refine ⟨‖k‖⁻¹ • k,
    by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hk0)],
    fun x => ?_⟩
  rw [conjQuad, Quaternion.star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    Quaternion.imK_smul, Quaternion.imK_smul, hk _ (hnb x), smul_zero, smul_zero]

/-- The quaternions without fourth coordinate. -/
def flat : (ℝ × ℝ × ℝ) →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2, 0⟩
      map_add' := fun p q => by ext; exacts [rfl, rfl, rfl, (add_zero 0).symm]
      map_smul' := fun c p => by ext; exacts [rfl, rfl, rfl, (mul_zero c).symm] }

variable (p q : ℝ × ℝ × ℝ)

@[simp] theorem re_flat : (flat p).re = p.1 := rfl

@[simp] theorem imI_flat : (flat p).imI = p.2.1 := rfl

@[simp] theorem imJ_flat : (flat p).imJ = p.2.2 := rfl

@[simp] theorem imK_flat : (flat p).imK = 0 := rfl

theorem flat_eq {a : ℍ[ℝ]} (h : a.imK = 0) : flat (a.re, a.imI, a.imJ) = a := by
  ext <;> simp [h]

theorem flat_eq_of_imJ {a : ℍ[ℝ]} (hJ : a.imJ = 0) (hK : a.imK = 0) :
    flat (a.re, a.imI, 0) = a := by
  ext <;> simp [hJ, hK]

theorem norm_flat_eq_one_iff : ‖flat p‖ = 1 ↔ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := by
  have h := Quaternion.normSq_eq_norm_mul_self (flat p)
  rw [Quaternion.normSq_def'] at h
  simp only [re_flat, imI_flat, imJ_flat, imK_flat] at h
  constructor
  · intro h1
    rw [h1] at h
    linarith
  · intro h1
    exact (mul_self_eq_one_iff.1 (by linarith)).resolve_right fun h2 => by
      linarith [norm_nonneg (flat p)]

theorem commute_flat_iff : Commute (flat p) (flat q) ↔ p.2.1 * q.2.2 = p.2.2 * q.2.1 := by
  constructor
  · intro h
    have h1 := congrArg (·.imK) h.eq
    simp only [Quaternion.imK_mul, re_flat, imI_flat, imJ_flat, imK_flat] at h1
    linarith
  · intro h
    ext <;> simp <;> linarith

/-- The sum of the vector products of a quadruple without fourth coordinates. -/
theorem altSum_flat_eq_zero_iff (p : Fin 2 × Fin 2 → ℝ × ℝ × ℝ) :
    altSum (fun x => flat (p x)) = 0 ↔
      (p (0, 0)).2.1 * (p (0, 1)).2.2 - (p (0, 0)).2.2 * (p (0, 1)).2.1 +
        ((p (1, 0)).2.1 * (p (1, 1)).2.2 - (p (1, 0)).2.2 * (p (1, 1)).2.1) = 0 := by
  constructor
  · intro h
    have h1 := congrArg (·.imK) h
    simpa only [altSum, Quaternion.imK_add, (alt_parts _ _).2.2, imI_flat, imJ_flat,
      Quaternion.imK_zero] using h1
  · intro h
    ext
    · simp [altSum, re_alt]
    · simp [altSum, alt_parts]
    · simp [altSum, alt_parts]
    · simpa [altSum, alt_parts] using h

end FurtherTheory.Faithful.Tip

end
