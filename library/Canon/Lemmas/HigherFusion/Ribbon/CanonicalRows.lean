import Canon.Lemmas.HigherFusion.Ribbon.CanonicalNormal

/-!
# The canonical rows of a framed direction

For two independent vectors of space, a direction and a normal vector, there is one canonical pair
of rows that vanishes on the direction, takes the values `(0, -1)` on the normal vector and whose
cross product points along the direction.  It does not change when the direction is scaled by a
positive factor and the normal vector is moved along the direction.

## Main definitions

* `HigherFusion.Ribbon.canonicalRows w n`: the rows.

## Main results

* `HigherFusion.Ribbon.IsCanonicalRows.eq_canonicalRows`: there is one such pair.
-/

open Set
open scoped Matrix

noncomputable section

namespace HigherFusion.Ribbon

/-- The canonical rows of the direction `w` and the normal vector `n`. -/
def canonicalRows (w n : Fin 3 → ℝ) : Fin 2 → Fin 3 → ℝ :=
  ![(√((w ⨯₃ n) ⬝ᵥ (w ⨯₃ n)))⁻¹ • (w ⨯₃ n),
    -(((w ⨯₃ n) ⬝ᵥ (w ⨯₃ n))⁻¹ • ((w ⨯₃ n) ⨯₃ w))]

/-- A direction and a vector that is not along it have a non-zero cross product. -/
theorem cross_ne_zero_of_forall_ne {w n : Fin 3 → ℝ} (hw : w ≠ 0) (hn : ∀ t : ℝ, n ≠ t • w) :
    w ⨯₃ n ≠ 0 :=
  crossProduct_ne_zero_iff_linearIndependent.2
    ((LinearIndependent.pair_iff' hw).2 fun t ht => hn t ht.symm)

section

variable {w n : Fin 3 → ℝ} (h : w ⨯₃ n ≠ 0)
include h

/-- The rows are canonical. -/
theorem isCanonicalRows_canonicalRows : IsCanonicalRows (canonicalRows w n) := by
  have hc := dotProduct_self_pos h
  refine ⟨?_, ?_⟩
  · show ((√_)⁻¹ • (w ⨯₃ n)) ⬝ᵥ ((√_)⁻¹ • (w ⨯₃ n)) = 1
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne']
  · show ((√_)⁻¹ • (w ⨯₃ n)) ⬝ᵥ -(_ • ((w ⨯₃ n) ⨯₃ w)) = 0
    simp [dot_self_cross]

omit h in
/-- Both rows vanish on the direction. -/
theorem canonicalRows_dot_direction (j : Fin 2) : canonicalRows w n j ⬝ᵥ w = 0 := by
  fin_cases j
  · show ((√_)⁻¹ • (w ⨯₃ n)) ⬝ᵥ w = 0
    rw [smul_dotProduct, dotProduct_comm _ w, dot_self_cross, smul_zero]
  · show -(_ • ((w ⨯₃ n) ⨯₃ w)) ⬝ᵥ w = 0
    rw [neg_dotProduct, smul_dotProduct, dotProduct_comm _ w, dot_cross_self, smul_zero, neg_zero]

/-- The values on the normal vector. -/
theorem canonicalRows_dot_normal : canonicalRows w n 0 ⬝ᵥ n = 0 ∧
    canonicalRows w n 1 ⬝ᵥ n = -1 := by
  constructor
  · show ((√_)⁻¹ • (w ⨯₃ n)) ⬝ᵥ n = 0
    rw [smul_dotProduct, dotProduct_comm _ n, dot_cross_self, smul_zero]
  · show -(_ • ((w ⨯₃ n) ⨯₃ w)) ⬝ᵥ n = -1
    have e : ((w ⨯₃ n) ⨯₃ w) ⬝ᵥ n = (w ⨯₃ n) ⬝ᵥ (w ⨯₃ n) := by
      rw [dotProduct_comm, triple_product_permutation]
    rw [neg_dotProduct, smul_dotProduct, e, smul_eq_mul,
      inv_mul_cancel₀ (dotProduct_self_pos h).ne']

/-- The cross product of the rows is a positive multiple of the direction. -/
theorem canonicalRows_cross : ∃ t : ℝ, 0 < t ∧
    canonicalRows w n 0 ⨯₃ canonicalRows w n 1 = t • w := by
  have hc := dotProduct_self_pos h
  refine ⟨(√((w ⨯₃ n) ⬝ᵥ (w ⨯₃ n)))⁻¹, inv_pos.2 (Real.sqrt_pos.2 hc), ?_⟩
  have e : (w ⨯₃ n) ⨯₃ ((w ⨯₃ n) ⨯₃ w) = -(((w ⨯₃ n) ⬝ᵥ (w ⨯₃ n)) • w) := by
    rw [cross_cross_eq_smul_sub_smul', dotProduct_comm (w ⨯₃ n) w, dot_self_cross, zero_smul,
      zero_sub]
  show ((√_)⁻¹ • (w ⨯₃ n)) ⨯₃ -(_ • ((w ⨯₃ n) ⨯₃ w)) = _
  rw [map_neg, map_smul, map_smul, LinearMap.smul_apply, e, smul_neg, smul_neg, neg_neg,
    smul_smul, smul_smul, mul_comm, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

omit h in
/-- The rows do not change when the direction is scaled positively and the normal vector moved
along it. -/
theorem canonicalRows_smul_add {c : ℝ} (hc : 0 < c) (s : ℝ) :
    canonicalRows (c • w) (n + s • w) = canonicalRows w n := by
  have e : (c • w) ⨯₃ (n + s • w) = c • (w ⨯₃ n) := by
    simp [map_smul, map_add, cross_self]
  have hd : (c • (w ⨯₃ n)) ⬝ᵥ (c • (w ⨯₃ n)) = c ^ 2 * ((w ⨯₃ n) ⬝ᵥ (w ⨯₃ n)) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, sq]
  have h1 : (√(c ^ 2 * ((w ⨯₃ n) ⬝ᵥ (w ⨯₃ n))))⁻¹ * c = (√((w ⨯₃ n) ⬝ᵥ (w ⨯₃ n)))⁻¹ := by
    rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ hc.ne', mul_one]
  simp only [canonicalRows, e, hd]
  simp only [map_smul, LinearMap.smul_apply, smul_smul, h1]
  congr 4
  field_simp

/-- **Canonical rows are determined** by what they kill, their values on the normal vector and
the orientation. -/
theorem IsCanonicalRows.eq_canonicalRows {r : Fin 2 → Fin 3 → ℝ} (hr : IsCanonicalRows r)
    (hw : ∀ j, r j ⬝ᵥ w = 0) (hn₀ : r 0 ⬝ᵥ n = 0) (hn₁ : r 1 ⬝ᵥ n = -1) {t : ℝ} (ht : 0 < t)
    (hcross : r 0 ⨯₃ r 1 = t • w) : r = canonicalRows w n := by
  have hs := isCanonicalRows_canonicalRows h
  obtain ⟨g₀, g₁⟩ := canonicalRows_dot_normal h
  have gw := canonicalRows_dot_direction (w := w) (n := n)
  obtain ⟨t', ht', hcross'⟩ := canonicalRows_cross h
  -- both first rows are multiples of the cross product
  have hspan : ∀ {a : Fin 3 → ℝ}, a ⬝ᵥ w = 0 → a ⬝ᵥ n = 0 →
      ∃ s : ℝ, s • (w ⨯₃ n) = a := fun ha hb =>
    exists_smul_cross_eq h (by rw [dotProduct_comm, ha]) (by rw [dotProduct_comm, hb])
  obtain ⟨s, hs0⟩ := hspan (hw 0) hn₀
  obtain ⟨s', hs0'⟩ := hspan (gw 0) g₀
  -- the second rows differ by a multiple of the first one
  obtain ⟨q, hq⟩ := hspan (a := r 1 - canonicalRows w n 1)
    (by rw [sub_dotProduct, hw 1, gw 1, sub_zero])
    (by rw [sub_dotProduct, hn₁, g₁, sub_self])
  have hsq : s * (s * ((w ⨯₃ n) ⬝ᵥ (w ⨯₃ n))) = 1 := by
    have := hr.1
    rwa [← hs0, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
  have hsq' : s' * (s' * ((w ⨯₃ n) ⬝ᵥ (w ⨯₃ n))) = 1 := by
    have := hs.1
    rwa [← hs0', smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
  have hs0ne : s ≠ 0 := fun e => by simp [e] at hsq
  have hq0 : q = 0 := by
    have h01 := hr.2
    have h01' := hs.2
    rw [← hs0, smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right hs0ne] at h01
    have hs0ne' : s' ≠ 0 := fun e => by simp [e] at hsq'
    rw [← hs0', smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right hs0ne'] at h01'
    have := congrArg ((w ⨯₃ n) ⬝ᵥ ·) hq
    simpa [dotProduct_sub, h01, h01', (dotProduct_self_pos h).ne'] using this
  have h1 : r 1 = canonicalRows w n 1 := sub_eq_zero.1 (by rw [← hq, hq0, zero_smul])
  have hw0 : w ≠ 0 := fun e => h (by rw [e, map_zero, LinearMap.zero_apply])
  have hss : t * s' = t' * s := by
    have e₁ : s • ((w ⨯₃ n) ⨯₃ canonicalRows w n 1) = t • w := by
      rw [← LinearMap.smul_apply, ← map_smul, hs0, ← h1, hcross]
    have e₂ : s' • ((w ⨯₃ n) ⨯₃ canonicalRows w n 1) = t' • w := by
      rw [← LinearMap.smul_apply, ← map_smul, hs0', hcross']
    refine smul_left_injective ℝ hw0 ?_
    show (t * s') • w = (t' * s) • w
    rw [mul_comm t, mul_comm t', mul_smul, mul_smul, ← e₁, ← e₂, smul_comm]
  have hs_eq : s = s' := by
    have hsign : s * s' * t' = t * (s' * s') := by linear_combination -s' * hss
    have hss0 : 0 < s * s' := by
      nlinarith [mul_pos ht (mul_self_pos.2 (fun e => by simp [e] at hsq' : s' ≠ 0)), ht']
    have h2 : (s - s') * (s + s') * ((w ⨯₃ n) ⬝ᵥ (w ⨯₃ n)) = 0 := by
      linear_combination hsq - hsq'
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right (dotProduct_self_pos h).ne') with e | e
    · exact sub_eq_zero.1 e
    · exact absurd hss0 (by rw [eq_neg_of_add_eq_zero_left e]; nlinarith [sq_nonneg s'])
  funext j
  fin_cases j
  · exact hs0.symm.trans (by rw [hs_eq, hs0']; rfl)
  · exact h1

end

/-- The rows depend continuously on the direction and the normal vector. -/
theorem continuousOn_canonicalRows {X : Type*} [TopologicalSpace X] {s : Set X}
    {a b : X → Fin 3 → ℝ} (ha : ContinuousOn a s) (hb : ContinuousOn b s)
    (h : ∀ x ∈ s, a x ⨯₃ b x ≠ 0) : ContinuousOn (fun x => canonicalRows (a x) (b x)) s := by
  have hc := ha.crossProduct hb
  have hd : ContinuousOn (fun x => (a x ⨯₃ b x) ⬝ᵥ (a x ⨯₃ b x)) s :=
    continuousOn_finsetSum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn hc).mul ((continuous_apply i).comp_continuousOn hc)
  refine continuousOn_pi.2 fun j => ?_
  fin_cases j
  · exact (hd.sqrt.inv₀ fun x hx => (Real.sqrt_pos.2 (dotProduct_self_pos (h x hx))).ne').smul hc
  · exact ((hd.inv₀ fun x hx => (dotProduct_self_pos (h x hx)).ne').smul
      (hc.crossProduct ha)).neg

end HigherFusion.Ribbon

end
