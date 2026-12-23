/-
A retraction of the doubly thickened point onto the thickening.
-/
import Canon.Lemmas.DerivedGeometry.DeRhamLine.Thickening
import Mathlib.Algebra.Algebra.Rat

/-!
# A displacement of order `n + 2` splits

Over a `ℚ`-algebra `A` the map `e ↦ e₁ + e₂` from `A[e]/e^(n+2)` to `A[e₁, e₂]/(e₁^(n+1), e₂^2)`
has a retraction linear over `A`, since it takes `e^(n+1)` to `(n+1) e₁^n e₂`.

## Main results

* `DerivedGeometry.DeRhamLine.Thickening.exists_retraction`
-/

noncomputable section

open Polynomial

namespace DerivedGeometry.DeRhamLine.Thickening

universe u

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A] [Algebra k[X] A]
  [Algebra ℚ A]

/-- **The retraction.** -/
theorem exists_retraction (n : ℕ)
    (j : Thickening k A (n + 1 + 1) →ₐ[k] Thickening k (Thickening k A (n + 1)) 2)
    (hincl : ∀ b : A, j (algebraMap A _ b) = algebraMap (Thickening k A (n + 1))
      (Thickening k (Thickening k A (n + 1)) 2) (algebraMap A (Thickening k A (n + 1)) b))
    (heps : j (eps k A (n + 1 + 1)) = algebraMap (Thickening k A (n + 1))
      (Thickening k (Thickening k A (n + 1)) 2) (eps k A (n + 1)) +
        eps k (Thickening k A (n + 1)) 2) :
    ∃ r : Thickening k (Thickening k A (n + 1)) 2 →ₗ[k] Thickening k A (n + 1 + 1),
      (∀ b x, r (j (algebraMap A _ b) * x) =
        algebraMap A (Thickening k A (n + 1 + 1)) b * r x) ∧ ∀ x, r (j x) = x := by
  let A₁ := Thickening k A (n + 1)
  let ε₁ : Thickening k A (n + 1) := eps k A (n + 1)
  let ε : Thickening k (Thickening k A (n + 1)) 2 := eps k (Thickening k A (n + 1)) 2
  let e₀ : Thickening k A (n + 1 + 1) := eps k A (n + 1 + 1)
  let ι : A →+* Thickening k A (n + 1 + 1) := algebraMap A _
  let ι₁ : A →+* Thickening k A (n + 1) := algebraMap A _
  let ι₂ : Thickening k A (n + 1) →+* Thickening k (Thickening k A (n + 1)) 2 := algebraMap _ _
  let c (i : ℕ) (x : Thickening k A (n + 1)) : A := coeff k A (n + 1) i x
  let c' (i : ℕ) (x : Thickening k (Thickening k A (n + 1)) 2) : Thickening k A (n + 1) :=
    coeff k (Thickening k A (n + 1)) 2 i x
  let q : A := algebraMap ℚ A ((n : ℚ) + 1)⁻¹
  have hc : ∀ (b : A) (x : Thickening k (Thickening k A (n + 1)) 2) i l,
      c i (c' l (ι₂ (ι₁ b) * x)) = b * c i (c' l x) := fun b x i l ↦ by
    simp only [c, c', ι₂, ι₁]
    rw [← Algebra.smul_def, map_smul, smul_eq_mul, ← Algebra.smul_def, map_smul, smul_eq_mul]
  let r₀ : Thickening k (Thickening k A (n + 1)) 2 →+ Thickening k A (n + 1 + 1) :=
    AddMonoidHom.mk' (fun x ↦ (∑ i ∈ Finset.range (n + 1), ι (c i (c' 0 x)) * e₀ ^ i) +
      ι (q * c n (c' 1 x)) * e₀ ^ (n + 1)) fun x y ↦ by
        simp only [c, c', map_add, mul_add, add_mul, Finset.sum_add_distrib]
        abel
  have hlin : ∀ (b : A) (x : Thickening k (Thickening k A (n + 1)) 2),
      r₀ (ι₂ (ι₁ b) * x) = ι b * r₀ x := fun b x ↦ by
    simp only [r₀, AddMonoidHom.mk'_apply, hc, map_mul, mul_add, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_ <;> ring
  let r : Thickening k (Thickening k A (n + 1)) 2 →ₗ[k] Thickening k A (n + 1 + 1) :=
    { r₀ with
      map_smul' := fun t x ↦ by
        show r₀ (t • x) = t • r₀ x
        rw [Algebra.smul_def, Algebra.smul_def]
        exact hlin (algebraMap k A t) x }
  have hd : ∀ u v : Thickening k A (n + 1),
      c' 0 (ι₂ u + ι₂ v * ε) = u ∧ c' 1 (ι₂ u + ι₂ v * ε) = v := fun u v ↦ by
    have e : ∀ {i : ℕ}, i < 2 → c' i (ι₂ u + ι₂ v * ε) =
        (if i = 0 then u else 0) + (if i = 1 then v else 0) := fun {i} hi ↦ by
      have h0 := coeff_eps_pow (k := k) (A := Thickening k A (n + 1)) hi 0
      have h1 := coeff_eps_pow (k := k) (A := Thickening k A (n + 1)) hi 1
      rw [pow_zero] at h0
      rw [pow_one] at h1
      simp only [c', ι₂]
      rw [map_add, ← Algebra.smul_def v ε, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h0,
        h1]
      simp
    exact ⟨(e two_pos).trans (by simp), (e one_lt_two).trans (by simp)⟩
  have hpow : ∀ i : ℕ, (ι₂ ε₁ + ε) ^ (i + 1) =
      ι₂ (ε₁ ^ (i + 1)) + ι₂ (((i + 1 : ℕ) : Thickening k A (n + 1)) * ε₁ ^ i) * ε := fun i ↦ by
    have hsq : ε ^ 2 = 0 := eps_pow
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, ih]
      simp only [map_mul, map_pow, map_natCast]
      push_cast
      linear_combination
        (((i : Thickening k (Thickening k A (n + 1)) 2) + 1) * ι₂ ε₁ ^ i) * hsq
  have hcoef : ∀ i l : ℕ, l < n + 1 → c l (ε₁ ^ i) = if l = i then 1 else 0 :=
    fun i l hl ↦ coeff_eps_pow hl i
  have hbase : ∀ i < n + 1 + 1, r₀ ((ι₂ ε₁ + ε) ^ i) = e₀ ^ i := fun i hi ↦ by
    simp only [r₀, AddMonoidHom.mk'_apply]
    rcases i with _ | i
    · rw [pow_zero, show (1 : Thickening k (Thickening k A (n + 1)) 2) = ι₂ 1 + ι₂ 0 * ε by simp,
        (hd 1 0).1, (hd 1 0).2, show (1 : Thickening k A (n + 1)) = ε₁ ^ 0 from (pow_zero _).symm,
        show c n (0 : Thickening k A (n + 1)) = 0 from map_zero _, mul_zero, map_zero, zero_mul,
        add_zero, Finset.sum_eq_single 0 (fun l hl hl0 ↦ by
          rw [hcoef 0 l (Finset.mem_range.1 hl), if_neg hl0, map_zero, zero_mul])
        (fun h ↦ absurd (Finset.mem_range.2 n.succ_pos) h), hcoef 0 0 n.succ_pos]
      simp
    · rw [hpow, (hd _ _).1, (hd _ _).2]
      have hc1 : c n (((i + 1 : ℕ) : Thickening k A (n + 1)) * ε₁ ^ i) =
          ((i + 1 : ℕ) : A) * c n (ε₁ ^ i) := by
        simp only [c]
        rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
      rw [hc1, hcoef i n n.lt_succ_self]
      rcases eq_or_ne n i with rfl | hne
      · rw [if_pos rfl, mul_one, Finset.sum_eq_zero fun l hl ↦ by
          rw [hcoef _ l (Finset.mem_range.1 hl), if_neg (Finset.mem_range.1 hl).ne, map_zero,
            zero_mul],
          zero_add, show q * ((n + 1 : ℕ) : A) = 1 by
            rw [← map_natCast (algebraMap ℚ A), ← map_mul, Nat.cast_succ,
              inv_mul_cancel₀ n.cast_add_one_ne_zero, map_one],
          map_one, one_mul]
      · rw [if_neg hne, mul_zero, mul_zero, map_zero, zero_mul, add_zero]
        have hi' : i + 1 < n + 1 := by omega
        rw [Finset.sum_eq_single (i + 1) (fun l hl hl0 ↦ by
            rw [hcoef _ l (Finset.mem_range.1 hl), if_neg hl0, map_zero, zero_mul])
          (fun h ↦ absurd (Finset.mem_range.2 hi') h), hcoef _ _ hi', if_pos rfl, map_one, one_mul]
  refine ⟨r, fun b x ↦ ?_, fun x ↦ ?_⟩
  · rw [hincl]
    exact hlin b x
  · show r₀ (j x) = x
    conv_lhs => rw [← sum_coeff (k := k) x]
    conv_rhs => rw [← sum_coeff (k := k) x]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [map_mul, map_pow, hincl, heps]
    exact (hlin _ _).trans (congrArg (_ * ·) (hbase i (Finset.mem_range.1 hi)))

end DerivedGeometry.DeRhamLine.Thickening

end
