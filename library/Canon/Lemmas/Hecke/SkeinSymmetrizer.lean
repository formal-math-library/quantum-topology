/-
Weighted sums of the positive permutation braids in the skein algebra of braids.
-/
import Canon.Lemmas.Braid.SortBraid
import Canon.Lemmas.Hecke.Symmetrizer
import Canon.Lemmas.Homfly.SkeinAlgebra
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Weighted sums of permutation braids in the skein algebra

In the skein algebra of braids on `m + 1` strands, with the relation `t σ_i - t⁻¹ σ_i⁻¹ = x`, the
rescaled generators `t σ_i` satisfy `T ^ 2 = x T + 1`.  For a scalar `c` with
`c ^ 2 = x t c + t ^ 2` the sum `∑ c ^ ℓ(π) w_π` of the classes of the positive permutation
braids is therefore an eigenvector of the multiplication by each generator, and the product of
two such sums is a multiple of the second.  A character of the algebra takes on such a sum a
value given by the generating function of the number of inversions.

## Main results

* `Homfly.SkeinAlgebra.braidSum t x c`: the sum `∑ c ^ ℓ(π) w_π`.
* `Homfly.SkeinAlgebra.ofBraid_σ_mul_braidSum`, `Homfly.SkeinAlgebra.braidSum_mul_ofBraid_σ`:
  the eigenvector equations.
* `Homfly.SkeinAlgebra.braidSum_mul_braidSum`: the product of two sums.
* `Homfly.SkeinAlgebra.algHom_braidSum`: the value of a character.
* `QuantumGroup.prod_sum_sq_pow`: the product of the sums `1 + v² + ⋯ + v^{2j}` for `j < n` is
  `v ^ (n choose 2)` times the quantum factorial `[n]!`.
* `QuantumGroup.qFactorial_ne_zero_iff_lt`: when `v ^ 2` is a primitive root of unity of order
  `ℓ ≥ 2`, the quantum factorial `[n]!` is not zero exactly when `n < ℓ`.
-/

open Finset

namespace Garside.Perm

/-- The lift of a permutation to a monoid in which all the elements `σ i` are the same element
`a` is the power of `a` with the number of inversions as exponent. -/
theorem permBraid_const {m : ℕ} {M : Type*} [Monoid M] (a : M) (π : Equiv.Perm (Fin (m + 1))) :
    permBraid (fun _ : Fin m => a) π = a ^ invCount π := by
  have hσ : BraidRel fun _ : Fin m => a := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  obtain ⟨w, rfl, hw⟩ := exists_isReduced π
  rw [permBraid_wordPerm hσ hw, hw, List.map_const', List.prod_replicate]

end Garside.Perm

namespace QuantumGroup

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- The sum `1 + v² + ⋯ + v^{2j}` is `v ^ j` times the quantum integer `[j + 1]`. -/
theorem sum_sq_pow (j : ℕ) :
    ∑ i ∈ range (j + 1), ((v : R) ^ 2) ^ i = (v : R) ^ j * qInt v ((j : ℤ) + 1) := by
  have h := qInt_natCast v (j + 1)
  push_cast at h
  rw [h, mul_sum, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ j := by
    have := mem_range.1 hi
    omega
  have e : (v : R) ^ j = ((v ^ (j : ℤ) : Rˣ) : R) := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
  have e2 : ((v : R) ^ 2) ^ (j + 1 - 1 - i) = ((v ^ (2 * ((j : ℤ) - i)) : Rˣ) : R) := by
    rw [← pow_mul, ← Units.val_pow_eq_pow_val, ← zpow_natCast]
    exact val_zpow_congr v (by push_cast [Nat.cast_sub hi', Nat.add_sub_cancel]; ring)
  rw [e, e2, ← Units.val_mul, ← zpow_add]
  exact val_zpow_congr v (by ring)

/-- The product of the sums `1 + v² + ⋯ + v^{2j}` for `j < n` is `v ^ (n choose 2)` times the
quantum factorial `[n]!`. -/
theorem prod_sum_sq_pow (n : ℕ) :
    ∏ j ∈ range n, ∑ i ∈ range (j + 1), ((v : R) ^ 2) ^ i =
      (v : R) ^ n.choose 2 * qFactorial v n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, sum_sq_pow, qFactorial_succ, Nat.choose_succ_succ',
      Nat.choose_one_right, pow_add]
    ring

/-- When `v ^ 2` is a primitive root of unity of order `ℓ ≥ 2`, the quantum factorial `[n]!` at
`v` is not zero exactly when `n < ℓ`. -/
theorem qFactorial_ne_zero_iff_lt {K : Type*} [Field K] {v : Kˣ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (h : IsPrimitiveRoot ((v : K) ^ 2) ℓ) (n : ℕ) : qFactorial v n ≠ 0 ↔ n < ℓ := by
  have hv : (v : K) - (v : K)⁻¹ ≠ 0 := by
    intro h0
    have h1 : (v : K) ^ 2 = 1 := by
      have hv0 : (v : K) ≠ 0 := v.ne_zero
      field_simp at h0
      linear_combination h0
    have := h.eq_orderOf
    rw [h1, orderOf_one] at this
    omega
  have hj : ∀ j : ℕ, qInt v ((j : ℤ) + 1) = 0 ↔ ℓ ∣ j + 1 := by
    intro j
    have e : ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [e, qInt_eq_zero_iff v hv, ← h.pow_eq_one_iff_dvd, ← Units.val_inj, Units.val_one,
      Units.val_zpow_eq_zpow_val, ← pow_mul]
    norm_cast
  rw [qFactorial, Finset.prod_ne_zero_iff]
  constructor
  · intro hall
    by_contra hn
    have hn' : ℓ ≤ n := not_lt.1 hn
    exact hall (ℓ - 1) (Finset.mem_range.2 (by omega))
      ((hj (ℓ - 1)).2 (by rw [Nat.sub_add_cancel (by omega)]))
  · intro hn k hk
    rw [Ne, hj k]
    intro hdvd
    have h1 := Nat.le_of_dvd (Nat.succ_pos k) hdvd
    have h2 := Finset.mem_range.1 hk
    omega

end QuantumGroup

namespace Homfly.SkeinAlgebra

open Garside.Perm

variable {K : Type*} [Field K] (t x : K) {m : ℕ}

/-- The sum `∑ c ^ ℓ(π) w_π` in the skein algebra of braids on `m + 1` strands, over all
permutations `π` of the strands: `w_π` is the class of the positive permutation braid of `π` and
`ℓ(π)` is the number of inversions of `π`. -/
noncomputable def braidSum (c : K) : SkeinAlgebra K t x (m + 1) :=
  ∑ π : Equiv.Perm (Fin (m + 1)), c ^ invCount π •
    ofBraid t x (permBraid (fun i : Fin m => Braid.BraidGroup.σ (n := m + 1) i) π)

/-- On one strand the sum is `1`. -/
theorem braidSum_one_strand (c : K) : (braidSum t x c : SkeinAlgebra K t x 1) = 1 := by
  have hsub : ∀ π : Equiv.Perm (Fin (0 + 1)), π = 1 := fun π =>
    Equiv.ext fun a => Subsingleton.elim (α := Fin 1) _ _
  rw [braidSum, Fintype.sum_eq_single (1 : Equiv.Perm (Fin (0 + 1)))
    (fun π h => absurd (hsub π) h), permBraid_one (Braid.braidRel_σ 0), invCount_one, pow_zero,
    one_smul, map_one]

/-- On two strands the sum is `1 + c σ`. -/
theorem braidSum_two_strands (c : K) :
    (braidSum t x c : SkeinAlgebra K t x 2) =
      1 + c • ofBraid t x (Braid.BraidGroup.σ (n := 2) 0) := by
  have h1 : (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) = adjSwap (0 : Fin 1) := rfl
  rw [braidSum, sum_perm_fin_two, permBraid_one (Braid.braidRel_σ 1), invCount_one, pow_zero,
    one_smul, map_one, h1, permBraid_adjSwap (Braid.braidRel_σ 1), invCount_adjSwap, pow_one]

/-- The classes of the Artin generators satisfy the braid relations. -/
theorem braidRel_ofBraid_σ :
    BraidRel fun i : Fin m => (ofBraid t x (Braid.BraidGroup.σ (n := m + 1) i) :
      SkeinAlgebra K t x (m + 1)) :=
  ⟨fun i j h => by rw [← map_mul, ← map_mul, (Braid.braidRel_σ m).comm i j h],
    fun i j h => by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, (Braid.braidRel_σ m).braid i j h]⟩

/-- The rescaled classes `t σ_i` of the Artin generators satisfy `T * T = x T + 1`. -/
theorem smul_ofBraid_σ_mul_self (ht : t ≠ 0) (i : Fin m) :
    (t • ofBraid t x (Braid.BraidGroup.σ (n := m + 1) i)) *
        (t • ofBraid t x (Braid.BraidGroup.σ (n := m + 1) i)) =
      x • (t • ofBraid t x (Braid.BraidGroup.σ (n := m + 1) i)) +
        (1 : SkeinAlgebra K t x (m + 1)) := by
  have h := ofBraid_σ_mul_self (k := m + 1) t x ht i
  rw [smul_mul_smul_comm, h, smul_add, smul_smul, smul_smul, smul_smul]
  congr 1
  · congr 1
    field_simp
  · have : t * t * (t⁻¹ * t⁻¹) = 1 := by field_simp
    rw [this, one_smul]

/-- The sum `braidSum t x c` is the weighted sum of the lifts of all permutations for the
rescaled classes `t σ_i`, with the weight `c t⁻¹`. -/
theorem braidSum_eq_permSum (ht : t ≠ 0) (c : K) :
    (braidSum t x c : SkeinAlgebra K t x (m + 1)) =
      permSum (fun i : Fin m => t • ofBraid t x (Braid.BraidGroup.σ (n := m + 1) i))
        (c * t⁻¹) := by
  refine sum_congr rfl fun π _ => ?_
  rw [permBraid_smul (braidRel_ofBraid_σ t x) t π, map_permBraid (Braid.braidRel_σ m), smul_smul,
    ← mul_pow, mul_assoc, inv_mul_cancel₀ ht, mul_one]

variable {t x}

/-- The condition `c * c = x * (t * c) + t * t` on a weight `c` says that `c t⁻¹` is a root of
the quadratic relation of the rescaled generators. -/
theorem weight_mul_inv (ht : t ≠ 0) {c : K} (hc : c * c = x * (t * c) + t * t) :
    c * t⁻¹ * (c * t⁻¹) = x * (c * t⁻¹) + 1 := by
  field_simp
  linear_combination hc

/-- If `c * c = x * (t * c) + t * t`, the sum `braidSum t x c` is an eigenvector of the left
multiplication by the class of each Artin generator, for the eigenvalue `c t⁻²`. -/
theorem ofBraid_σ_mul_braidSum (ht : t ≠ 0) {c : K} (hc : c * c = x * (t * c) + t * t)
    (i : Fin m) :
    ofBraid t x (Braid.BraidGroup.σ (n := m + 1) i) * braidSum t x c =
      (c * t⁻¹ * t⁻¹) • braidSum t x c := by
  have h := gen_mul_permSum ((braidRel_ofBraid_σ t x).smul t)
    (fun i => smul_ofBraid_σ_mul_self t x ht i) (weight_mul_inv ht hc) i
  rw [← braidSum_eq_permSum t x ht c] at h
  have h2 := congrArg (fun y => t⁻¹ • y) h
  simp only [smul_mul_assoc, smul_smul, inv_mul_cancel₀ ht, one_smul] at h2
  rw [h2]
  congr 1
  ring

/-- If `c * c = x * (t * c) + t * t`, the sum `braidSum t x c` is an eigenvector of the right
multiplication by the class of each Artin generator, for the eigenvalue `c t⁻²`. -/
theorem braidSum_mul_ofBraid_σ (ht : t ≠ 0) {c : K} (hc : c * c = x * (t * c) + t * t)
    (i : Fin m) :
    braidSum t x c * ofBraid t x (Braid.BraidGroup.σ (n := m + 1) i) =
      (c * t⁻¹ * t⁻¹) • braidSum t x c := by
  have h := permSum_mul_gen ((braidRel_ofBraid_σ t x).smul t)
    (fun i => smul_ofBraid_σ_mul_self t x ht i) (weight_mul_inv ht hc) i
  rw [← braidSum_eq_permSum t x ht c] at h
  have h2 := congrArg (fun y => t⁻¹ • y) h
  simp only [mul_smul_comm, smul_smul, inv_mul_cancel₀ ht, one_smul] at h2
  rw [h2]
  congr 1
  ring

/-- The product of two of the sums, for weights `c` and `c'` with
`c' * c' = x * (t * c') + t * t`, is the second sum times the value at `c c' t⁻²` of the
generating function of the number of inversions. -/
theorem braidSum_mul_braidSum (ht : t ≠ 0) (c : K) {c' : K}
    (hc' : c' * c' = x * (t * c') + t * t) :
    (braidSum t x c * braidSum t x c' : SkeinAlgebra K t x (m + 1)) =
      (∏ j ∈ range (m + 1), ∑ i ∈ range (j + 1), (c * t⁻¹ * (c' * t⁻¹)) ^ i) •
        braidSum t x c' := by
  rw [braidSum_eq_permSum t x ht c, braidSum_eq_permSum t x ht c',
    permSum_mul_permSum ((braidRel_ofBraid_σ t x).smul t)
      (fun i => smul_ofBraid_σ_mul_self t x ht i) _ (weight_mul_inv ht hc'), sum_pow_invCount]

/-- A homomorphism of algebras from the skein algebra to the field of scalars that sends the
class of every Artin generator to `r` sends the sum `braidSum t x c` to the value at `c r` of the
generating function of the number of inversions. -/
theorem algHom_braidSum (χ : SkeinAlgebra K t x (m + 1) →ₐ[K] K) {r : K}
    (hχ : ∀ i : Fin m, χ (ofBraid t x (Braid.BraidGroup.σ (n := m + 1) i)) = r) (c : K) :
    χ (braidSum t x c) = ∏ j ∈ range (m + 1), ∑ i ∈ range (j + 1), (c * r) ^ i := by
  rw [← sum_pow_invCount, braidSum, map_sum]
  refine sum_congr rfl fun π _ => ?_
  have h := map_permBraid (Braid.braidRel_σ m) ((χ : _ →* K).comp (ofBraid t x)) π
  have h2 : (fun i : Fin m => ((χ : _ →* K).comp (ofBraid t x))
      (Braid.BraidGroup.σ (n := m + 1) i)) = fun _ => r := funext hχ
  rw [h2, permBraid_const] at h
  rw [map_smul, smul_eq_mul, mul_pow]
  congr 1

/-! ### The relation `ξ σ_i - ξ⁻¹ σ_i⁻¹ = s - s⁻¹` -/

variable {ξ s : K}

/-- The weight `ξ s` satisfies the condition of the eigenvector equations for the relation
`ξ σ_i - ξ⁻¹ σ_i⁻¹ = s - s⁻¹`. -/
theorem weight_mul_self (hξ : ξ ≠ 0) (hs : s ≠ 0) :
    ξ * s * (ξ * s) = (s - s⁻¹) * (ξ * (ξ * s)) + ξ * ξ := by
  field_simp
  ring

/-- The weight `-(ξ s⁻¹)` satisfies the condition of the eigenvector equations for the relation
`ξ σ_i - ξ⁻¹ σ_i⁻¹ = s - s⁻¹`. -/
theorem neg_weight_mul_self (hξ : ξ ≠ 0) (hs : s ≠ 0) :
    -(ξ * s⁻¹) * -(ξ * s⁻¹) = (s - s⁻¹) * (ξ * -(ξ * s⁻¹)) + ξ * ξ := by
  field_simp
  ring

/-- The sum with the weight `ξ s` is an eigenvector of the left multiplication by the class of
each Artin generator, for the eigenvalue `s ξ⁻¹`. -/
theorem ofBraid_σ_mul_braidSum_weight (hξ : ξ ≠ 0) (hs : s ≠ 0) (i : Fin m) :
    ofBraid ξ (s - s⁻¹) (Braid.BraidGroup.σ (n := m + 1) i) * braidSum ξ (s - s⁻¹) (ξ * s) =
      (s * ξ⁻¹) • braidSum ξ (s - s⁻¹) (ξ * s) := by
  rw [ofBraid_σ_mul_braidSum hξ (weight_mul_self hξ hs) i]
  congr 1
  field_simp

/-- The sum with the weight `ξ s` is an eigenvector of the right multiplication by the class of
each Artin generator, for the eigenvalue `s ξ⁻¹`. -/
theorem braidSum_weight_mul_ofBraid_σ (hξ : ξ ≠ 0) (hs : s ≠ 0) (i : Fin m) :
    braidSum ξ (s - s⁻¹) (ξ * s) * ofBraid ξ (s - s⁻¹) (Braid.BraidGroup.σ (n := m + 1) i) =
      (s * ξ⁻¹) • braidSum ξ (s - s⁻¹) (ξ * s) := by
  rw [braidSum_mul_ofBraid_σ hξ (weight_mul_self hξ hs) i]
  congr 1
  field_simp

/-- The sum with the weight `-(ξ s⁻¹)` is an eigenvector of the left multiplication by the class
of each Artin generator, for the eigenvalue `-(s ξ)⁻¹`. -/
theorem ofBraid_σ_mul_braidSum_neg_weight (hξ : ξ ≠ 0) (hs : s ≠ 0) (i : Fin m) :
    ofBraid ξ (s - s⁻¹) (Braid.BraidGroup.σ (n := m + 1) i) *
        braidSum ξ (s - s⁻¹) (-(ξ * s⁻¹)) =
      (-(s * ξ)⁻¹) • braidSum ξ (s - s⁻¹) (-(ξ * s⁻¹)) := by
  rw [ofBraid_σ_mul_braidSum hξ (neg_weight_mul_self hξ hs) i]
  congr 1
  field_simp

/-- The sum with the weight `-(ξ s⁻¹)` is an eigenvector of the right multiplication by the
class of each Artin generator, for the eigenvalue `-(s ξ)⁻¹`. -/
theorem braidSum_neg_weight_mul_ofBraid_σ (hξ : ξ ≠ 0) (hs : s ≠ 0) (i : Fin m) :
    braidSum ξ (s - s⁻¹) (-(ξ * s⁻¹)) *
        ofBraid ξ (s - s⁻¹) (Braid.BraidGroup.σ (n := m + 1) i) =
      (-(s * ξ)⁻¹) • braidSum ξ (s - s⁻¹) (-(ξ * s⁻¹)) := by
  rw [braidSum_mul_ofBraid_σ hξ (neg_weight_mul_self hξ hs) i]
  congr 1
  field_simp

/-- The square of the sum with the weight `ξ s` is the sum times `s ^ (n choose 2) [n]!`, where
`n = m + 1` is the number of strands and `[n]!` is the quantum factorial at `s`. -/
theorem braidSum_weight_mul_self (hξ : ξ ≠ 0) (hs : s ≠ 0) :
    (braidSum ξ (s - s⁻¹) (ξ * s) * braidSum ξ (s - s⁻¹) (ξ * s) :
        SkeinAlgebra K ξ (s - s⁻¹) (m + 1)) =
      (s ^ (m + 1).choose 2 * QuantumGroup.qFactorial (Units.mk0 s hs) (m + 1)) •
        braidSum ξ (s - s⁻¹) (ξ * s) := by
  have h := QuantumGroup.prod_sum_sq_pow (Units.mk0 s hs) (m + 1)
  rw [Units.val_mk0] at h
  have e : ξ * s * ξ⁻¹ * (ξ * s * ξ⁻¹) = s ^ 2 := by
    field_simp
  rw [braidSum_mul_braidSum hξ _ (weight_mul_self hξ hs), e, h]

/-- The square of the sum with the weight `-(ξ s⁻¹)` is the sum times
`s⁻¹ ^ (n choose 2) [n]!`, where `n = m + 1` is the number of strands and `[n]!` is the quantum
factorial at `s`. -/
theorem braidSum_neg_weight_mul_self (hξ : ξ ≠ 0) (hs : s ≠ 0) :
    (braidSum ξ (s - s⁻¹) (-(ξ * s⁻¹)) * braidSum ξ (s - s⁻¹) (-(ξ * s⁻¹)) :
        SkeinAlgebra K ξ (s - s⁻¹) (m + 1)) =
      (s⁻¹ ^ (m + 1).choose 2 * QuantumGroup.qFactorial (Units.mk0 s hs) (m + 1)) •
        braidSum ξ (s - s⁻¹) (-(ξ * s⁻¹)) := by
  have h := QuantumGroup.prod_sum_sq_pow (Units.mk0 s hs)⁻¹ (m + 1)
  rw [QuantumGroup.qFactorial_inv, Units.val_inv_eq_inv_val, Units.val_mk0] at h
  have e : -(ξ * s⁻¹) * ξ⁻¹ * (-(ξ * s⁻¹) * ξ⁻¹) = s⁻¹ ^ 2 := by
    field_simp
  rw [braidSum_mul_braidSum hξ _ (neg_weight_mul_self hξ hs), e, h]

/-- On at least two strands the product of the sum with the weight `ξ s` and the sum with the
weight `-(ξ s⁻¹)` is zero. -/
theorem braidSum_weight_mul_braidSum_neg_weight (hξ : ξ ≠ 0) (hs : s ≠ 0) (hm : 1 ≤ m) :
    (braidSum ξ (s - s⁻¹) (ξ * s) * braidSum ξ (s - s⁻¹) (-(ξ * s⁻¹)) :
        SkeinAlgebra K ξ (s - s⁻¹) (m + 1)) = 0 := by
  have h : ξ * s * ξ⁻¹ * (-(ξ * s⁻¹) * ξ⁻¹) = -1 := by
    field_simp
  rw [braidSum_mul_braidSum hξ _ (neg_weight_mul_self hξ hs), h,
    ← sum_pow_invCount (-1 : K) (m + 1), sum_neg_one_pow_invCount (R := K) (by omega), zero_smul]

/-- On at least two strands the product of the sum with the weight `-(ξ s⁻¹)` and the sum with
the weight `ξ s` is zero. -/
theorem braidSum_neg_weight_mul_braidSum_weight (hξ : ξ ≠ 0) (hs : s ≠ 0) (hm : 1 ≤ m) :
    (braidSum ξ (s - s⁻¹) (-(ξ * s⁻¹)) * braidSum ξ (s - s⁻¹) (ξ * s) :
        SkeinAlgebra K ξ (s - s⁻¹) (m + 1)) = 0 := by
  have h : -(ξ * s⁻¹) * ξ⁻¹ * (ξ * s * ξ⁻¹) = -1 := by
    field_simp
  rw [braidSum_mul_braidSum hξ _ (weight_mul_self hξ hs), h, ← sum_pow_invCount (-1 : K) (m + 1),
    sum_neg_one_pow_invCount (R := K) (by omega), zero_smul]

/-- A character with the value `s ξ⁻¹` on the classes of the Artin generators takes the value
`s ^ (n choose 2) [n]!` on the sum with the weight `ξ s`. -/
theorem algHom_braidSum_weight (hξ : ξ ≠ 0) (hs : s ≠ 0)
    (χ : SkeinAlgebra K ξ (s - s⁻¹) (m + 1) →ₐ[K] K)
    (hχ : ∀ i : Fin m, χ (ofBraid ξ (s - s⁻¹) (Braid.BraidGroup.σ (n := m + 1) i)) = s * ξ⁻¹) :
    χ (braidSum ξ (s - s⁻¹) (ξ * s)) =
      s ^ (m + 1).choose 2 * QuantumGroup.qFactorial (Units.mk0 s hs) (m + 1) := by
  have h := QuantumGroup.prod_sum_sq_pow (Units.mk0 s hs) (m + 1)
  rw [Units.val_mk0] at h
  have e : ξ * s * (s * ξ⁻¹) = s ^ 2 := by
    field_simp
  rw [algHom_braidSum χ hχ, e, h]

/-- A character with the value `-(s ξ)⁻¹` on the classes of the Artin generators takes the value
`s⁻¹ ^ (n choose 2) [n]!` on the sum with the weight `-(ξ s⁻¹)`. -/
theorem algHom_braidSum_neg_weight (hξ : ξ ≠ 0) (hs : s ≠ 0)
    (χ : SkeinAlgebra K ξ (s - s⁻¹) (m + 1) →ₐ[K] K)
    (hχ : ∀ i : Fin m,
      χ (ofBraid ξ (s - s⁻¹) (Braid.BraidGroup.σ (n := m + 1) i)) = -(s * ξ)⁻¹) :
    χ (braidSum ξ (s - s⁻¹) (-(ξ * s⁻¹))) =
      s⁻¹ ^ (m + 1).choose 2 * QuantumGroup.qFactorial (Units.mk0 s hs) (m + 1) := by
  have h := QuantumGroup.prod_sum_sq_pow (Units.mk0 s hs)⁻¹ (m + 1)
  rw [QuantumGroup.qFactorial_inv, Units.val_inv_eq_inv_val, Units.val_mk0] at h
  have e : -(ξ * s⁻¹) * -(s * ξ)⁻¹ = s⁻¹ ^ 2 := by
    field_simp
  rw [algHom_braidSum χ hχ, e, h]

/-- On at least two strands a character with the value `-(s ξ)⁻¹` on the classes of the Artin
generators vanishes on the sum with the weight `ξ s`. -/
theorem algHom_braidSum_weight_eq_zero (hξ : ξ ≠ 0) (hs : s ≠ 0) (hm : 1 ≤ m)
    (χ : SkeinAlgebra K ξ (s - s⁻¹) (m + 1) →ₐ[K] K)
    (hχ : ∀ i : Fin m,
      χ (ofBraid ξ (s - s⁻¹) (Braid.BraidGroup.σ (n := m + 1) i)) = -(s * ξ)⁻¹) :
    χ (braidSum ξ (s - s⁻¹) (ξ * s)) = 0 := by
  have h : ξ * s * -(s * ξ)⁻¹ = -1 := by
    field_simp
  rw [algHom_braidSum χ hχ, h, ← sum_pow_invCount (-1 : K) (m + 1),
    sum_neg_one_pow_invCount (R := K) (by omega)]

/-- On at least two strands a character with the value `s ξ⁻¹` on the classes of the Artin
generators vanishes on the sum with the weight `-(ξ s⁻¹)`. -/
theorem algHom_braidSum_neg_weight_eq_zero (hξ : ξ ≠ 0) (hs : s ≠ 0) (hm : 1 ≤ m)
    (χ : SkeinAlgebra K ξ (s - s⁻¹) (m + 1) →ₐ[K] K)
    (hχ : ∀ i : Fin m, χ (ofBraid ξ (s - s⁻¹) (Braid.BraidGroup.σ (n := m + 1) i)) = s * ξ⁻¹) :
    χ (braidSum ξ (s - s⁻¹) (-(ξ * s⁻¹))) = 0 := by
  have h : -(ξ * s⁻¹) * (s * ξ⁻¹) = -1 := by
    field_simp
  rw [algHom_braidSum χ hχ, h, ← sum_pow_invCount (-1 : K) (m + 1),
    sum_neg_one_pow_invCount (R := K) (by omega)]

end Homfly.SkeinAlgebra
