/-
The pivot trace of the symmetrisers of the Hecke algebra at a root of unity.
-/
import Canon.Lemmas.Hecke.Induced
import Canon.Lemmas.Hecke.LimitLift
import Canon.Lemmas.Hecke.PivotTrace
import Mathlib.Algebra.Field.GeomSum
import Mathlib.GroupTheory.OrderOfElement

/-!
# The pivot trace of a symmetriser

Let `y` be an element of the Hecke algebra `H_n` with `T i * y = r • y` for every generator, where
`r` is a root of the quadratic relation. Then `x * y = χ x • y` for every `x`, where `χ` is the
character of `r` (`HeckeAlgebraB.mul_eq_character_smul`). For the parameters `(t - 1, t)` and the
root `t` such elements are the multiples of the symmetriser; the file does not choose one, and
works with the property.

* `HeckeAlgebraB.Induced.gen_mul_sum_cw_mul_up`: if `e` in `H_(m+1)` absorbs the generators, so
  does the sum `∑ p, cw (m + 1) p * up m e` over the ascending words, in `H_(m+2)`;
* `HeckeAlgebraB.TensorRep.pivotTrace_sum_cw_mul_up`: the pivot trace on words in `n` letters of
  this sum is `[n] + s ^ (n + 1) (1 + t + ⋯ + t ^ m)` times the pivot trace of `e`; multiplied by
  `s ^ (n - 1)` the factor is `1 + t + ⋯ + t ^ (n + m)`;
* `HeckeAlgebraB.TensorRep.pivotTrace_eq_zero_of_forall_T_mul`: hence, if `t` has order `n + k`
  with `2 ≤ n`, the pivot trace vanishes on every element of `H_(k+1)` that absorbs the
  generators: the symmetric power `Sym^(k+1)` of the vector representation of quantum `SL_n` has
  quantum dimension zero at a root of unity of level `k`.
-/

open Finset

namespace HeckeAlgebraB

variable {R : Type*} [CommRing R] {a b : R}

section Character

variable (r : R) (hr : r * r = a * r + b)

/-- An element of the Hecke algebra that absorbs every generator on the left with the eigenvalue
`r` absorbs every element, through the character of `r`. -/
theorem mul_eq_character_smul {n : ℕ} {y : HeckeAlgebraB R a b n}
    (hy : ∀ i, T a b i * y = r • y) (x : HeckeAlgebraB R a b n) :
    x * y = character a b r hr n x • y := by
  induction x using Induced.induction_left with
  | h1 => rw [one_mul, map_one, one_smul]
  | hadd x x' hx hx' => rw [add_mul, hx, hx', map_add, add_smul]
  | hsmul c x hx => rw [smul_mul_assoc, hx, map_smul, smul_eq_mul, mul_smul]
  | hmul i x hx =>
    rw [mul_assoc, hx, mul_smul_comm, hy, map_mul, character_T, smul_smul, mul_comm]

namespace Induced

/-- The character of a root on a generator with a natural-number index. -/
theorem character_gen {m i : ℕ} (h : i < m) :
    character a b r hr (m + 1) (gen m i) = r := by
  rw [gen_of_lt h, character_T]

/-- The character of a root on an ascending word is a power of the root. -/
theorem character_cw (m p : ℕ) : character a b r hr (m + 1) (cw m p) = r ^ (m - p) := by
  obtain ⟨d, hd⟩ : ∃ d, d = m - p := ⟨_, rfl⟩
  induction d generalizing p with
  | zero => rw [cw_of_le (by omega), map_one, ← hd, pow_zero]
  | succ d ih =>
    rw [cw_of_lt (by omega), map_mul, character_gen r hr (by omega), ih (p + 1) (by omega), ← hd,
      pow_succ', show m - (p + 1) = d by omega]

/-- The characters of a root are compatible with the one-step tower maps. -/
theorem character_up (m : ℕ) (x : HeckeAlgebraB R a b (m + 1)) :
    character a b r hr (m + 1 + 1) (up m x) = character a b r hr (m + 1) x :=
  familyLift_incl a b _ _ _ _ (Nat.le_succ (m + 1)) x

end Induced

end Character

namespace Induced

variable {t : R}

/-- If an element of the Hecke algebra with parameters `(t - 1, t)` and `m` generators absorbs
every generator on the left with the eigenvalue `t`, then so does the sum of its images under the
ascending words, in the algebra with `m + 1` generators. -/
theorem gen_mul_sum_cw_mul_up {m : ℕ} {e : HeckeAlgebraB R (t - 1) t (m + 1)}
    (he : ∀ i, i < m → gen m i * e = t • e) {j : ℕ} (hj : j ≤ m) :
    gen (m + 1) j * ∑ p ∈ range (m + 2), cw (m + 1) p * up m e =
      t • ∑ p ∈ range (m + 2), cw (m + 1) p * up m e := by
  have h := Phi_Lraw hj fun _ : ℕ => e
  rw [Phi_apply, Phi_apply] at h
  rw [← h, smul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hp' : p < m + 2 := mem_range.1 hp
  rw [← mul_smul_comm, ← map_smul]
  congr 2
  rcases lt_trichotomy p j with h1 | rfl | h1
  · rw [Lraw_lt h1, he _ (by omega)]
  · rw [Lraw_self, sub_smul, one_smul, sub_add_cancel]
  · rcases Nat.lt_or_ge (j + 1) p with h2 | h2
    · rw [Lraw_gt h2, he _ (by omega)]
    · obtain rfl : p = j + 1 := by omega
      rw [Lraw_succ]

/-- The character of `t` on the sum of the images of an element under the ascending words. -/
theorem character_sum_cw_mul_up (hr : t * t = (t - 1) * t + t) (m : ℕ)
    (e : HeckeAlgebraB R (t - 1) t (m + 1)) :
    character (t - 1) t t hr (m + 1 + 1) (∑ p ∈ range (m + 2), cw (m + 1) p * up m e) =
      (∑ k ∈ range (m + 2), t ^ k) * character (t - 1) t t hr (m + 1) e := by
  rw [map_sum, sum_mul, ← sum_range_reflect]
  refine sum_congr rfl fun p hp => ?_
  have hp' : p < m + 2 := mem_range.1 hp
  rw [map_mul, character_cw, character_up]
  congr 2
  omega

/-- Over a domain in which the quantum integers `1 + t + ⋯ + t ^ j`, `j ≤ m`, do not vanish, the
Hecke algebra with parameters `(t - 1, t)` and `m` generators has an element that absorbs every
generator on the left with the eigenvalue `t` and on which the character of `t` does not vanish:
a multiple of the symmetriser. -/
theorem exists_forall_T_mul [IsDomain R] (hr : t * t = (t - 1) * t + t) (m : ℕ)
    (h : ∀ j, j ≤ m → ∑ k ∈ range (j + 1), t ^ k ≠ 0) :
    ∃ e : HeckeAlgebraB R (t - 1) t (m + 1),
      (∀ i, T (t - 1) t i * e = t • e) ∧ character (t - 1) t t hr (m + 1) e ≠ 0 := by
  induction m with
  | zero => exact ⟨1, fun i => i.elim0, by rw [map_one]; exact one_ne_zero⟩
  | succ m ih =>
    obtain ⟨e, he, hχ⟩ := ih fun j hj => h j (by omega)
    refine ⟨∑ p ∈ range (m + 2), cw (m + 1) p * up m e, fun i => ?_, ?_⟩
    · have hi : (i : ℕ) < m + 1 := i.2
      have h1 := gen_mul_sum_cw_mul_up (e := e) (fun i hi => by rw [gen_of_lt hi]; exact he _)
        (j := i) (by omega)
      rwa [gen_of_lt hi] at h1
    · rw [character_sum_cw_mul_up]
      exact mul_ne_zero (h (m + 1) le_rfl) hχ

end Induced

namespace TensorRep

open Induced

variable {K : Type*} [Field K] (n : ℕ) (t s : K) (hs : s * s = t)

/-- The sum of the pivot weights of `n` letters, multiplied by `s ^ (n - 1)`, is the quantum
integer `1 + t + ⋯ + t ^ (n - 1)` for `t = s * s`. -/
theorem pow_mul_sum_pivotWt (hs : s * s = t) (hs0 : s ≠ 0) :
    s ^ (n - 1) * ∑ i, pivotWt s n i = ∑ k ∈ range n, t ^ k := by
  rw [mul_sum, ← sum_range_reflect, ← Fin.sum_univ_eq_sum_range (fun j => t ^ (n - 1 - j))]
  refine sum_congr rfl fun i _ => ?_
  have hi : (i : ℕ) + 1 ≤ n := i.isLt
  have h1 : s ^ (n - 1) = s ^ (n - 1 - (i : ℕ)) * s ^ (i : ℕ) := by
    rw [← pow_add]
    congr 1
    omega
  have h2 : s ^ (i : ℕ) ≠ 0 := pow_ne_zero _ hs0
  rw [pivotWt, h1, ← hs, mul_pow]
  field_simp

/-- For two elements of the Hecke algebra that absorb the generators on the left with the
eigenvalue `t`, the character of `t` on one times the pivot trace of the other is symmetric in
the two. -/
theorem character_mul_pivotTrace_comm (hr : t * t = (t - 1) * t + t) {m : ℕ}
    {y y' : HeckeAlgebraB K (t - 1) t m} (hy : ∀ i, T (t - 1) t i * y = t • y)
    (hy' : ∀ i, T (t - 1) t i * y' = t • y') :
    character (t - 1) t t hr m y * pivotTrace n t s hs m y' =
      character (t - 1) t t hr m y' * pivotTrace n t s hs m y := by
  have h1 : pivotTrace n t s hs m (y * y') =
      character (t - 1) t t hr m y * pivotTrace n t s hs m y' := by
    rw [mul_eq_character_smul t hr hy', map_smul, smul_eq_mul]
  have h2 : pivotTrace n t s hs m (y' * y) =
      character (t - 1) t t hr m y' * pivotTrace n t s hs m y := by
    rw [mul_eq_character_smul t hr hy, map_smul, smul_eq_mul]
  rw [← h1, ← h2, pivotTrace_mul_comm]

/-- The pivot trace of the sum of the images under the ascending words of an element `e` that
absorbs the generators on the left with the eigenvalue `t`: the pivot trace of `e` times
`[n] + s ^ (n + 1) (1 + t + ⋯ + t ^ m)`, where `[n]` is the sum of the pivot weights. -/
theorem pivotTrace_sum_cw_mul_up (hs0 : s ≠ 0) {m : ℕ} {e : HeckeAlgebraB K (t - 1) t (m + 1)}
    (he : ∀ i, T (t - 1) t i * e = t • e) :
    pivotTrace n t s hs (m + 1 + 1) (∑ p ∈ range (m + 2), cw (m + 1) p * up m e) =
      ((∑ i, pivotWt s n i) + s ^ (n + 1) * ∑ k ∈ range (m + 1), t ^ k) *
        pivotTrace n t s hs (m + 1) e := by
  have hr : t * t = (t - 1) * t + t := by ring
  rw [sum_range_succ, map_add, cw_of_le le_rfl, one_mul, map_sum, add_comm, add_mul]
  congr 1
  · exact pivotTrace_incl n t s hs e
  · rw [← sum_range_reflect (fun k => t ^ k) (m + 1), mul_sum, sum_mul]
    refine sum_congr rfl fun p hp => ?_
    have hp' : p < m + 1 := mem_range.1 hp
    rw [cw_succ_eq (by omega), pivotTrace_mul_comm, ← mul_assoc, ← map_mul,
      gen_of_lt (Nat.lt_succ_self m)]
    refine (pivotTrace_incl_mul_T n t s hs hs0 (e * cw m p)).trans ?_
    rw [pivotTrace_mul_comm, mul_eq_character_smul t hr he, character_cw, map_smul, smul_eq_mul,
      Nat.add_sub_cancel, mul_assoc]

/-- **The pivot trace of a symmetriser at a root of unity.** Let `t = s * s` with
`1 + t + ⋯ + t ^ (n + k - 1) = 0` and `1 + t + ⋯ + t ^ j ≠ 0` for `j ≤ k`. Then the pivot trace
on the words of length `k + 1` in `n` letters vanishes on every element of the Hecke algebra
that absorbs the generators on the left with the eigenvalue `t`. -/
theorem pivotTrace_eq_zero_of_forall_T_mul (hs0 : s ≠ 0) {k : ℕ}
    (hk : ∀ j, j ≤ k → ∑ i ∈ range (j + 1), t ^ i ≠ 0) (h0 : ∑ i ∈ range (n + k), t ^ i = 0)
    {e : HeckeAlgebraB K (t - 1) t (k + 1)} (he : ∀ i, T (t - 1) t i * e = t • e) :
    pivotTrace n t s hs (k + 1) e = 0 := by
  have hr : t * t = (t - 1) * t + t := by ring
  have hsn : s ^ (n - 1) ≠ 0 := pow_ne_zero _ hs0
  cases k with
  | zero =>
    obtain ⟨c, rfl⟩ := eq_algebraMap_of_one_strand e
    have h1 : pivotTrace n t s hs (0 + 1) 1 = ∑ i, pivotWt s n i := by
      have h := pivotTrace_incl n t s hs (m := 0) 1
      rwa [map_one, pivotTrace_zero_one, mul_one] at h
    have hd : ∑ i, pivotWt s n i = 0 := by
      refine mul_right_injective₀ hsn ?_
      simp only
      rw [mul_zero, pow_mul_sum_pivotWt n t s hs hs0]
      simpa using h0
    rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, h1, hd, mul_zero]
  | succ m =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd (by simpa using h0) (hk m (by omega))
    obtain ⟨e0, he0, hχ0⟩ := exists_forall_T_mul hr m fun j hj => hk j (by omega)
    have hY : ∀ i, T (t - 1) t i * (∑ p ∈ range (m + 2), cw (m + 1) p * up m e0) =
        t • ∑ p ∈ range (m + 2), cw (m + 1) p * up m e0 := fun i => by
      have hi : (i : ℕ) < m + 1 := i.2
      have h1 := gen_mul_sum_cw_mul_up (e := e0) (fun i hi => by rw [gen_of_lt hi]; exact he0 _)
        (j := i) (by omega)
      rwa [gen_of_lt hi] at h1
    have hfac : (∑ i, pivotWt s n i) + s ^ (n + 1) * ∑ k ∈ range (m + 1), t ^ k = 0 := by
      refine mul_right_injective₀ hsn ?_
      simp only
      rw [mul_zero, mul_add, pow_mul_sum_pivotWt n t s hs hs0, ← mul_assoc, ← pow_add,
        show n - 1 + (n + 1) = 2 * n by omega, pow_mul, pow_two, hs, ← h0,
        sum_range_add (fun i => t ^ i) n (m + 1), mul_sum]
      simp only [pow_add]
    have h := character_mul_pivotTrace_comm n t s hs hr hY he
    rw [pivotTrace_sum_cw_mul_up n t s hs hs0 he0, hfac, zero_mul, mul_zero] at h
    refine (mul_eq_zero.1 h).resolve_left ?_
    rw [character_sum_cw_mul_up]
    exact mul_ne_zero (hk (m + 1) le_rfl) hχ0

/-- The quantum integer `1 + t + ⋯ + t ^ j` does not vanish when `j + 1` is less than the order
of `t`. -/
theorem geom_sum_ne_zero_of_lt_orderOf {t : K} {j : ℕ} (hj : j + 1 < orderOf t) :
    ∑ i ∈ range (j + 1), t ^ i ≠ 0 := fun h => by
  have h1 := mul_geom_sum t (j + 1)
  rw [h, mul_zero] at h1
  exact pow_ne_one_of_lt_orderOf (Nat.succ_ne_zero j) hj (sub_eq_zero.1 h1.symm)

/-- **The pivot trace of a symmetriser at a root of unity**, in terms of the order. If
`t = s * s` has order `n + k` with `2 ≤ n`, the pivot trace on the words of length `k + 1` in
`n` letters vanishes on every element of the Hecke algebra that absorbs the generators on the
left with the eigenvalue `t`. -/
theorem pivotTrace_eq_zero_of_orderOf (hn : 2 ≤ n) {k : ℕ} (ho : orderOf t = n + k)
    {e : HeckeAlgebraB K (t - 1) t (k + 1)} (he : ∀ i, T (t - 1) t i * e = t • e) :
    pivotTrace n t s hs (k + 1) e = 0 := by
  have ht1 : t - 1 ≠ 0 := by
    intro h
    have h1 : orderOf t = 1 := orderOf_eq_one_iff.2 (sub_eq_zero.1 h)
    omega
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hs
    rw [← hs, orderOf_zero] at ho
    omega
  refine pivotTrace_eq_zero_of_forall_T_mul n t s hs hs0
    (fun j hj => geom_sum_ne_zero_of_lt_orderOf (by omega)) ?_ he
  · have h1 := mul_geom_sum t (orderOf t)
    rw [pow_orderOf_eq_one, sub_self, ho] at h1
    exact (mul_eq_zero.1 h1).resolve_left ht1

end TensorRep

end HeckeAlgebraB
