/-
The column elements of the Hecke algebras are the q-antisymmetrisers.
-/
import Canon.Lemmas.Hecke.Induced
import Canon.Lemmas.Hecke.SkeinSymmetrizer
import Canon.Lemmas.KazhdanWenzl.TowerColumn
import Canon.Lemmas.Links3.Hecke.AntisymmetriserUnique

/-!
# The column elements of the Hecke algebras

The proofs on towers of algebras use elements of the Hecke algebras with the quadratic relation
`(g - q) (g + 1) = 0` that are given by a recursion on the number of strands.  They are the official
`q`-antisymmetrisers.  Both are the idempotent of the sign representation when the quantum factorial
is not zero, and both are `0` when it vanishes.

## Main results

* `Published3.Links.ColumnElement.T_mul_combination`: the recursion gives an element on which all
  generators act by `-1`.
* `Published3.Links.ColumnElement.columnElt_eq_antisymmetriser`: the elements are equal.
-/

namespace Published3.Links.ColumnElement

open Finset Garside.Perm HeckeAlgebraB HeckeAlgebraB.Induced Hecke

section Sign

variable {R : Type*} [CommRing R] {q : R} {n : ℕ}

/-- The sign representation sends the generators to `-1`. -/
theorem signRep_T (i : Fin (n - 1)) : signRep q n (T (q - 1) q i) = -1 :=
  lift_T _ _ _ _ _ _ i

/-- If the generators act on `y` from the left by `-1`, every element acts by its value in the sign
representation. -/
theorem mul_eq_smul_left {y : HeckeAlgebraB R (q - 1) q n} (hy : ∀ i, T _ _ i * y = -y)
    (x : HeckeAlgebraB R (q - 1) q n) : x * y = signRep q n x • y := by
  induction x using induction_left with
  | h1 => rw [map_one, one_mul, one_smul]
  | hadd x x' hx hx' => rw [add_mul, hx, hx', map_add, add_smul]
  | hsmul r x hx => rw [smul_mul_assoc, hx, map_smul, smul_eq_mul, mul_smul]
  | hmul i x hx =>
    rw [mul_assoc, hx, mul_smul_comm, hy, map_mul, signRep_T, neg_one_mul, neg_smul, smul_neg]

/-- If the generators act on `y` from the right by `-1`, every element acts by its value in the sign
representation. -/
theorem mul_eq_smul_right {y : HeckeAlgebraB R (q - 1) q n} (hy : ∀ i, y * T _ _ i = -y)
    (x : HeckeAlgebraB R (q - 1) q n) : y * x = signRep q n x • y := by
  induction x using induction_left with
  | h1 => rw [map_one, mul_one, one_smul]
  | hadd x x' hx hx' => rw [mul_add, hx, hx', map_add, add_smul]
  | hsmul r x hx => rw [mul_smul_comm, hx, map_smul, smul_eq_mul, mul_smul]
  | hmul i x hx => rw [← mul_assoc, hy, neg_mul, hx, map_mul, signRep_T, neg_one_mul, neg_smul]

variable {m : ℕ}

/-- The sign representations are compatible with the tower of Hecke algebras. -/
theorem signRep_up (x : HeckeAlgebraB R (q - 1) q (m + 1)) :
    signRep q (m + 1 + 1) (up m x) = signRep q (m + 1) x := by
  have h : (signRep q (m + 1 + 1)).comp (up m) = signRep q (m + 1) :=
    algHom_ext _ _ fun i => by
      rw [AlgHom.comp_apply, up, HeckeAlgebraB.incl_T, signRep_T, signRep_T]
  exact congrArg (· x) h

/-- The sign representation on the words that represent the cosets. -/
theorem signRep_cw {p : ℕ} (hp : p ≤ m) :
    (-1) ^ p * signRep q (m + 1) (cw m p) = (-1) ^ m := by
  induction hp using Nat.decreasingInduction with
  | self => rw [cw_of_le le_rfl, map_one, mul_one]
  | of_succ p hp ih =>
    rw [cw_of_lt hp, gen_of_lt hp, map_mul, signRep_T, ← ih, pow_succ, mul_assoc]

/-- Let `f` be an element on `m + 1` strands on which the generators act from either side by `-1`.
Then the generators on `m + 2` strands act by `-1` on this combination of `f` and `f g f`, where `g`
is the last generator. -/
theorem T_mul_combination {f : HeckeAlgebraB R (q - 1) q (m + 1)} (hl : ∀ i, T _ _ i * f = -f)
    (hr : ∀ i, f * T _ _ i = -f) (h1 : signRep q (m + 1) f = 1) (j : Fin (m + 1 + 1 - 1)) :
    T _ _ j * (q ^ (m + 1) • up m f -
        (∑ i ∈ range (m + 1), q ^ i) • (up m f * gen (m + 1) m * up m f)) =
      -(q ^ (m + 1) • up m f -
        (∑ i ∈ range (m + 1), q ^ i) • (up m f * gen (m + 1) m * up m f)) := by
  let v : ℕ → HeckeAlgebraB R (q - 1) q (m + 1) := fun p => (-q) ^ p • f
  have hv : ∀ j < m + 1, gen (m + 1) j * Phi m v = -Phi m v := by
    intro j hj
    rw [← Phi_Lraw (by omega), Phi_apply, Phi_apply, ← sum_neg_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [← mul_neg, ← map_neg]
    refine congrArg (fun x => cw (m + 1) p * up m x) ?_
    have hp' := mem_range.1 hp
    have hg : ∀ i < m, gen m i * v p = -v p := fun i hi => by
      rw [gen_of_lt hi, mul_smul_comm, hl, smul_neg]
    rcases lt_trichotomy p j with h | rfl | h
    · rw [Lraw_lt h, hg _ (by omega)]
    · rw [Lraw_self]
      simp only [v]
      rw [pow_succ]
      module
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | h'
      · rw [Nat.succ_eq_add_one, Lraw_succ]
        simp only [v]
        rw [pow_succ]
        module
      · rw [Lraw_gt h', hg _ (by omega)]
  have hT : ∀ i, T _ _ i * Phi m v = -Phi m v := fun i => by
    have h := hv i i.isLt
    rwa [gen_of_lt (m := m + 1) i.isLt] at h
  have hf : f * f = f := by rw [mul_eq_smul_left hl, h1, one_smul]
  have hcw : ∀ p ∈ range (m + 1), up m f * (cw (m + 1) p * up m (v p)) =
      ((-1) ^ m * q ^ p) • (up m f * gen (m + 1) m * up m f) := fun p hp => by
    have hp' : p ≤ m := Nat.le_of_lt_succ (mem_range.1 hp)
    rw [cw_succ_eq hp', ← mul_assoc, ← mul_assoc, ← map_mul, mul_eq_smul_right hr, map_smul,
      map_smul, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_smul, neg_pow, ← signRep_cw hp']
    ring_nf
  have hy : Phi m v = ((-1) ^ m * ∑ i ∈ range (m + 1), q ^ i) •
      (up m f * gen (m + 1) m * up m f) + (-q) ^ (m + 1) • up m f := by
    calc Phi m v = up m f * Phi m v := by rw [mul_eq_smul_left hT, signRep_up, h1, one_smul]
      _ = _ := by
        rw [Phi_apply, mul_sum, sum_range_succ, sum_congr rfl hcw, ← sum_smul, ← mul_sum,
          cw_of_le le_rfl, one_mul, map_smul, mul_smul_comm, ← map_mul, hf]
  have hs : (-1 : R) ^ m * (-1) ^ m = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hz : q ^ (m + 1) • up m f -
      (∑ i ∈ range (m + 1), q ^ i) • (up m f * gen (m + 1) m * up m f) =
      (-1 : R) ^ (m + 1) • Phi m v := by
    rw [hy, neg_pow, pow_succ (-1 : R)]
    linear_combination (norm := module) (-hs) • (q ^ (m + 1) • up m f -
      (∑ i ∈ range (m + 1), q ^ i) • (up m f * gen (m + 1) m * up m f))
  rw [hz, mul_smul_comm, hT, smul_neg]

end Sign

section Antisymmetriser

variable {k : Type*} [Field k] (q : kˣ) (m : ℕ)

/-- The quantum factorial as a product of geometric sums. -/
theorem qFactorial_eq_prod (n : ℕ) :
    qFactorial q⁻¹ n = ∏ j ∈ range n, ∑ i ∈ range (j + 1), (q : k)⁻¹ ^ i := by
  refine prod_congr rfl fun j _ => ?_
  have h : ((j : ℤ) + 1).toNat = j + 1 := by omega
  have h' : (-((j : ℤ) + 1)).toNat = 0 := by omega
  rw [qInt, h, h', sum_range_zero, sub_zero]
  exact sum_congr rfl fun i _ => by simp

/-- The recursion of the column elements, when the element on one strand less is an idempotent. -/
theorem columnElt_eq_smul (t : k) (h : columnElt t (m + 1) * columnElt t (m + 1) =
    columnElt t (m + 1)) :
    columnElt t (m + 1 + 1) = (∑ i ∈ range (m + 1 + 1), t ^ i)⁻¹ •
      (t ^ (m + 1) • up m (columnElt t (m + 1)) - (∑ i ∈ range (m + 1), t ^ i) •
        (up m (columnElt t (m + 1)) * gen (m + 1) m * up m (columnElt t (m + 1)))) := by
  have hT : up m (columnElt t (m + 1)) * (t • 1 - gen (m + 1) m) * up m (columnElt t (m + 1)) =
      t • up m (columnElt t (m + 1)) -
        up m (columnElt t (m + 1)) * gen (m + 1) m * up m (columnElt t (m + 1)) := by
    rw [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, ← map_mul, h]
  have hr : columnElt t (m + 1 + 1) =
      ((∑ i ∈ range (m + 1), t ^ i) / ∑ i ∈ range (m + 1 + 1), t ^ i) •
          (up m (columnElt t (m + 1)) * (t • 1 - gen (m + 1) m) * up m (columnElt t (m + 1))) -
        ((t * ∑ i ∈ range m, t ^ i) / ∑ i ∈ range (m + 1 + 1), t ^ i) •
          up m (columnElt t (m + 1)) := by
    rw [gen_of_lt (Nat.lt_succ_self m)]
    exact columnElt_succ_succ t m
  have hs : ∑ i ∈ range (m + 1), t ^ i = ∑ i ∈ range m, t ^ i + t ^ m := sum_range_succ _ m
  rw [hr, hT, div_eq_mul_inv, div_eq_mul_inv, hs, pow_succ]
  module

/-- On at most one strand the antisymmetriser is `1`. -/
theorem antisymmetriser_eq_one {n : ℕ} (hn : n ≤ 1) : antisymmetriser q n = 1 := by
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 hn
  have h : (qFactorial q⁻¹ n : k) = 1 := by
    rw [qFactorial_eq_prod]
    refine prod_eq_one fun j hj => ?_
    obtain rfl : j = 0 := by
      have := mem_range.1 hj
      omega
    rw [sum_range_one, pow_zero]
  rw [antisymmetriser_eq_sum, Fintype.sum_unique,
    Subsingleton.elim default (1 : Equiv.Perm (Fin n)), Published2.HeckeA.standardBasis_one,
    invCount_one, h]
  simp

/-- The geometric sum of `q` is a multiple of that of `q⁻¹`. -/
theorem sum_pow_eq (n : ℕ) :
    ∑ i ∈ range (n + 1), (q : k) ^ i = (q : k) ^ n * ∑ i ∈ range (n + 1), (q : k)⁻¹ ^ i := by
  rw [mul_sum, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  rw [inv_pow, ← pow_sub₀ _ q.ne_zero (by omega), Nat.add_sub_cancel]

/-- The quantum factorial of `n + 1` vanishes if and only if that of `n` or a geometric sum does. -/
theorem qFactorial_succ_eq_zero_iff (n : ℕ) : (qFactorial q⁻¹ (n + 1) : k) = 0 ↔
    (qFactorial q⁻¹ n : k) = 0 ∨ ∑ i ∈ range (n + 1), (q : k) ^ i = 0 := by
  rw [qFactorial_eq_prod, prod_range_succ, ← qFactorial_eq_prod, mul_eq_zero, sum_pow_eq,
    mul_eq_zero, or_iff_right (pow_ne_zero n q.ne_zero)]

/-- **The column elements are the antisymmetrisers.** -/
theorem columnElt_eq_antisymmetriser : ∀ m : ℕ, columnElt (q : k) m = antisymmetriser q m
  | 0 => (antisymmetriser_eq_one q zero_le_one).symm
  | 1 => (antisymmetriser_eq_one q le_rfl).symm
  | m + 2 => by
    have ih := columnElt_eq_antisymmetriser (m + 1)
    have hs := qFactorial_succ_eq_zero_iff q (m + 1)
    by_cases h₀ : (qFactorial q⁻¹ (m + 1) : k) = 0
    · have hf : columnElt (q : k) (m + 1) = 0 := ih.trans (antisymmetriser_eq_zero q h₀)
      rw [antisymmetriser_eq_zero q (hs.2 (.inl h₀)), columnElt_eq_smul m (q : k) (by simp [hf]),
        hf]
      simp
    have hT := antisymmetriser_sign q (n := m + 1)
    have h₁ := signRep_antisymmetriser h₀
    rw [← ih] at hT h₁
    have hc := columnElt_eq_smul m (q : k)
      (by rw [mul_eq_smul_left (fun i => (hT i).1), h₁, one_smul])
    by_cases h₂ : ∑ i ∈ range (m + 1 + 1), (q : k) ^ i = 0
    · rw [antisymmetriser_eq_zero q (hs.2 (.inr h₂)), hc, h₂, inv_zero, zero_smul]
    have hl : ∀ i, T _ _ i * columnElt (q : k) (m + 1 + 1) = -columnElt (q : k) (m + 1 + 1) :=
      fun i => by
        rw [hc, mul_smul_comm, T_mul_combination (fun i => (hT i).1) (fun i => (hT i).2) h₁,
          smul_neg]
    have h₃ : signRep (q : k) (m + 1 + 1) (columnElt (q : k) (m + 1 + 1)) = 1 := by
      rw [hc, map_smul, map_sub, map_smul, map_smul, map_mul, map_mul, signRep_up, h₁,
        gen_of_lt (Nat.lt_succ_self m), signRep_T, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        inv_mul_eq_one₀ h₂, sum_range_succ _ (m + 1)]
      ring
    have h₄ := signRep_antisymmetriser (mt hs.1 (not_or.2 ⟨h₀, h₂⟩))
    have h₅ := mul_eq_smul_left hl (antisymmetriser q (m + 1 + 1))
    rw [mul_eq_smul_right (fun i => (antisymmetriser_sign q i).2), h₃, h₄, one_smul,
      one_smul] at h₅
    exact h₅.symm

end Antisymmetriser

end Published3.Links.ColumnElement
