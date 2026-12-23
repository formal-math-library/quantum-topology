/-
A blister with a facet of label one, in elementary functions.
-/
import Canon.Lemmas.FoamCategories.SymModel.Residue
import Canon.Lemmas.FoamCategories.SymModel.Decoration
import Canon.Lemmas.SymmetricFunction.JacobiTrudiPieri
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# A blister with a thin facet in elementary functions

A Jacobi–Trudi determinant in the elementary functions of all but one pigment `b` of a facet,
times `x b ^ (m + w)` and summed over `b` with the weights of a blister, is the determinant of
the sequence with every term raised by one: a column of length one is added to the partition.

* `FoamCat.SymModel.extend_elemOn_erase`: the elementary functions without one element.
* `FoamCat.SymModel.sum_pow_mul_jtDet_erase`: the identity.
-/

namespace FoamCat.SymModel

open Finset Matrix JacobiTrudi

variable {ι : Type*} [DecidableEq ι]

section Ring

variable {C : Type*} [CommRing C] (x : ι → C)

/-- The elementary functions of a set through those without one of its elements. -/
theorem extend_elemOn_eq_erase {S : Finset ι} {b : ι} (hb : b ∈ S) (z : ℤ) :
    extend (elemOn x S) z =
      extend (elemOn x (S.erase b)) z + x b * extend (elemOn x (S.erase b)) (z - 1) := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · simp [extend_of_neg _ hz, extend_of_neg _ (show z - 1 < 0 by omega)]
  · simp [extend]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, z = ((m + 1 : ℕ) : ℤ) := ⟨(z - 1).toNat, by omega⟩
    rw [extend_natCast, extend_natCast, show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) by simp,
      extend_natCast, elemOn, elemOn, elemOn]
    conv_lhs => rw [← insert_erase hb, signedElemOn_insert x (notMem_erase b S)]
    ring

/-- The elementary functions without one element, as a finite geometric sum. -/
theorem extend_elemOn_erase {S : Finset ι} {b : ι} (hb : b ∈ S) :
    ∀ (N : ℕ) {z : ℤ}, z < N → extend (elemOn x (S.erase b)) z =
      ∑ r ∈ range N, (-x b) ^ r * extend (elemOn x S) (z - r) := by
  intro N
  induction N with
  | zero => intro z hz; rw [range_zero, sum_empty, extend_of_neg _ (by simpa using hz)]
  | succ N ih =>
    intro z hz
    have h := extend_elemOn_eq_erase x hb z
    rw [sum_range_succ', pow_zero, one_mul, Nat.cast_zero, sub_zero,
      sum_congr rfl fun r _ => show (-x b) ^ (r + 1) * extend (elemOn x S) (z - ((r + 1 : ℕ) : ℤ)) =
        -x b * ((-x b) ^ r * extend (elemOn x S) (z - 1 - r)) by
          rw [pow_succ', mul_assoc, show z - ((r + 1 : ℕ) : ℤ) = z - 1 - r by push_cast; ring],
      ← mul_sum, ← ih (z := z - 1) (by push_cast at hz; omega), h]
    ring

omit [DecidableEq ι] in
/-- The alternating sum of complete times elementary functions vanishes in positive degree. -/
theorem sum_completeOn_mul_extend_elemOn (S : Finset ι) {Z : ℤ} (hZ : 0 < Z) {M : ℕ} (hM : Z < M) :
    ∑ s ∈ range M, (-1) ^ s * completeOn x S s * extend (elemOn x S) (Z - s) = 0 := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hZ.le
  have h := sum_signedElemOn_mul_completeOn x S k
  rw [if_neg (by omega), ← sum_range_reflect] at h
  rw [← sum_subset (show range (k + 1) ⊆ range M from range_subset_range.2 (by omega))
    fun s _ hs => by
      rw [mem_range] at hs
      rw [extend_of_neg _ (by omega), mul_zero]]
  refine Eq.trans ?_ (mul_eq_zero_of_right ((-1 : C) ^ k) h)
  rw [mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [mem_range] at hs
  rw [show k + 1 - 1 - s = k - s by omega, show k - (k - s) = s by omega,
    ← Nat.cast_sub (by omega : s ≤ k), extend_natCast, elemOn,
    show (-1 : C) ^ k = (-1) ^ s * (-1) ^ (k - s) by rw [← pow_add]; congr 1; omega]
  ring

end Ring

/-- **A blister with a thin facet**: the weighted sum over the pigment of the thin facet adds one
to every column length. -/
theorem sum_pow_mul_jtDet_erase {K : Type*} [Field K] {x : ι → K} (hx : Function.Injective x)
    {S : Finset ι} {m : ℕ} (hS : S.card = m + 1) {w : ℕ} (c : Fin w → ℕ) :
    ∑ b ∈ S, x b ^ (m + w) / (∏ j ∈ S.erase b, (x b - x j)) *
        jtDet (elemOn x (S.erase b)) c =
      jtDet (elemOn x S) fun i => c i + 1 := by
  have hne : S.Nonempty := card_pos.1 (by omega)
  cases w with
  | zero =>
    simp only [jtDet_fin_zero, mul_one, Nat.add_zero]
    refine Eq.trans (sum_pow_div_prod_erase x hx.injOn hne m) ?_
    simp [hS]
  | succ p =>
    set col : ℤ → Fin (p + 1) → K := fun z i => extend (elemOn x S) ((c i : ℤ) - i + z) with hcol
    set M : Matrix (Fin (p + 1)) (Fin (p + 1)) K :=
      Matrix.of fun i j => col (j : ℕ) i with hM
    set N := ∑ i, c i + 1 with hN
    have hb : ∀ b ∈ S, jtDet (elemOn x (S.erase b)) c =
        ∑ r ∈ range N, (-x b) ^ r * cramer M (col (-(r : ℤ))) 0 := by
      intro b hb
      rw [jtDet, det_eq_of_forall_col_eq_smul_add_pred (fun _ => -x b)
        (B := M.updateCol 0 fun i => extend (elemOn x (S.erase b)) ((c i : ℤ) - i)) (fun i => by
          rw [updateCol_self, of_apply]
          simp) (fun i j => by
          rw [updateCol_ne (Fin.succ_ne_zero j), of_apply, of_apply, hM, of_apply, hcol]
          have h := extend_elemOn_eq_erase x hb ((c i : ℤ) - i + ((j.succ : Fin (p + 1)) : ℕ))
          rw [Fin.val_succ] at h
          simp only [Fin.val_succ, Fin.val_castSucc]
          rw [h]
          rw [show (c i : ℤ) - i + ((j : ℕ) + 1 : ℕ) - 1 = (c i : ℤ) - i + (j : ℕ) by
            push_cast; ring]
          ring), ← cramer_apply]
      have e : (fun i => extend (elemOn x (S.erase b)) ((c i : ℤ) - i)) =
          ∑ r ∈ range N, (-x b) ^ r • col (-(r : ℤ)) := by
        funext i
        rw [Finset.sum_apply, extend_elemOn_erase x hb N (by
          have := single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ i)
          omega)]
        exact sum_congr rfl fun r _ => by simp [hcol, sub_eq_add_neg]
      rw [e, map_sum, Finset.sum_apply]
      exact sum_congr rfl fun r _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul]
    have hres : ∀ r, ∑ b ∈ S, x b ^ (m + (p + 1)) / (∏ j ∈ S.erase b, (x b - x j)) *
        (-x b) ^ r = (-1) ^ r * completeOn x S (p + 1 + r) := by
      intro r
      have h := sum_pow_div_prod_erase x hx.injOn hne (m + (p + 1) + r)
      rw [residueSum, if_pos (by omega),
        show m + (p + 1) + r + 1 - S.card = p + 1 + r by omega] at h
      rw [← h, mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [neg_pow, pow_add]
      ring
    rw [sum_congr rfl fun b hb' => by rw [hb b hb', mul_sum], sum_comm,
      sum_congr rfl fun r _ => by
        rw [sum_congr rfl fun b _ => (mul_assoc _ _ _).symm, ← sum_mul, hres r]]
    have hv : ∑ r ∈ range N, ((-1) ^ r * completeOn x S (p + 1 + r)) • col (-(r : ℤ)) =
        (-1 : K) ^ p • ∑ s ∈ range (p + 1),
          ((-1) ^ s * completeOn x S s) • col ((p + 1 : ℕ) - (s : ℤ)) := by
      funext i
      have h := sum_completeOn_mul_extend_elemOn x S
        (Z := (c i : ℤ) - i + (p + 1 : ℕ)) (by have := i.isLt; omega) (M := p + 1 + N) (by
          have := single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ i)
          omega)
      rw [sum_range_add, add_eq_zero_iff_eq_neg] at h
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcol]
      rw [sum_congr rfl fun s _ => show (-1) ^ s * completeOn x S s *
          extend (elemOn x S) ((c i : ℤ) - i + ((p + 1 : ℕ) - (s : ℤ))) =
        (-1) ^ s * completeOn x S s * extend (elemOn x S) ((c i : ℤ) - i + (p + 1 : ℕ) - s) by
          rw [add_sub_assoc], h, mul_neg, mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun r _ => ?_
      rw [show (c i : ℤ) - i + (p + 1 : ℕ) - ((p + 1 + r : ℕ) : ℤ) = (c i : ℤ) - i + -(r : ℤ) by
        push_cast; ring, pow_add, pow_add (-1 : K) p 1]
      have hp : (-1 : K) ^ p * (-1) ^ p = 1 := by rw [← mul_pow]; simp
      linear_combination -((-1) ^ r * completeOn x S (p + 1 + r) *
        extend (elemOn x S) ((c i : ℤ) - i + -(r : ℤ))) * hp
    have hlin := congrArg (fun v => cramer M v 0) hv
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hlin
    rw [hlin, sum_eq_single_of_mem 0 (mem_range.2 (Nat.succ_pos p)) fun s hs hs0 => ?_]
    · rw [pow_zero, completeOn_zero, one_mul, one_mul, Nat.cast_zero, sub_zero, cramer_apply, jtDet]
      set T : Matrix (Fin (p + 1)) (Fin (p + 1)) K :=
        Matrix.of fun i j => col (((j : ℕ) + 1 : ℕ)) i with hT
      have hperm : M.updateCol 0 (col ((p + 1 : ℕ) : ℤ)) =
          T.submatrix id (finRotate (p + 1)).symm := by
        ext i j
        rw [submatrix_apply, hT, of_apply]
        by_cases hj : j = 0
        · subst hj
          rw [updateCol_self, finRotate_symm_apply, zero_sub, Fin.coe_neg_one]
          rfl
        · rw [updateCol_ne hj, coe_finRotate_symm_of_ne_zero hj, hM, of_apply,
            Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 fun e => hj (Fin.ext e))]
          rfl
      rw [hperm, det_permute', Equiv.Perm.sign_symm, sign_finRotate, ← mul_assoc]
      rw [show T = Matrix.of fun i k : Fin (p + 1) =>
          extend (elemOn x S) (((c i + 1 : ℕ) : ℤ) - i + (k : ℕ)) by
        ext i k
        simp only [hT, of_apply, hcol]
        congr 1
        push_cast
        ring]
      push_cast
      rw [← mul_pow]
      simp
    · refine mul_eq_zero_of_right _ ?_
      rw [cramer_apply]
      rw [mem_range] at hs
      refine det_zero_of_column_eq (i := 0) (j := (⟨p + 1 - s, by omega⟩ : Fin (p + 1)))
        (by simp [Fin.ext_iff]; omega) fun i => ?_
      rw [updateCol_self, updateCol_ne (by simp [Fin.ext_iff]; omega), hM, of_apply, hcol]
      congr 1
      simp only
      omega

end FoamCat.SymModel
