/-
Recognising the eigenframe and the twist from the flags that they move.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.Eigenframe
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Flags.Reversal

/-!
# Recognising a twist

The repelling flag is the only fixed flag opposite to the attracting one, and a class that
exchanges the standard flag and the opposite one is a crossing.  So an element that carries the
attracting and repelling flags of one monodromy to the repelling and attracting flags of the other
is a twist.

## Main statements

* `GarsideBaxter.HigherTeichmuller.eigenFrame_smul_eq_revFrame`: the repelling flag.
* `GarsideBaxter.HigherTeichmuller.eq_twistClass`: the element is a twist.
-/

open Matrix FockGoncharov GarsideBaxter.DonaldsonThomas
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

variable {K : Type*} [Field K] {m : ℕ}

/-- When a class carries one flag to another, on representatives. -/
theorem mk_smul_mk_eq_mk_iff (N g h : GL (Fin m) K) :
    ProjGenLinGroup.mk N • (g : Flag K m) = (h : Flag K m) ↔
      h⁻¹ * (N * g) ∈ HigherTeichmuller.borelUpper m K :=
  eq_comm.trans (QuotientGroup.eq (a := h) (b := N * g))

/-- The conjugate by the reversal. -/
theorem revFrame_conj_apply (N : GL (Fin m) K) (i j : Fin m) :
    (((revFrame : GL (Fin m) K)⁻¹ * (N * revFrame) : GL (Fin m) K) :
        Matrix (Fin m) (Fin m) K) i j = (N : Matrix (Fin m) (Fin m) K) i.rev j.rev := by
  rw [revFrame_inv, revFrame_mul_apply, mul_revFrame_apply]

/-- A class that exchanges the standard flag and the opposite one is a crossing. -/
theorem eq_crossClass_antiRatio {A : PGL(m, K)}
    (h0 : A • ((1 : GL (Fin m) K) : Flag K m) = ((revFrame : GL (Fin m) K) : Flag K m))
    (h1 : A • ((revFrame : GL (Fin m) K) : Flag K m) = ((1 : GL (Fin m) K) : Flag K m)) :
    (∀ a, 0 < a → a < m → antiRatio A a ≠ 0) ∧ A = crossClass (antiRatio A) := by
  obtain ⟨N, rfl⟩ := ProjGenLinGroup.mk_surjective A
  rw [mk_smul_mk_eq_mk_iff] at h0 h1
  rw [inv_one, one_mul] at h1
  rw [mul_one] at h0
  set M : Matrix (Fin m) (Fin m) K := (N : Matrix (Fin m) (Fin m) K)
  have hl : ∀ i j : Fin m, j < i → M i.rev j = 0 := fun i j hij =>
    (revFrame_mul_apply N i j).symm.trans (by rw [← revFrame_inv]; exact h0 hij)
  have hr : ∀ i j : Fin m, j < i → M i j.rev = 0 := fun i j hij => by
    have e := revFrame_conj_apply N i.rev j
    rw [revFrame_inv, revFrame_mul_apply, Fin.rev_rev] at e
    exact e.symm.trans (h1 hij)
  have hanti : ∀ i j : Fin m, j ≠ i.rev → M i j = 0 := fun i j hij => by
    rcases lt_or_gt_of_ne hij with h | h
    · simpa using hl i.rev j h
    · simpa using hr i j.rev (Fin.rev_lt_iff.1 h)
  have hne : ∀ j : Fin m, M j.rev j ≠ 0 := fun j h => by
    refine ((isUnit_iff_isUnit_det _).1 N.isUnit).ne_zero 
      (det_eq_zero_of_column_eq_zero j fun i => ?_)
    by_cases hij : j = i.rev
    · rw [hij, Fin.rev_rev] at h
      rw [hij]
      exact h
    · exact hanti i j hij
  have hx : ∀ a, 0 < a → a < m → antiRatio (ProjGenLinGroup.mk N) a ≠ 0 := fun a ha ham => by
    rw [antiRatio_mk N ha ham]
    exact neg_ne_zero.2 (div_ne_zero (hne _) (hne _))
  refine ⟨hx, ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [crossClass, dif_pos (det_crossMatrix_ne_zero hx)]
    exact congrArg _ (Units.ext (Subsingleton.elim _ _))
  rw [crossClass, dif_pos (det_crossMatrix_ne_zero hx)]
  refine frameMatrix_eq_smul (κ := (-1) ^ (m - 1) * M (Fin.rev ⟨0, hm⟩) ⟨0, hm⟩) ?_ hm
  have key : ∀ (n : ℕ) (hn : n < m), M (Fin.rev ⟨n, hn⟩) ⟨n, hn⟩ = M (Fin.rev ⟨0, hm⟩) ⟨0, hm⟩ *
      ((-1) ^ n * ∏ k ∈ Finset.range n, antiRatio (ProjGenLinGroup.mk N) (k + 1)) := fun n hn => by
    induction n with
    | zero => simp
    | succ n ih =>
      have ea : antiRatio (ProjGenLinGroup.mk N) (n + 1) =
          -(M (Fin.rev ⟨n + 1, hn⟩) ⟨n + 1, hn⟩ / M (Fin.rev ⟨n, by omega⟩) ⟨n, by omega⟩) :=
        antiRatio_mk N n.succ_pos hn
      rw [Finset.prod_range_succ, ea, pow_succ]
      have := hne ⟨n, by omega⟩
      generalize ∏ k ∈ Finset.range n, antiRatio (ProjGenLinGroup.mk N) (k + 1) = p at ih ⊢
      field_simp
      linear_combination (M (Fin.rev ⟨n + 1, hn⟩) ⟨n + 1, hn⟩) * ih (by omega)
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, GeneralLinearGroup.val_mkOfDetNeZero, crossMatrix, of_apply]
  split_ifs with hij
  · obtain rfl : j.rev = i := by rw [hij, Fin.rev_rev]
    rw [Fin.rev_rev]
    refine (key j j.2).trans ?_
    have e : m - 1 = (j.rev : ℕ) + j := by rw [Fin.val_rev]; omega
    rw [e, pow_add]
    have sq : ((-1 : K) ^ (j.rev : ℕ)) * (-1) ^ (j.rev : ℕ) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    linear_combination -(M (Fin.rev ⟨0, hm⟩) ⟨0, hm⟩ * (-1) ^ (j : ℕ) *
      ∏ k ∈ Finset.range (j : ℕ), antiRatio (ProjGenLinGroup.mk N) (k + 1)) * sq
  · rw [mul_zero]
    exact hanti i j hij

/-- **The repelling flag**: the only fixed flag that is opposite to the attracting one. -/
theorem eigenFrame_smul_eq_revFrame {P X R : PGL(m, K)} {d : Fin m → K} {F F' : Flag K m}
    (h : IsTriangularClass (P * X * P⁻¹) d) (hd : Function.Injective d)
    (hP : P • F = ((1 : GL (Fin m) K) : Flag K m)) (hF' : X • F' = F')
    (hR : R • F = ((1 : GL (Fin m) K) : Flag K m))
    (hR' : R • F' = ((revFrame : GL (Fin m) K) : Flag K m)) :
    eigenFrame P X • F' = ((revFrame : GL (Fin m) K) : Flag K m) := by
  obtain ⟨D, hD, e⟩ := exists_eigenFrame_conj h hd
  set T := eigenFrame P X
  obtain ⟨g, hg⟩ := ProjGenLinGroup.mk_surjective (T * R⁻¹)
  have hg1 : ProjGenLinGroup.mk g • ((1 : GL (Fin m) K) : Flag K m) =
      ((1 : GL (Fin m) K) : Flag K m) := by
    rw [hg, ← hR, mul_smul, inv_smul_smul, eigenFrame_smul X hP]
    exact hR.symm
  have hgF : ProjGenLinGroup.mk g • ((revFrame : GL (Fin m) K) : Flag K m) = T • F' := by
    rw [hg, ← hR', mul_smul, inv_smul_smul]
  have hfix : ProjGenLinGroup.mk D • ProjGenLinGroup.mk g •
        ((revFrame : GL (Fin m) K) : Flag K m) =
      ProjGenLinGroup.mk g • ((revFrame : GL (Fin m) K) : Flag K m) := by
    rw [hgF, ← e, ← mul_smul, inv_mul_cancel_right, mul_smul, hF']
  rw [mk_smul_mk_eq_mk_iff, inv_one, one_mul, mul_one] at hg1
  rw [← hgF]
  refine (mk_smul_mk_eq_mk_iff g revFrame revFrame).2 ?_
  rw [← mul_smul, ← map_mul] at hfix
  replace hfix := (mk_smul_mk_eq_mk_iff (g⁻¹ * (D * g)) revFrame revFrame).1
    (by rw [map_mul, map_inv, mul_smul, hfix, inv_smul_smul])
  -- `Z` is upper and lower triangular, hence diagonal
  set Z : Matrix (Fin m) (Fin m) K := ((g⁻¹ * (D * g) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
    with hZ
  have hDup : D ∈ HigherTeichmuller.borelUpper m K := fun i j hij => by
    rw [hD]
    exact diagonal_apply_ne _ hij.ne'
  have hup : g⁻¹ * (D * g) ∈ HigherTeichmuller.borelUpper m K :=
    mul_mem (inv_mem hg1) (mul_mem hDup hg1)
  have hZlow : ∀ i j : Fin m, i < j → Z i j = 0 := fun i j hij => by
    have e := hfix (i := i.rev) (j := j.rev) (Fin.rev_lt_rev.2 hij)
    rw [revFrame_conj_apply, Fin.rev_rev, Fin.rev_rev] at e
    exact e
  have hmul : (D : Matrix (Fin m) (Fin m) K) * g = (g : Matrix (Fin m) (Fin m) K) * Z := by
    rw [hZ, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel_left]
  have hval : ∀ i j : Fin m, d i * (g : Matrix (Fin m) (Fin m) K) i j =
      (g : Matrix (Fin m) (Fin m) K) i j * Z j j := fun i j => by
    have := congrFun₂ hmul i j
    rwa [hD, diagonal_mul, Matrix.mul_apply, Finset.sum_eq_single j (fun k _ hk => ?_) (by simp)]
      at this
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hZlow k j h, mul_zero]
    · rw [show Z k j = 0 from hup h, mul_zero]
  have hdiag : ∀ i, (g : Matrix (Fin m) (Fin m) K) i i ≠ 0 := fun i h0 => by
    refine ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero ?_
    rw [det_of_isUpperTriangular hg1]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0
  have hdZ : ∀ j, Z j j = d j := fun j =>
    (mul_left_cancel₀ (hdiag j) ((mul_comm _ _).trans (hval j j))).symm
  intro i j hij
  rw [revFrame_conj_apply]
  by_contra h0
  have := hval i.rev j.rev
  rw [hdZ, mul_comm _ (d j.rev)] at this
  exact hij.ne (Fin.rev_injective (hd (mul_right_cancel₀ h0 this))).symm

/-- **An element that exchanges the flags of two monodromies is a twist.** -/
theorem eq_twistClass {P X R P' X' R' A : PGL(m, K)} {d d' : Fin m → K}
    {F G F' G' : Flag K m}
    (h : IsTriangularClass (P * X * P⁻¹) d) (hd : Function.Injective d)
    (hP : P • F = ((1 : GL (Fin m) K) : Flag K m)) (hG : X • G = G)
    (hR : R • F = ((1 : GL (Fin m) K) : Flag K m))
    (hRG : R • G = ((revFrame : GL (Fin m) K) : Flag K m))
    (h' : IsTriangularClass (P' * X' * P'⁻¹) d') (hd' : Function.Injective d')
    (hP' : P' • F' = ((1 : GL (Fin m) K) : Flag K m)) (hG' : X' • G' = G')
    (hR' : R' • F' = ((1 : GL (Fin m) K) : Flag K m))
    (hRG' : R' • G' = ((revFrame : GL (Fin m) K) : Flag K m))
    (hA : A • F = G') (hA' : A • G = F') :
    (∀ a, 0 < a → a < m →
        antiRatio (eigenFrame P' X' * A * (eigenFrame P X)⁻¹) a ≠ 0) ∧
      A = twistClass P X P' X' (antiRatio (eigenFrame P' X' * A * (eigenFrame P X)⁻¹)) := by
  have e0 := eigenFrame_smul X hP
  have e1 := eigenFrame_smul_eq_revFrame h hd hP hG hR hRG
  have e0' := eigenFrame_smul X' hP'
  have e1' := eigenFrame_smul_eq_revFrame h' hd' hP' hG' hR' hRG'
  obtain ⟨hne, he⟩ := eq_crossClass_antiRatio
    (A := eigenFrame P' X' * A * (eigenFrame P X)⁻¹)
    (by rw [mul_smul, mul_smul, ← e0, inv_smul_smul, hA, e1'])
    (by rw [mul_smul, mul_smul, ← e1, inv_smul_smul, hA', e0'])
  refine ⟨hne, ?_⟩
  rw [twistClass, ← he]
  group

end GarsideBaxter.HigherTeichmuller
