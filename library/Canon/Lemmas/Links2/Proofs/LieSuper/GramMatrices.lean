import Canon.Lemmas.LieSuper.Kac.Defs
import Canon.Published2.SuperRootSystem.Distinguished

/-!
# Gram matrices of distinguished simple roots

The classification of the simple Lie superalgebras with a nondegenerate Killing form uses explicit
Gram matrices of simple roots. They are the official ones, computed from the simple roots.

## Main results

* `Published2.Links.LieSuper.gramA_eq`: the matrix of `sl(a+1|b+1)`.
* `Published2.Links.LieSuper.gramC_eq`: the matrix of `osp(2|2n)`.
* `Published2.Links.LieSuper.gramD_eq`: the matrix of `osp(2m|2n)`.
* `Published2.Links.LieSuper.gramG_eq`: the matrix of `G(3)`.
-/

namespace Published2.Links.LieSuper

open SuperRootSystem ClassicalRoots

/-- The inner product of two vectors of the frame. -/
theorem sum_single_mul_single {n : ℕ} (s : Fin n → ℤ) (p q : Fin n) :
    ∑ k, s k * (Pi.single p 1 : Fin n → ℤ) k * (Pi.single q 1 : Fin n → ℤ) k =
      if p = q then s p else 0 := by
  rcases eq_or_ne p q with rfl | h
  · simp [Pi.single_apply]
  · simp [Pi.single_apply, h, h.symm]

variable (K : Type*) [Field K]

/-- The Gram matrix of `sl(a+1|b+1)` that the proofs use is the official one, for all `a` and `b`
and over every field. -/
theorem gramA_eq (a b : ℕ) : LieSuperalgebraB.gramA K a b = (gramSl a b).map Int.cast := by
  ext i j
  simp only [LieSuperalgebraB.gramA, LieSuperalgebraB.chainGram, gramSl, gram, simpleRootA,
    Matrix.map_apply, Matrix.of_apply, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib,
    sum_single_mul_single, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | omega | norm_num

/-- The Gram matrix of `osp(2|2n)` that the proofs use is the official one, for positive `n` and
over every field. -/
theorem gramC_eq {n : ℕ} (hn : 0 < n) :
    LieSuperalgebraB.gramC K n = (gramOspTwo n).map Int.cast := by
  ext i j
  simp only [LieSuperalgebraB.gramC, LieSuperalgebraB.chainGram, gramOspTwo, gram, simpleRootC,
    Matrix.map_apply, Matrix.of_apply]
  by_cases hi : (i : ℕ) + 1 < n + 1 <;> by_cases hj : (j : ℕ) + 1 < n + 1 <;>
    simp only [hi, hj, dite_true, dite_false, Pi.sub_apply, two_smul, Pi.add_apply, mul_sub,
      sub_mul, mul_add, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      sum_single_mul_single, Fin.ext_iff, Fin.val_zero] <;>
    split_ifs <;> first | contradiction | omega | norm_num

section TypeD

variable {m n : ℕ}

/-- The simple roots of `osp(2m|2n)` but the last one are differences of vectors of the frame. -/
theorem simpleRootD_of_lt (i : Fin (n + m)) (hi : (i : ℕ) + 1 < n + m) :
    simpleRootD (fun k => (Pi.single k 1 : Fin (n + m) → ℤ)) i =
      Pi.single i 1 - Pi.single ⟨i + 1, hi⟩ 1 :=
  dif_pos hi

/-- The last simple root of `osp(2m|2n)` is a sum of two vectors of the frame. -/
theorem simpleRootD_of_not_lt (i : Fin (n + m)) (hi : ¬(i : ℕ) + 1 < n + m) :
    simpleRootD (fun k => (Pi.single k 1 : Fin (n + m) → ℤ)) i =
      Pi.single ⟨i - 1, by omega⟩ 1 + Pi.single i 1 :=
  dif_neg hi

/-- The products of two simple roots of `osp(2m|2n)` but the last one. -/
theorem gramOspEven_of_lt {i j : Fin (n + m)} (hi : (i : ℕ) + 1 < n + m)
    (hj : (j : ℕ) + 1 < n + m) :
    LieSuperalgebraB.gramD K m n i j = (gramOspEven m n i j : ℤ) := by
  rw [gramOspEven, gram, Matrix.of_apply, simpleRootD_of_lt i hi, simpleRootD_of_lt j hj]
  simp only [LieSuperalgebraB.gramD, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib,
    sum_single_mul_single, Fin.ext_iff]
  split_ifs <;> first | omega | norm_num

/-- The products of the last simple root of `osp(2m|2n)` with the simple roots. -/
theorem gramOspEven_of_not_lt (hm : 2 ≤ m) (i : Fin (n + m)) {j : Fin (n + m)}
    (hj : ¬(j : ℕ) + 1 < n + m) :
    LieSuperalgebraB.gramD K m n i j = (gramOspEven m n i j : ℤ) := by
  rw [gramOspEven, gram, Matrix.of_apply, simpleRootD_of_not_lt j hj]
  by_cases hi : (i : ℕ) + 1 < n + m
  · rw [simpleRootD_of_lt i hi]
    simp only [LieSuperalgebraB.gramD, Pi.sub_apply, Pi.add_apply, mul_add, mul_sub, sub_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_single_mul_single, Fin.ext_iff]
    split_ifs <;> first | omega | norm_num
  · obtain rfl : i = j := Fin.ext (by omega)
    rw [simpleRootD_of_not_lt i hi]
    simp only [LieSuperalgebraB.gramD, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib,
      sum_single_mul_single, Fin.ext_iff]
    split_ifs <;> first | omega | norm_num

/-- The Gram matrix of `osp(2m|2n)` that the proofs use is the official one, for `m` at least `2`
and over every field. -/
theorem gramD_eq (hm : 2 ≤ m) (n : ℕ) :
    LieSuperalgebraB.gramD K m n = (gramOspEven m n).map Int.cast := by
  have hs : ∀ i j, gramOspEven m n i j = gramOspEven m n j i := fun i j => by
    simp only [gramOspEven, gram, Matrix.of_apply]
    exact Finset.sum_congr rfl fun k _ => mul_right_comm _ _ _
  have hs' : ∀ i j, LieSuperalgebraB.gramD K m n i j = LieSuperalgebraB.gramD K m n j i := by
    intro i j
    rcases eq_or_ne i j with rfl | h
    · rfl
    · simp only [LieSuperalgebraB.gramD, h, h.symm, if_false]
      split_ifs <;> first | omega | rfl
  ext i j
  by_cases hj : (j : ℕ) + 1 < n + m
  · by_cases hi : (i : ℕ) + 1 < n + m
    · exact gramOspEven_of_lt K hi hj
    · rw [hs', Matrix.map_apply, hs]
      exact gramOspEven_of_not_lt K hm j hi
  · exact gramOspEven_of_not_lt K hm i hj

end TypeD

/-- The Gram matrix of `G(3)` that the proofs use is the official one, over every field. -/
theorem gramG_eq : LieSuperalgebraB.gramG K = gramGThree.map Int.cast := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LieSuperalgebraB.gramG, gramGThree]

end Published2.Links.LieSuper
