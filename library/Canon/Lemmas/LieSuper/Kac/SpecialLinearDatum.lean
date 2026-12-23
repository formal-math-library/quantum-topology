/-
Chevalley generators of the special linear Lie superalgebras.
-/
import Canon.Lemmas.LieSuper.Kac.Isomorphism
import Canon.Lemmas.LieSuper.SpecialLinear

/-!
# Chevalley generators of `sl(m|n)`

The matrices of supertrace zero of a super vector space whose homogeneous basis is arranged in a
chain `σ 0, σ 1, …, σ r` carry the Chevalley generators `e i = E (σ i) (σ (i + 1))`,
`f i = E (σ (i + 1)) (σ i)`, `h i = [e i, f i]`, as soon as the supertrace of the identity is not
zero.  For the chain of `sl(a + 1 | b + 1)`, `a ≠ b`, with the even basis vectors first, the
matrix of these generators is the Gram matrix `LieSuperalgebraB.gramA` up to signs of its rows.

## Main results

* `LieSuperalgebraB.CartanDatum.exists_of_isIsomorphic`: Chevalley generators are carried along
  an isomorphism.
* `LieSuperalgebraB.exists_cartanDatum_ker_supertrace`: the Chevalley generators of the matrices
  of supertrace zero along a chain of basis vectors.
* `LieSuperalgebraB.IsSl.exists_cartanDatum`: a Lie superalgebra isomorphic to
  `sl(a + 1 | b + 1)`, `a ≠ b`, has Chevalley generators with Gram matrix `gramA` and one odd
  node, the node `a`.
* `LieSuperalgebraB.det_gramA_ne_zero`: the Gram matrix `gramA` is invertible for `a ≠ b`.
* `LieSuperalgebraB.CartanDatum.isSl_of_hasGram`: conversely, a simple Lie superalgebra with
  such Chevalley generators is isomorphic to `sl(a + 1 | b + 1)`.
-/

open Matrix

namespace LieSuperalgebraB

variable {K : Type*} [Field K]

section MatrixUnits

variable {I : Type*} [Fintype I] [DecidableEq I] (ε : I → ZMod 2)

omit [Fintype I] in
/-- A diagonal matrix is even. -/
theorem diagonal_mem_parityPart (η : I → K) : diagonal η ∈ parityPart (R := K) ε 0 := by
  intro a b h
  rw [diagonal_apply_ne]
  rintro rfl
  exact h (CharTwo.add_self_eq_zero _)

/-- The supercommutator of a diagonal matrix and a matrix unit. -/
theorem superCommutator_diagonal_single (η : I → K) (k l : I) :
    LieSuper.superCommutator (parityPart (R := K) ε) (diagonal η) (single k l (1 : K)) =
      (η k - η l) • single k l (1 : K) := by
  rw [LieSuper.superCommutator_of_mem (diagonal_mem_parityPart ε η) (single_mem_parityPart ε k l),
    ZMod.val_zero, zero_mul, pow_zero, one_smul]
  ext a b
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul, single_apply]
  split_ifs with h
  · rw [h.1, h.2]
    ring
  · ring

/-- Two diagonal matrices supercommute. -/
theorem superCommutator_diagonal_diagonal (η η' : I → K) :
    LieSuper.superCommutator (parityPart (R := K) ε) (diagonal η) (diagonal η') = 0 := by
  rw [LieSuper.superCommutator_of_mem (diagonal_mem_parityPart ε η)
    (diagonal_mem_parityPart ε η'), ZMod.val_zero, zero_mul, pow_zero, one_smul,
    diagonal_mul_diagonal, diagonal_mul_diagonal, sub_eq_zero]
  congr 1
  ext a
  exact mul_comm _ _

/-- The supercommutator of two opposite matrix units. -/
theorem superCommutator_single_single_same (k l : I) :
    LieSuper.superCommutator (parityPart (R := K) ε) (single k l (1 : K)) (single l k (1 : K)) =
      single k k (1 : K) - LieSuper.sign K (ε k + ε l) • single l l (1 : K) := by
  have hs : (-1 : K) ^ ((ε k + ε l).val * (ε l + ε k).val) = LieSuper.sign K (ε k + ε l) := by
    rw [← LieSuper.sign_mul, add_comm (ε l)]
    congr 1
    rcases LieSuper.zmod_two_cases (ε k + ε l) with h | h <;> rw [h] <;> decide
  rw [LieSuper.superCommutator_of_mem (single_mem_parityPart ε k l) (single_mem_parityPart ε l k),
    single_mul_single_same, single_mul_single_same, hs, mul_one]

/-- The supercommutator of two matrix units that cannot be composed vanishes. -/
theorem superCommutator_single_single_of_ne {k l m n : I} (hlm : l ≠ m) (hnk : n ≠ k) :
    LieSuper.superCommutator (parityPart (R := K) ε) (single k l (1 : K)) (single m n (1 : K)) =
      0 := by
  rw [LieSuper.superCommutator_of_mem (single_mem_parityPart ε k l) (single_mem_parityPart ε m n),
    single_mul_single_of_ne (h := hlm), single_mul_single_of_ne (h := hnk), smul_zero, sub_zero]

/-- The supercommutator of two matrix units that can be composed in one order only. -/
theorem superCommutator_single_single {k l n : I} (hnk : n ≠ k) :
    LieSuper.superCommutator (parityPart (R := K) ε) (single k l (1 : K)) (single l n (1 : K)) =
      single k n (1 : K) := by
  rw [LieSuper.superCommutator_of_mem (single_mem_parityPart ε k l) (single_mem_parityPart ε l n),
    single_mul_single_same, single_mul_single_of_ne (h := hnk), smul_zero, sub_zero, mul_one]

end MatrixUnits

section Chain

variable {I : Type*} [Fintype I] [DecidableEq I] (ε : I → ZMod 2) {r : ℕ} (σ : Fin (r + 1) ≃ I)

/-- The diagonal of the supercommutator of the matrix units `E (σ i) (σ (i + 1))` and
`E (σ (i + 1)) (σ i)` of two neighbours in a chain of basis vectors. -/
def chainDiag (i : Fin r) : I → K := fun a =>
  (if a = σ i.castSucc then (1 : K) else 0) -
    LieSuper.sign K (ε (σ i.castSucc) + ε (σ i.succ)) * (if a = σ i.succ then (1 : K) else 0)

/-- The matrix of the eigenvalues of the diagonal matrices `chainDiag` on the matrix units of
the neighbours in the chain. -/
def chainMatrix : Matrix (Fin r) (Fin r) K := fun i j =>
  chainDiag ε σ i (σ j.castSucc) - chainDiag ε σ i (σ j.succ)

omit [Fintype I] in
/-- The entries of `chainDiag` along the chain: `1` at the place `i`, minus the sign of the two
neighbours at the place `i + 1`, and `0` elsewhere. -/
theorem chainDiag_apply (i : Fin r) (k : Fin (r + 1)) :
    chainDiag (K := K) ε σ i (σ k) = (if k.val = i.val then (1 : K) else 0) -
      LieSuper.sign K (ε (σ i.castSucc) + ε (σ i.succ)) *
        (if k.val = i.val + 1 then (1 : K) else 0) := by
  simp [chainDiag, Fin.ext_iff]

omit [Fintype I] in
/-- The diagonal matrix of `chainDiag` as a combination of two diagonal matrix units. -/
theorem diagonal_chainDiag (i : Fin r) :
    diagonal (chainDiag (K := K) ε σ i) = single (σ i.castSucc) (σ i.castSucc) (1 : K) -
      LieSuper.sign K (ε (σ i.castSucc) + ε (σ i.succ)) • single (σ i.succ) (σ i.succ) (1 : K) := by
  ext a b
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, single_apply, single_apply,
    diagonal_apply]
  have e : ∀ c : I, (if c = a ∧ c = b then (1 : K) else 0) = if a = b then (if a = c then 1 else 0)
      else 0 := by
    intro c
    by_cases hab : a = b
    · subst hab
      by_cases h : a = c
      · rw [if_pos rfl, if_pos h, if_pos ⟨h.symm, h.symm⟩]
      · rw [if_pos rfl, if_neg h, if_neg fun h' => h h'.1.symm]
    · rw [if_neg hab, if_neg fun h => hab (h.1.symm.trans h.2)]
  rw [e, e]
  by_cases hab : a = b
  · rw [if_pos hab, if_pos hab, if_pos hab]
    rfl
  · rw [if_neg hab, if_neg hab, if_neg hab, mul_zero, sub_zero]

omit [Fintype I] in
/-- The diagonal matrices `chainDiag` are linearly independent: a combination that vanishes at
every basis vector of the chain is trivial. -/
theorem eq_zero_of_sum_mul_chainDiag {v : Fin r → K}
    (hv : ∀ k : Fin (r + 1), ∑ i, v i * chainDiag ε σ i (σ k) = 0) : v = 0 := by
  have key : ∀ n : ℕ, ∀ i : Fin r, i.val = n → v i = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi
      have h := hv i.castSucc
      rw [Finset.sum_eq_single i] at h
      · rw [chainDiag_apply, Fin.val_castSucc, if_pos rfl, if_neg (by omega), mul_zero, sub_zero,
          mul_one] at h
        exact h
      · intro j _ hji
        rcases lt_or_gt_of_ne (fun h => hji (Fin.ext h) : j.val ≠ i.val) with hlt | hgt
        · rw [ih j.val (hi ▸ hlt) j rfl, zero_mul]
        · rw [chainDiag_apply, Fin.val_castSucc, if_neg (by omega), if_neg (by omega), mul_zero,
            sub_zero, mul_zero]
      · intro h'
        exact absurd (Finset.mem_univ i) h'
  funext i
  exact key i.val i rfl

/-- The supertrace of the diagonal matrix `chainDiag` is zero. -/
theorem supertrace_diagonal_chainDiag (i : Fin r) :
    Matrix.supertrace ε (diagonal (chainDiag (K := K) ε σ i)) = 0 := by
  rw [← LinearMap.mem_ker, diagonal_chainDiag, ← superCommutator_single_single_same]
  exact ker_supertrace_closed ε _ (single_mem_ker_supertrace ε
    (σ.injective.ne (Fin.castSucc_lt_succ (i := i)).ne)) _ (single_mem_ker_supertrace ε
    (σ.injective.ne (Fin.castSucc_lt_succ (i := i)).ne'))

/-- The matrix `chainMatrix` is invertible when the supertrace of the identity is not zero. -/
theorem det_chainMatrix_ne_zero (hε : Matrix.supertrace ε (1 : Matrix I I K) ≠ 0) :
    (chainMatrix (K := K) ε σ).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  have hstep : ∀ j : Fin r, ∑ i, v i * chainDiag ε σ i (σ j.castSucc) =
      ∑ i, v i * chainDiag ε σ i (σ j.succ) := by
    intro j
    have h := congrFun hv j
    simp only [Matrix.vecMul, dotProduct, chainMatrix, mul_sub, Finset.sum_sub_distrib,
      Pi.zero_apply] at h
    exact sub_eq_zero.1 h
  have hconst : ∀ k : Fin (r + 1), ∑ i, v i * chainDiag ε σ i (σ k) =
      ∑ i, v i * chainDiag ε σ i (σ 0) := by
    intro k
    induction k using Fin.induction with
    | zero => rfl
    | succ j ih => rw [← hstep j, ih]
  have hX : Matrix.supertrace ε (∑ i, v i • diagonal (chainDiag (K := K) ε σ i)) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, supertrace_diagonal_chainDiag, smul_zero]
  have hval : Matrix.supertrace ε (∑ i, v i • diagonal (chainDiag (K := K) ε σ i)) =
      (∑ i, v i * chainDiag ε σ i (σ 0)) * Matrix.supertrace ε (1 : Matrix I I K) := by
    rw [supertrace_apply, supertrace_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    obtain ⟨k, rfl⟩ := σ.surjective a
    rw [Matrix.sum_apply, one_apply_eq, mul_one, ← hconst k, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]
  have h0 : ∑ i, v i * chainDiag ε σ i (σ 0) = 0 := by
    rw [hval] at hX
    exact (mul_eq_zero.1 hX).resolve_right hε
  exact hv0 (eq_zero_of_sum_mul_chainDiag ε σ fun k => (hconst k).trans h0)

/-- A subspace of matrices that contains the matrix units of the neighbours in a chain of basis
vectors and is stable under the supercommutators with them contains the matrices of supertrace
zero. -/
theorem ker_supertrace_le_of_chain {J : Submodule K (Matrix I I K)}
    (he : ∀ i : Fin r, single (σ i.castSucc) (σ i.succ) (1 : K) ∈ J)
    (hf : ∀ i : Fin r, single (σ i.succ) (σ i.castSucc) (1 : K) ∈ J)
    (hJe : ∀ i : Fin r, ∀ X ∈ J, LieSuper.superCommutator (parityPart (R := K) ε)
      (single (σ i.castSucc) (σ i.succ) (1 : K)) X ∈ J)
    (hJf : ∀ i : Fin r, ∀ X ∈ J, LieSuper.superCommutator (parityPart (R := K) ε)
      (single (σ i.succ) (σ i.castSucc) (1 : K)) X ∈ J) :
    LinearMap.ker (Matrix.supertrace (R := K) ε) ≤ J := by
  -- the matrix units above the diagonal
  have hup : ∀ n : ℕ, ∀ k l : Fin (r + 1), k.val + n + 1 = l.val →
      single (σ k) (σ l) (1 : K) ∈ J := by
    intro n
    induction n with
    | zero =>
      intro k l hkl
      have hk : k.val < r := by omega
      have e1 : k = (⟨k.val, hk⟩ : Fin r).castSucc := Fin.ext rfl
      have e2 : l = (⟨k.val, hk⟩ : Fin r).succ := Fin.ext (by simp; omega)
      rw [e1, e2]
      exact he _
    | succ n ih =>
      intro k l hkl
      have hk : k.val < r := by omega
      have e1 : k = (⟨k.val, hk⟩ : Fin r).castSucc := Fin.ext rfl
      have h1 := ih (⟨k.val, hk⟩ : Fin r).succ l (by simp; omega)
      have h2 := hJe ⟨k.val, hk⟩ _ h1
      rw [superCommutator_single_single ε (σ.injective.ne (Fin.ne_of_val_ne (by simp; omega)))]
        at h2
      rw [e1]
      exact h2
  -- the matrix units below the diagonal
  have hdown : ∀ n : ℕ, ∀ k l : Fin (r + 1), k.val + n + 1 = l.val →
      single (σ l) (σ k) (1 : K) ∈ J := by
    intro n
    induction n with
    | zero =>
      intro k l hkl
      have hk : k.val < r := by omega
      have e1 : k = (⟨k.val, hk⟩ : Fin r).castSucc := Fin.ext rfl
      have e2 : l = (⟨k.val, hk⟩ : Fin r).succ := Fin.ext (by simp; omega)
      rw [e1, e2]
      exact hf _
    | succ n ih =>
      intro k l hkl
      have hl : l.val - 1 < r := by omega
      have e2 : l = (⟨l.val - 1, hl⟩ : Fin r).succ := Fin.ext (by simp; omega)
      have h1 := ih k (⟨l.val - 1, hl⟩ : Fin r).castSucc (by simp; omega)
      have h2 := hJf ⟨l.val - 1, hl⟩ _ h1
      rw [superCommutator_single_single ε (σ.injective.ne (Fin.ne_of_val_ne (by simp; omega)))]
        at h2
      rw [e2]
      exact h2
  have hall : ∀ a b : I, a ≠ b → single a b (1 : K) ∈ J := by
    intro a b hab
    obtain ⟨k, rfl⟩ := σ.surjective a
    obtain ⟨l, rfl⟩ := σ.surjective b
    have hkl : k.val ≠ l.val := fun h => hab (congrArg σ (Fin.ext h))
    rcases lt_or_gt_of_ne hkl with h | h
    · exact hup (l.val - k.val - 1) k l (by omega)
    · exact hdown (k.val - l.val - 1) l k (by omega)
  -- the diagonal matrices
  have hH : ∀ i : Fin r, single (σ i.castSucc) (σ i.castSucc) (1 : K) -
      LieSuper.sign K (ε (σ i.castSucc) + ε (σ i.succ)) • single (σ i.succ) (σ i.succ) (1 : K) ∈
        J := by
    intro i
    rw [← superCommutator_single_single_same]
    exact hJe i _ (hf i)
  have hadj : ∀ i : Fin r, (-1 : K) ^ (ε (σ i.castSucc)).val •
      single (σ i.castSucc) (σ i.castSucc) (1 : K) -
        (-1 : K) ^ (ε (σ i.succ)).val • single (σ i.succ) (σ i.succ) (1 : K) ∈ J := by
    intro i
    have h := J.smul_mem (LieSuper.sign K (ε (σ i.castSucc))) (hH i)
    rw [smul_sub, smul_smul, LieSuper.sign_add, ← mul_assoc, LieSuper.sign_mul_self, one_mul] at h
    exact h
  have htel : ∀ k : Fin (r + 1), (-1 : K) ^ (ε (σ k)).val • single (σ k) (σ k) (1 : K) -
      (-1 : K) ^ (ε (σ 0)).val • single (σ 0) (σ 0) (1 : K) ∈ J := by
    intro k
    induction k using Fin.induction with
    | zero =>
      rw [sub_self]
      exact J.zero_mem
    | succ j ih =>
      have h := J.sub_mem ih (hadj j)
      rwa [sub_sub_sub_cancel_left] at h
  have hdiag : ∀ a b : I, (-1 : K) ^ (ε a).val • single a a (1 : K) -
      (-1 : K) ^ (ε b).val • single b b (1 : K) ∈ J := by
    intro a b
    obtain ⟨k, rfl⟩ := σ.surjective a
    obtain ⟨l, rfl⟩ := σ.surjective b
    have h := J.sub_mem (htel k) (htel l)
    rwa [sub_sub_sub_cancel_right] at h
  exact fun X hX => mem_of_single_mem_of_supertrace ε hall hdiag hX

/-- **Chevalley generators of the matrices of supertrace zero.**  Along a chain
`σ 0, …, σ r` of the basis vectors, the matrix units `E (σ i) (σ (i + 1))` and
`E (σ (i + 1)) (σ i)` with their supercommutators are Chevalley generators of the Lie
superalgebra of the matrices of supertrace zero, when the supertrace of the identity is not
zero. -/
theorem exists_cartanDatum_ker_supertrace (hε : Matrix.supertrace ε (1 : Matrix I I K) ≠ 0) :
    ∃ d : (ofSubmodule (parityPart (R := K) ε) (LinearMap.ker (Matrix.supertrace (R := K) ε))
        (ker_supertrace_closed ε) (ker_supertrace_graded ε)).CartanDatum (Fin r),
      d.A = chainMatrix ε σ ∧ d.p = fun i => ε (σ i.castSucc) + ε (σ i.succ) := by
  have hne : ∀ i : Fin r, σ i.castSucc ≠ σ i.succ := fun i =>
    σ.injective.ne (Fin.castSucc_lt_succ (i := i)).ne
  let e : Fin r → LinearMap.ker (Matrix.supertrace (R := K) ε) := fun i =>
    ⟨single (σ i.castSucc) (σ i.succ) 1, single_mem_ker_supertrace ε (hne i)⟩
  let f : Fin r → LinearMap.ker (Matrix.supertrace (R := K) ε) := fun i =>
    ⟨single (σ i.succ) (σ i.castSucc) 1, single_mem_ker_supertrace ε (hne i).symm⟩
  have hbr : ∀ x y : LinearMap.ker (Matrix.supertrace (R := K) ε),
      (((ofSubmodule (parityPart (R := K) ε) (LinearMap.ker (Matrix.supertrace (R := K) ε))
        (ker_supertrace_closed ε) (ker_supertrace_graded ε)).bracket x y :
          LinearMap.ker (Matrix.supertrace (R := K) ε)) : Matrix I I K) =
        LieSuper.superCommutator (parityPart (R := K) ε) (x : Matrix I I K) (y : Matrix I I K) :=
    fun _ _ => rfl
  have hh : ∀ i : Fin r,
      (((ofSubmodule (parityPart (R := K) ε) (LinearMap.ker (Matrix.supertrace (R := K) ε))
        (ker_supertrace_closed ε) (ker_supertrace_graded ε)).bracket (e i) (f i) :
          LinearMap.ker (Matrix.supertrace (R := K) ε)) : Matrix I I K) =
        diagonal (chainDiag ε σ i) := fun i => by
    rw [diagonal_chainDiag]
    exact superCommutator_single_single_same ε _ _
  refine ⟨{ A := chainMatrix ε σ
            p := fun i => ε (σ i.castSucc) + ε (σ i.succ)
            h := fun i => (ofSubmodule (parityPart (R := K) ε)
              (LinearMap.ker (Matrix.supertrace (R := K) ε)) (ker_supertrace_closed ε)
              (ker_supertrace_graded ε)).bracket (e i) (f i)
            e := e
            f := f
            e_mem := fun i => single_mem_parityPart ε _ _
            f_mem := fun i => by
              change single (σ i.succ) (σ i.castSucc) (1 : K) ∈ parityPart ε _
              rw [add_comm]
              exact single_mem_parityPart ε _ _
            bracket_e_f := fun i => rfl
            bracket_e_f_ne := fun i j hij => Subtype.ext (superCommutator_single_single_of_ne ε
              (σ.injective.ne fun h => hij (Fin.succ_injective _ h))
              (σ.injective.ne fun h => hij (Fin.castSucc_injective _ h).symm))
            bracket_h_h := fun i j => Subtype.ext (by
              rw [hbr, hh i, hh j, superCommutator_diagonal_diagonal]
              rfl)
            bracket_h_e := fun i j => Subtype.ext (by
              rw [hbr, hh i]
              exact superCommutator_diagonal_single ε _ _ _)
            bracket_h_f := fun i j => Subtype.ext (by
              rw [hbr, hh i]
              change LieSuper.superCommutator (parityPart (R := K) ε) (diagonal (chainDiag ε σ i))
                (single (σ j.succ) (σ j.castSucc) (1 : K)) =
                  -chainMatrix ε σ i j • single (σ j.succ) (σ j.castSucc) (1 : K)
              rw [superCommutator_diagonal_single, chainMatrix, neg_sub])
            linearIndependent_h := Fintype.linearIndependent_iff.2 fun v hv => by
              have h0 : v = 0 := eq_zero_of_sum_mul_chainDiag ε σ fun k => by
                have h1 := congrArg (fun x : LinearMap.ker (Matrix.supertrace (R := K) ε) =>
                  (x : Matrix I I K) (σ k) (σ k)) hv
                simp only [Submodule.coe_sum, Submodule.coe_smul, hh, Matrix.sum_apply,
                  Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul, ZeroMemClass.coe_zero,
                  Matrix.zero_apply] at h1
                exact h1
              intro i
              rw [h0]
              rfl
            det_ne_zero := det_chainMatrix_ne_zero ε σ hε
            lieSpan_eq_top := ?_ }, rfl, rfl⟩
  refine eq_top_iff.2 fun x _ => (Submodule.mem_sInf).2 fun N hN => ?_
  have hJ : LinearMap.ker (Matrix.supertrace (R := K) ε) ≤
      N.map (LinearMap.ker (Matrix.supertrace (R := K) ε)).subtype :=
    ker_supertrace_le_of_chain ε σ
      (fun i => Submodule.mem_map.2 ⟨e i, hN.1 (Or.inl ⟨i, rfl⟩), rfl⟩)
      (fun i => Submodule.mem_map.2 ⟨f i, hN.1 (Or.inr ⟨i, rfl⟩), rfl⟩)
      (fun i X hX => by
        obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hX
        exact Submodule.mem_map.2 ⟨_, hN.2 _ (Or.inl ⟨i, rfl⟩) y hy, rfl⟩)
      (fun i X hX => by
        obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hX
        exact Submodule.mem_map.2 ⟨_, hN.2 _ (Or.inr ⟨i, rfl⟩) y hy, rfl⟩)
  obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.1 (hJ x.2)
  have hyx' : y = x := Subtype.ext hyx
  exact hyx' ▸ hy

end Chain

section Transport

variable {L L' : Type*} [AddCommGroup L] [Module K L] [AddCommGroup L'] [Module K L']

/-- Chevalley generators are carried along an isomorphism, with the same matrix and the same
parities. -/
theorem CartanDatum.exists_of_isIsomorphic {g : LieSuperalgebraB K L}
    {g' : LieSuperalgebraB K L'} {ι : Type*} [Fintype ι] [DecidableEq ι] (d : g.CartanDatum ι)
    (h : g.IsIsomorphic g') : ∃ d' : g'.CartanDatum ι, d'.A = d.A ∧ d'.p = d.p := by
  obtain ⟨ψ, hψp, hψb⟩ := h
  refine ⟨{ A := d.A
            p := d.p
            h := fun i => ψ (d.h i)
            e := fun i => ψ (d.e i)
            f := fun i => ψ (d.f i)
            e_mem := fun i => hψp _ _ (d.e_mem i)
            f_mem := fun i => hψp _ _ (d.f_mem i)
            bracket_e_f := fun i => by rw [← hψb, d.bracket_e_f]
            bracket_e_f_ne := fun i j hij => by rw [← hψb, d.bracket_e_f_ne i j hij, map_zero]
            bracket_h_h := fun i j => by rw [← hψb, d.bracket_h_h, map_zero]
            bracket_h_e := fun i j => by rw [← hψb, d.bracket_h_e, map_smul]
            bracket_h_f := fun i j => by rw [← hψb, d.bracket_h_f, map_smul]
            linearIndependent_h := d.linearIndependent_h.map' ψ.toLinearMap ψ.ker
            det_ne_zero := d.det_ne_zero
            lieSpan_eq_top := ?_ }, rfl, rfl⟩
  refine eq_top_iff.2 fun x' _ => (Submodule.mem_sInf).2 fun N' hN' => ?_
  have hle : g.lieSpan (Set.range d.e ∪ Set.range d.f) ≤ N'.comap ψ.toLinearMap := by
    refine g.lieSpan_le ?_ ?_
    · rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact hN'.1 (Or.inl ⟨i, rfl⟩)
      · exact hN'.1 (Or.inr ⟨i, rfl⟩)
    · rintro x hx y hy
      change ψ (g.bracket x y) ∈ N'
      rw [hψb]
      refine hN'.2 _ ?_ _ hy
      rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
  have hx : ψ.symm x' ∈ N'.comap ψ.toLinearMap := hle (by rw [d.lieSpan_eq_top]; trivial)
  simpa using hx

/-- A matrix whose rows, rescaled, form the matrix of Chevalley generators is invertible. -/
theorem CartanDatum.HasGram.det_ne_zero {g : LieSuperalgebraB K L} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {d : g.CartanDatum ι} {G : Matrix ι ι K} {p : ι → ZMod 2}
    (hd : d.HasGram G p) : G.det ≠ 0 := by
  obtain ⟨-, c, -, hA⟩ := hd
  have h : d.A = diagonal c * G := by
    ext i j
    rw [diagonal_mul, hA]
  have hdet := d.det_ne_zero
  rw [h, det_mul] at hdet
  exact right_ne_zero_of_mul hdet

end Transport

section SpecialLinear

/-- The chain of the basis vectors of the super vector space of `sl(a + 1 | b + 1)`: the even
vectors first. -/
def slChain (a b : ℕ) : Fin (a + b + 1 + 1) ≃ Fin (a + 1) ⊕ Fin (b + 1) :=
  (finCongr (by omega)).trans finSumFinEquiv.symm

/-- The parities along the chain of `sl(a + 1 | b + 1)`: the first `a + 1` vectors are even,
the others odd. -/
theorem blockParity_slChain (a b : ℕ) (k : Fin (a + b + 1 + 1)) :
    blockParity (Fin (a + 1)) (Fin (b + 1)) (slChain a b k) = if k.val ≤ a then 0 else 1 := by
  change blockParity (Fin (a + 1)) (Fin (b + 1))
    (finSumFinEquiv.symm (Fin.cast (by omega : a + b + 1 + 1 = a + 1 + (b + 1)) k)) = _
  rcases Nat.lt_or_ge k.val (a + 1) with h | h
  · have e : Fin.cast (by omega : a + b + 1 + 1 = a + 1 + (b + 1)) k =
        Fin.castAdd (b + 1) ⟨k.val, h⟩ := Fin.ext rfl
    rw [e, finSumFinEquiv_symm_apply_castAdd, if_pos (by omega)]
    rfl
  · have e : Fin.cast (by omega : a + b + 1 + 1 = a + 1 + (b + 1)) k =
        Fin.natAdd (a + 1) ⟨k.val - (a + 1), by omega⟩ := Fin.ext (by simp; omega)
    rw [e, finSumFinEquiv_symm_apply_natAdd, if_neg (by omega)]
    rfl

/-- The supertrace of the identity of a super vector space of dimension `(a + 1 | b + 1)` is
not zero for `a ≠ b`. -/
theorem supertrace_one_blockParity_ne_zero [CharZero K] {a b : ℕ} (hab : a ≠ b) :
    Matrix.supertrace (blockParity (Fin (a + 1)) (Fin (b + 1)))
      (1 : Matrix (Fin (a + 1) ⊕ Fin (b + 1)) (Fin (a + 1) ⊕ Fin (b + 1)) K) ≠ 0 := by
  rw [supertrace_apply, Fintype.sum_sum_type]
  simp only [blockParity, Sum.elim_inl, Sum.elim_inr, one_apply_eq, mul_one, ZMod.val_zero,
    pow_zero, ZMod.val_one, pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  intro h
  have h' : ((a : K) + 1) = (b : K) + 1 := by
    push_cast at h
    linear_combination h
  have h'' : a + 1 = b + 1 := by exact_mod_cast h'
  exact hab (by omega)

/-- The matrix of the Chevalley generators of the chain of `sl(a + 1 | b + 1)` is the Gram
matrix `gramA` with the rows after the odd node negated. -/
theorem chainMatrix_slChain (a b : ℕ) (i j : Fin (a + b + 1)) :
    chainMatrix (K := K) (blockParity (Fin (a + 1)) (Fin (b + 1))) (slChain a b) i j =
      (if i.val ≤ a then (1 : K) else -1) * gramA K a b i j := by
  have hs : LieSuper.sign K ((if i.castSucc.val ≤ a then (0 : ZMod 2) else 1) +
      (if i.succ.val ≤ a then (0 : ZMod 2) else 1)) = if i.val = a then -1 else 1 := by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | omega | simp [h11, LieSuper.sign_zero, LieSuper.sign_one]
  rw [chainMatrix, chainDiag_apply, chainDiag_apply, blockParity_slChain, blockParity_slChain, hs]
  simp only [Fin.val_castSucc, Fin.val_succ, gramA, chainGram, Fin.ext_iff]
  split_ifs <;> first | omega | norm_num

variable {L : Type*} [AddCommGroup L] [Module K L]

/-- **Chevalley generators of `sl(a + 1 | b + 1)`.**  For `a ≠ b`, a Lie superalgebra isomorphic
to `sl(a + 1 | b + 1)` has Chevalley generators whose matrix is, up to signs of its rows, the
Gram matrix `gramA` of the simple roots `ε_1 - ε_2, …, ε_(a+1) - δ_1, …, δ_b - δ_(b+1)`, with
one odd node, the node `a`. -/
theorem IsSl.exists_cartanDatum [CharZero K] {g : LieSuperalgebraB K L} {a b : ℕ} (hab : a ≠ b)
    (hg : g.IsSl (a + 1) (b + 1)) :
    ∃ d : g.CartanDatum (Fin (a + b + 1)), d.HasGram (gramA K a b) (parityAt (a + b + 1) a) := by
  obtain ⟨d, hA, hp⟩ := exists_cartanDatum_ker_supertrace (K := K)
    (blockParity (Fin (a + 1)) (Fin (b + 1))) (slChain a b) (supertrace_one_blockParity_ne_zero hab)
  obtain ⟨d', hA', hp'⟩ := d.exists_of_isIsomorphic
    ((ofSubmodule_isSubquotientOf _ _ _ _).isIsomorphic hg)
  refine ⟨d', ?_, fun i => if i.val ≤ a then 1 else -1, fun i => ?_, fun i j => ?_⟩
  · rw [hp', hp]
    funext i
    rw [blockParity_slChain, blockParity_slChain]
    simp only [Fin.val_castSucc, Fin.val_succ, parityAt]
    split_ifs <;> first | omega | decide
  · change (if i.val ≤ a then (1 : K) else -1) ≠ 0
    split_ifs <;> norm_num
  · rw [hA', hA, chainMatrix_slChain]

/-- The Gram matrix `gramA` of the simple roots of `sl(a + 1 | b + 1)` is invertible for
`a ≠ b`. -/
theorem det_gramA_ne_zero [CharZero K] {a b : ℕ} (hab : a ≠ b) : (gramA K a b).det ≠ 0 := by
  obtain ⟨d, hd⟩ := IsSl.exists_cartanDatum hab (ofSubmodule_isSubquotientOf
    (parityPart (R := K) (blockParity (Fin (a + 1)) (Fin (b + 1))))
    (LinearMap.ker (Matrix.supertrace (R := K) (blockParity (Fin (a + 1)) (Fin (b + 1)))))
    (ker_supertrace_closed _) (ker_supertrace_graded _))
  exact hd.det_ne_zero

/-- **Recognition of `sl(a + 1 | b + 1)`.**  For `a ≠ b`, a simple Lie superalgebra with
Chevalley generators whose matrix is, up to rescaling of its rows, the Gram matrix `gramA`, with
one odd node, the node `a`, is isomorphic to `sl(a + 1 | b + 1)`. -/
theorem CartanDatum.isSl_of_hasGram [CharZero K] {g : LieSuperalgebraB K L} {a b : ℕ}
    (hab : a ≠ b) (d : g.CartanDatum (Fin (a + b + 1))) (hs : g.IsSimple)
    (hd : d.HasGram (gramA K a b) (parityAt (a + b + 1) a)) : g.IsSl (a + 1) (b + 1) := by
  have hM := ofSubmodule_isSubquotientOf
    (parityPart (R := K) (blockParity (Fin (a + 1)) (Fin (b + 1))))
    (LinearMap.ker (Matrix.supertrace (R := K) (blockParity (Fin (a + 1)) (Fin (b + 1)))))
    (ker_supertrace_closed _) (ker_supertrace_graded _)
  obtain ⟨d', hd'⟩ := IsSl.exists_cartanDatum hab hM
  have hs' := ofSubmodule_ker_supertrace_isSimple (F := K) (a + 1) (b + 1) (by omega) (by omega)
  exact hM.of_isIsomorphic (d'.isIsomorphic_of_hasGram d hs' hs hd' hd)

end SpecialLinear

end LieSuperalgebraB
