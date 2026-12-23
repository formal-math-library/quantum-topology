import Canon.LieSuper.Classical
import Canon.Lemmas.LieSuper.Classical
import Canon.Lemmas.LieSuper.OfSubmodule
import Canon.Lemmas.LieSuper.SuperCenter
import Canon.Lemmas.LieSuper.SuperMatrix
import Mathlib.Tactic.LinearCombination

/-!
# The Lie superalgebras `sl(m|n)` and `psl(n|n)` are simple

The matrices have entries in a field `F`, of characteristic zero where simplicity is proved.

* `LieSuperalgebraB.ofSubmodule_ker_supertrace_isSimple`: the matrices of size `m + n` of
  supertrace zero, with the supercommutator, form a simple Lie superalgebra when `m ≠ n` and
  `m + n ≥ 2`.
* `LieSuperalgebraB.eq_zero_of_mem_ker_supertrace`: for `m + n ≤ 1` the only matrix of size `m + n`
  of supertrace zero is zero.
* `LieSuperalgebraB.modCentral_ker_supertrace_isSimple`: the matrices of size `n + n` of supertrace
  zero and trace zero, with the supercommutator followed by the projection along the scalar
  matrices, form a simple Lie superalgebra when `n ≥ 2`.

A graded ideal is turned into a subspace `J` of matrices that is stable under the projected
supercommutators with the homogeneous matrices of the Lie superalgebra. A nonzero odd matrix of
`J` has a nonzero projected anticommutator with an odd matrix unit, a nonzero even matrix of `J`
gives an off-diagonal matrix unit in `J` by brackets with matrix units, and one off-diagonal
matrix unit in `J` gives all of them and the brackets of opposite matrix units, which are
diagonal.
-/

namespace LieSuperalgebraB

open Matrix

variable {F : Type*} [Field F]

section MatrixUnits

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ZMod 2)

omit [Fintype ι] in
/-- A matrix unit is homogeneous, of degree the sum of the degrees of its two indices. -/
theorem single_mem_parityPart (a b : ι) :
    single a b (1 : F) ∈ parityPart (R := F) ε (ε a + ε b) := by
  intro a' b' h
  rw [single_apply, if_neg]
  rintro ⟨rfl, rfl⟩
  exact h rfl

/-- An off-diagonal matrix unit has supertrace zero. -/
theorem single_mem_ker_supertrace {a b : ι} (h : a ≠ b) :
    single a b (1 : F) ∈ LinearMap.ker (supertrace (R := F) ε) := by
  rw [LinearMap.mem_ker, supertrace_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [single_apply, if_neg (fun hc => h (hc.1.trans hc.2.symm)), mul_zero]

/-- An off-diagonal matrix unit has trace zero. -/
theorem single_mem_ker_trace {a b : ι} (h : a ≠ b) :
    single a b (1 : F) ∈ LinearMap.ker (Matrix.traceLinearMap ι F F) :=
  LinearMap.mem_ker.2 (trace_single_eq_of_ne a b 1 h)

end MatrixUnits

/-! ### Subspaces of matrices stable under projected supercommutators -/

section Stable

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ZMod 2}
  {V J : Submodule F (Matrix ι ι F)} {κ : F}
  (hJ : ∀ (i j : ZMod 2) (X Y : Matrix ι ι F), X ∈ V → X ∈ parityPart (R := F) ε i → Y ∈ J →
    Y ∈ parityPart (R := F) ε j →
    X * Y - (-1 : F) ^ (i.val * j.val) • (Y * X) -
      (Matrix.trace (X * Y - (-1 : F) ^ (i.val * j.val) • (Y * X)) * κ) • (1 : Matrix ι ι F) ∈ J)

include hJ

/-- The commutator of a matrix of `V` with a matrix of `J`, one of them even, is in `J`. -/
theorem comm_mem_of_stable {X Y : Matrix ι ι F} {i j : ZMod 2} (hij : i = 0 ∨ j = 0)
    (hXV : X ∈ V) (hX : X ∈ parityPart (R := F) ε i) (hY : Y ∈ J)
    (hYj : Y ∈ parityPart (R := F) ε j) : X * Y - Y * X ∈ J := by
  have h := hJ i j X Y hXV hX hY hYj
  have ht : Matrix.trace (X * Y - Y * X) = 0 := by
    rw [trace_sub, trace_mul_comm X Y, sub_self]
  rcases hij with rfl | rfl
  · simpa [ht] using h
  · simpa [ht] using h

/-- The projected anticommutator of an odd matrix of `V` with an odd matrix of `J` is in `J`. -/
theorem anticomm_mem_of_stable {X Y : Matrix ι ι F} (hXV : X ∈ V)
    (hX : X ∈ parityPart (R := F) ε 1) (hY : Y ∈ J) (hYj : Y ∈ parityPart (R := F) ε 1) :
    X * Y + Y * X - (Matrix.trace (X * Y + Y * X) * κ) • (1 : Matrix ι ι F) ∈ J := by
  have h := hJ 1 1 X Y hXV hX hY hYj
  simpa [ZMod.val_one, sub_neg_eq_add] using h

variable (hV : ∀ a b : ι, a ≠ b → single a b (1 : F) ∈ V)

include hV

/-- A stable subspace with a nonzero odd matrix has a nonzero even matrix, if the projection does
not kill the anticommutators of the odd matrix units. -/
theorem exists_even_mem_of_stable (hκ : 2 * κ ≠ 1) {W : Matrix ι ι F} (hW : W ∈ J)
    (hW1 : W ∈ parityPart (R := F) ε 1) (hne : W ≠ 0) :
    ∃ T : Matrix ι ι F, T ∈ J ∧ T ∈ parityPart (R := F) ε 0 ∧ T ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hne
  ext a b
  by_cases hab : ε a + ε b = 1
  swap
  · exact hW1 a b hab
  have hba : b ≠ a := by
    rintro rfl
    rcases ZMod.two_eq_zero_or_one (ε b) with h | h <;> rw [h] at hab <;>
      exact absurd hab (by decide)
  have hE : single b a (1 : F) ∈ parityPart (R := F) ε 1 := by
    have h := single_mem_parityPart (F := F) ε b a
    rwa [add_comm, hab] at h
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hT := anticomm_mem_of_stable hJ (hV b a hba) hE hW hW1
  have hT0 : single b a (1 : F) * W + W * single b a (1 : F) -
      (Matrix.trace (single b a (1 : F) * W + W * single b a (1 : F)) * κ) •
        (1 : Matrix ι ι F) ∈ parityPart (R := F) ε 0 := by
    refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_)
      (Submodule.smul_mem _ _ (one_mem_parityPart ε))
    · exact h11 ▸ mul_mem_parityPart ε 1 1 _ _ hE hW1
    · exact h11 ▸ mul_mem_parityPart ε 1 1 _ _ hW1 hE
  have e := congrFun (congrFun (hcon _ hT hT0) a) a
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
    one_apply_eq, single_mul_apply_of_ne _ _ _ _ _ hba.symm, mul_single_apply_same, trace_add,
    trace_single_mul, trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul, mul_one,
    one_mul, zero_add] at e
  have h2 : W a b * (1 - 2 * κ) = 0 := by linear_combination e
  rcases mul_eq_zero.1 h2 with h | h
  · exact h
  · exact absurd (by linear_combination -h) hκ

/-- A stable subspace with a nonzero even matrix contains an off-diagonal matrix unit, if it
contains no nonzero scalar matrix. -/
theorem exists_single_mem_of_stable [CharZero F] (hs : ∀ t : F, t • (1 : Matrix ι ι F) ∈ J → t = 0)
    {T : Matrix ι ι F} (hT : T ∈ J) (hT0 : T ∈ parityPart (R := F) ε 0) (hne : T ≠ 0) :
    ∃ a b : ι, a ≠ b ∧ single a b (1 : F) ∈ J := by
  have h00 : (0 : ZMod 2) + 0 = 0 := by decide
  by_cases hoff : ∃ a b : ι, a ≠ b ∧ T b a ≠ 0
  · obtain ⟨a, b, hab, hTba⟩ := hoff
    have hpar : ε a + ε b = 0 := by
      by_contra h
      exact hTba (hT0 b a (by rwa [add_comm]))
    have hE : single a b (1 : F) ∈ parityPart (R := F) ε 0 := hpar ▸ single_mem_parityPart ε a b
    have h1 := comm_mem_of_stable hJ (Or.inl rfl) (hV a b hab) hE hT hT0
    have h1' : single a b (1 : F) * T - T * single a b (1 : F) ∈ parityPart (R := F) ε 0 :=
      Submodule.sub_mem _ (h00 ▸ mul_mem_parityPart ε 0 0 _ _ hE hT0)
        (h00 ▸ mul_mem_parityPart ε 0 0 _ _ hT0 hE)
    have h2 := comm_mem_of_stable hJ (Or.inl rfl) (hV a b hab) hE h1 h1'
    have hEE : single a b (1 : F) * single a b (1 : F) = 0 :=
      single_mul_single_of_ne 1 a b a hab.symm 1
    have hETE : single a b (1 : F) * T * single a b (1 : F) = T b a • single a b (1 : F) := by
      rw [single_mul_mul_single, smul_single, one_mul, mul_one, smul_eq_mul, mul_one]
    have e : single a b (1 : F) * (single a b (1 : F) * T - T * single a b (1 : F)) -
        (single a b (1 : F) * T - T * single a b (1 : F)) * single a b (1 : F) =
        (-2 * T b a) • single a b (1 : F) := by
      rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, hEE, zero_mul, mul_assoc T, hEE, mul_zero,
        hETE, mul_smul]
      module
    rw [e] at h2
    exact ⟨a, b, hab, (Submodule.smul_mem_iff J (mul_ne_zero (by norm_num) hTba)).1 h2⟩
  · push Not at hoff
    have hex : ∃ a b : ι, T a a ≠ T b b := by
      by_contra hall
      push Not at hall
      rcases isEmpty_or_nonempty ι with hι | ⟨⟨a₀⟩⟩
      · exact hne (by ext a; exact (hι.false a).elim)
      · have hT' : T = T a₀ a₀ • (1 : Matrix ι ι F) := by
          ext a b
          by_cases h : a = b
          · subst h
            simp [hall a a₀]
          · simp [h, hoff b a (Ne.symm h)]
        have ht := hs (T a₀ a₀) (hT' ▸ hT)
        exact hne (by rw [hT', ht, zero_smul])
    obtain ⟨a, b, hab'⟩ := hex
    have hab : a ≠ b := by
      rintro rfl
      exact hab' rfl
    have h1 := comm_mem_of_stable hJ (Or.inr rfl) (hV a b hab) (single_mem_parityPart ε a b) hT hT0
    have e : single a b (1 : F) * T - T * single a b (1 : F) =
        (T b b - T a a) • single a b (1 : F) := by
      ext i j
      by_cases hi : i = a <;> by_cases hj : j = b
      · subst hi hj
        simp
      · subst hi
        have h0 : T b j = 0 := hoff j b hj
        simp [h0, hj, Ne.symm hj]
      · subst hj
        have h0 : T i a = 0 := hoff a i (Ne.symm hi)
        simp [h0, hi, Ne.symm hi]
      · simp [hi, hj, Ne.symm hi, Ne.symm hj]
    rw [e] at h1
    exact ⟨a, b, hab, (Submodule.smul_mem_iff J (sub_ne_zero.2 (Ne.symm hab'))).1 h1⟩

/-- The bracket with a matrix unit on the right moves the column of a matrix unit of a stable
subspace. -/
theorem single_mem_of_stable_right {a b c : ι} (hca : c ≠ a) (hcb : c ≠ b)
    (h : single a b (1 : F) ∈ J) : single a c (1 : F) ∈ J := by
  have h' := hJ _ _ _ _ (hV b c hcb.symm) (single_mem_parityPart ε b c) h
    (single_mem_parityPart ε a b)
  rw [single_mul_single_of_ne 1 b c a hca 1, single_mul_single_same, mul_one, zero_sub, trace_neg,
    trace_smul, trace_single_eq_of_ne _ _ _ hca.symm, smul_zero, neg_zero, zero_mul, zero_smul,
    sub_zero] at h'
  have h'' := J.neg_mem h'
  rw [neg_neg] at h''
  exact (Submodule.smul_mem_iff J (pow_ne_zero _ (by norm_num))).1 h''

/-- The bracket with a matrix unit on the left moves the row of a matrix unit of a stable
subspace. -/
theorem single_mem_of_stable_left {a b c : ι} (hca : c ≠ a) (hcb : c ≠ b)
    (h : single a b (1 : F) ∈ J) : single c b (1 : F) ∈ J := by
  have h' := hJ _ _ _ _ (hV c a hca) (single_mem_parityPart ε c a) h
    (single_mem_parityPart ε a b)
  rw [single_mul_single_same, single_mul_single_of_ne 1 a b c hcb.symm 1, mul_one, smul_zero,
    sub_zero, trace_single_eq_of_ne _ _ _ hcb, zero_mul, zero_smul, sub_zero] at h'
  exact h'

/-- A stable subspace that contains one off-diagonal matrix unit contains all of them, if any two
indices have equal degrees or leave room for a third index. -/
theorem single_mem_of_stable [CharZero F] (h3 : ∀ a b : ι, a ≠ b → (∃ c, c ≠ a ∧ c ≠ b) ∨ ε a = ε b)
    {a b : ι} (hab : a ≠ b) (h : single a b (1 : F) ∈ J) (i j : ι) (hij : i ≠ j) :
    single i j (1 : F) ∈ J := by
  have L1 : ∀ {a b : ι}, single a b (1 : F) ∈ J → ∀ c, c ≠ a → single a c (1 : F) ∈ J := by
    intro a b h c hca
    by_cases hcb : c = b
    · rwa [hcb]
    · exact single_mem_of_stable_right hJ hV hca hcb h
  have L2 : ∀ {a b : ι}, single a b (1 : F) ∈ J → ∀ c, c ≠ b → single c b (1 : F) ∈ J := by
    intro a b h c hcb
    by_cases hca : c = a
    · rwa [hca]
    · exact single_mem_of_stable_left hJ hV hca hcb h
  have L3 : single b a (1 : F) ∈ J := by
    rcases h3 a b hab with ⟨c, hca, hcb⟩ | hε
    · exact L1 (L2 (L1 h c hca) b hcb.symm) a hab
    · have h00 : (0 : ZMod 2) + 0 = 0 := by decide
      have hEba : single b a (1 : F) ∈ parityPart (R := F) ε 0 := by
        have h := single_mem_parityPart (F := F) ε b a
        rwa [hε, CharTwo.add_self_eq_zero] at h
      have hEab : single a b (1 : F) ∈ parityPart (R := F) ε 0 := by
        have h := single_mem_parityPart (F := F) ε a b
        rwa [hε, CharTwo.add_self_eq_zero] at h
      have h1 := comm_mem_of_stable hJ (Or.inl rfl) (hV b a hab.symm) hEba h hEab
      have h1' : single b a (1 : F) * single a b (1 : F) -
          single a b (1 : F) * single b a (1 : F) ∈ parityPart (R := F) ε 0 :=
        Submodule.sub_mem _ (h00 ▸ mul_mem_parityPart ε 0 0 _ _ hEba hEab)
          (h00 ▸ mul_mem_parityPart ε 0 0 _ _ hEab hEba)
      have h2 := comm_mem_of_stable hJ (Or.inl rfl) (hV b a hab.symm) hEba h1 h1'
      have e : single b a (1 : F) * (single b a (1 : F) * single a b (1 : F) -
            single a b (1 : F) * single b a (1 : F)) -
          (single b a (1 : F) * single a b (1 : F) - single a b (1 : F) * single b a (1 : F)) *
            single b a (1 : F) = (-2 : F) • single b a (1 : F) := by
        rw [single_mul_single_same, single_mul_single_same, mul_one, mul_sub, sub_mul,
          single_mul_single_of_ne 1 b a b hab 1, single_mul_single_same,
          single_mul_single_same, single_mul_single_of_ne 1 a a b hab 1, mul_one]
        module
      rw [e] at h2
      exact (Submodule.smul_mem_iff J (by norm_num)).1 h2
  by_cases hja : j = a
  · subst hja
    exact L2 L3 i hij
  · exact L2 (L1 h j hja) i hij

/-- A stable subspace that contains the off-diagonal matrix units contains the differences of
the diagonal matrix units of equal degree. -/
theorem single_sub_single_mem_of_stable
    (hall : ∀ i j : ι, i ≠ j → single i j (1 : F) ∈ J) {a b : ι} (hab : a ≠ b) (hε : ε a = ε b) :
    single a a (1 : F) - single b b (1 : F) ∈ J := by
  have hE : ∀ a b : ι, ε a = ε b → single a b (1 : F) ∈ parityPart (R := F) ε 0 := by
    intro a b hε
    have h := single_mem_parityPart (F := F) ε a b
    rwa [hε, CharTwo.add_self_eq_zero] at h
  have h := comm_mem_of_stable hJ (Or.inl rfl) (hV a b hab) (hE a b hε) (hall b a hab.symm)
    (hE b a hε.symm)
  rwa [single_mul_single_same, single_mul_single_same, mul_one] at h

end Stable

/-! ### The Lie superalgebra `sl(m|n)` -/

section Sl

/-- A subspace that contains the off-diagonal matrix units and the differences of the signed
diagonal matrix units contains the matrices of supertrace zero. -/
theorem mem_of_single_mem_of_supertrace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ZMod 2) {J : Submodule F (Matrix ι ι F)}
    (hall : ∀ i j : ι, i ≠ j → single i j (1 : F) ∈ J)
    (hdiag : ∀ i j : ι, (-1 : F) ^ (ε i).val • single i i (1 : F) -
      (-1 : F) ^ (ε j).val • single j j (1 : F) ∈ J)
    {X : Matrix ι ι F} (hX : X ∈ LinearMap.ker (supertrace (R := F) ε)) : X ∈ J := by
  rw [LinearMap.mem_ker, supertrace_apply] at hX
  have hX' : X = ∑ i, single i i (X i i) +
      ∑ i, ∑ j ∈ Finset.univ.erase i, single i j (X i j) := by
    conv_lhs => rw [matrix_eq_sum_single X]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Finset.add_sum_erase _ (fun j => single i j (X i j)) (Finset.mem_univ i)).symm
  rw [hX']
  refine J.add_mem ?_ (J.sum_mem fun i _ => J.sum_mem fun j hj => ?_)
  · rcases isEmpty_or_nonempty ι with h | ⟨⟨i₀⟩⟩
    · simp
    · have hsq : ∀ k : ℕ, (-1 : F) ^ k * (-1 : F) ^ k = 1 := by
        intro k
        rw [← pow_add, ← two_mul, pow_mul]
        simp
      have e : ∑ i, single i i (X i i) = ∑ i, ((-1 : F) ^ (ε i).val * X i i) •
          ((-1 : F) ^ (ε i).val • single i i (1 : F) -
            (-1 : F) ^ (ε i₀).val • single i₀ i₀ (1 : F)) := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hX, zero_smul, sub_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, smul_single, smul_eq_mul, mul_one, mul_right_comm, hsq, one_mul]
      rw [e]
      exact J.sum_mem fun i _ => J.smul_mem _ (hdiag i i₀)
  · have h := J.smul_mem (X i j) (hall i j (Finset.ne_of_mem_erase hj).symm)
    rwa [smul_single, smul_eq_mul, mul_one] at h

/-- The Lie superalgebra `sl(m|n)` of the matrices of size `m + n` of supertrace zero, with the
supercommutator, is simple for `m ≠ n` and `m + n ≥ 2`. -/
theorem ofSubmodule_ker_supertrace_isSimple [CharZero F] (m n : ℕ) (hmn : m ≠ n) (h2 : 2 ≤ m + n) :
    (ofSubmodule (parityPart (R := F) (blockParity (Fin m) (Fin n)))
        (LinearMap.ker (supertrace (R := F) (blockParity (Fin m) (Fin n))))
        (ker_supertrace_closed (blockParity (Fin m) (Fin n)))
        (ker_supertrace_graded (blockParity (Fin m) (Fin n)))).IsSimple := by
  have hV : ∀ a b : Fin m ⊕ Fin n, a ≠ b → single a b (1 : F) ∈
      LinearMap.ker (supertrace (R := F) (blockParity (Fin m) (Fin n))) :=
    fun a b hab => single_mem_ker_supertrace _ hab
  have hE : ∀ a b : Fin m ⊕ Fin n,
      blockParity (Fin m) (Fin n) a = blockParity (Fin m) (Fin n) b →
      single a b (1 : F) ∈ parityPart (R := F) (blockParity (Fin m) (Fin n)) 0 := by
    intro a b hε
    have h := single_mem_parityPart (F := F) (blockParity (Fin m) (Fin n)) a b
    rwa [hε, CharTwo.add_self_eq_zero] at h
  refine ⟨?_, fun I hI => ?_⟩
  · have hpair : ∃ a b : Fin m ⊕ Fin n, a ≠ b ∧
        blockParity (Fin m) (Fin n) a = blockParity (Fin m) (Fin n) b := by
      rcases Nat.lt_or_ge m 2 with hm | hm
      · exact ⟨Sum.inr ⟨0, by omega⟩, Sum.inr ⟨1, by omega⟩, by simp, rfl⟩
      · exact ⟨Sum.inl ⟨0, by omega⟩, Sum.inl ⟨1, by omega⟩, by simp, rfl⟩
    obtain ⟨a, b, hab, hε⟩ := hpair
    refine ⟨⟨_, hV a b hab⟩, ⟨_, hV b a hab.symm⟩, fun h => ?_⟩
    have h1 := congrArg Subtype.val h
    rw [ofSubmodule_bracket, LieSuper.superCommutator_of_mem (hE a b hε) (hE b a hε.symm)] at h1
    have h3 := congrFun (congrFun h1 a) a
    simp [hab.symm] at h3
  · by_cases hbot : I = ⊥
    · exact Or.inl hbot
    right
    let J : Submodule F (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F) :=
      I.map (Submodule.subtype
        (LinearMap.ker (supertrace (R := F) (blockParity (Fin m) (Fin n)))))
    have hJ0 : ∀ (i j : ZMod 2) (X Y : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F),
        X ∈ LinearMap.ker (supertrace (R := F) (blockParity (Fin m) (Fin n))) →
        X ∈ parityPart (R := F) (blockParity (Fin m) (Fin n)) i → Y ∈ J →
        Y ∈ parityPart (R := F) (blockParity (Fin m) (Fin n)) j →
        X * Y - (-1 : F) ^ (i.val * j.val) • (Y * X) ∈ J := by
      intro i j X Y hXV hX hY hYj
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hY
      exact Submodule.mem_map.2 ⟨_, hI.2 ⟨X, hXV⟩ y hy, LieSuper.superCommutator_of_mem hX hYj⟩
    have hJ : ∀ (i j : ZMod 2) (X Y : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F),
        X ∈ LinearMap.ker (supertrace (R := F) (blockParity (Fin m) (Fin n))) →
        X ∈ parityPart (R := F) (blockParity (Fin m) (Fin n)) i → Y ∈ J →
        Y ∈ parityPart (R := F) (blockParity (Fin m) (Fin n)) j →
        X * Y - (-1 : F) ^ (i.val * j.val) • (Y * X) -
          (Matrix.trace (X * Y - (-1 : F) ^ (i.val * j.val) • (Y * X)) * 0) •
            (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F) ∈ J := by
      intro i j X Y hXV hX hY hYj
      rw [mul_zero, zero_smul, sub_zero]
      exact hJ0 i j X Y hXV hX hY hYj
    have hs : ∀ t : F, t • (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F) ∈ J → t = 0 := by
      intro t ht
      obtain ⟨y, -, hy⟩ := Submodule.mem_map.1 ht
      have h := LinearMap.mem_ker.1 y.2
      rw [Submodule.subtype_apply] at hy
      rw [hy, map_smul, supertrace_apply, Fintype.sum_sum_type] at h
      simp only [blockParity, Sum.elim_inl, Sum.elim_inr, ZMod.val_zero, pow_zero,
        ZMod.val_one, pow_one, one_apply_eq, mul_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, smul_eq_mul] at h
      rcases mul_eq_zero.1 h with h | h
      · exact h
      · exfalso
        apply hmn
        have h' : (m : F) = n := by linear_combination h
        exact_mod_cast h'
    have h3 : ∀ a b : Fin m ⊕ Fin n, a ≠ b → (∃ c, c ≠ a ∧ c ≠ b) ∨
        blockParity (Fin m) (Fin n) a = blockParity (Fin m) (Fin n) b := by
      have key : ∀ (a : Fin m) (b : Fin n),
          ∃ c : Fin m ⊕ Fin n, c ≠ Sum.inl a ∧ c ≠ Sum.inr b := by
        intro a b
        have ha := a.pos
        have hb := b.pos
        rcases Nat.lt_or_ge m 2 with hm | hm
        · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
          obtain ⟨c, hc⟩ := exists_ne b
          exact ⟨Sum.inr c, by simp, by simpa using hc⟩
        · have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
          obtain ⟨c, hc⟩ := exists_ne a
          exact ⟨Sum.inl c, by simpa using hc, by simp⟩
      intro a b _
      rcases a with a | a <;> rcases b with b | b
      · exact Or.inr rfl
      · exact Or.inl (key a b)
      · obtain ⟨c, h1, h2⟩ := key b a
        exact Or.inl ⟨c, h2, h1⟩
      · exact Or.inr rfl
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff I).1 hbot
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (hI.1 hy)
    have hT : ∃ T : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F, T ∈ J ∧
        T ∈ parityPart (R := F) (blockParity (Fin m) (Fin n)) 0 ∧ T ≠ 0 := by
      by_cases hv0 : v = 0
      · have hu0 : u ≠ 0 := by
          rintro rfl
          apply hy0
          rw [← huv, hv0, add_zero]
        exact ⟨u, Submodule.mem_map.2 ⟨u, hu.1, rfl⟩, hu.2, fun h => hu0 (Subtype.ext h)⟩
      · exact exists_even_mem_of_stable hJ hV (by norm_num)
          (Submodule.mem_map.2 ⟨v, hv.1, rfl⟩) hv.2 (fun h => hv0 (Subtype.ext h))
    obtain ⟨T, hTJ, hT0, hTne⟩ := hT
    obtain ⟨a, b, hab, hEJ⟩ := exists_single_mem_of_stable hJ hV hs hTJ hT0 hTne
    have hall := single_mem_of_stable hJ hV h3 hab hEJ
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hdiag : ∀ i j : Fin m ⊕ Fin n,
        (-1 : F) ^ (blockParity (Fin m) (Fin n) i).val • single i i (1 : F) -
          (-1 : F) ^ (blockParity (Fin m) (Fin n) j).val • single j j (1 : F) ∈ J := by
      intro i j
      by_cases hij : i = j
      · rw [hij, sub_self]
        exact J.zero_mem
      have h := hJ0 _ _ _ _ (hV i j hij) (single_mem_parityPart _ i j) (hall j i (Ne.symm hij))
        (single_mem_parityPart _ j i)
      rw [single_mul_single_same, single_mul_single_same, mul_one] at h
      have e : (-1 : F) ^ (blockParity (Fin m) (Fin n) i).val • single i i (1 : F) -
          (-1 : F) ^ (blockParity (Fin m) (Fin n) j).val • single j j (1 : F) =
          (-1 : F) ^ (blockParity (Fin m) (Fin n) i).val • (single i i (1 : F) -
            (-1 : F) ^ ((blockParity (Fin m) (Fin n) i + blockParity (Fin m) (Fin n) j).val *
              (blockParity (Fin m) (Fin n) j + blockParity (Fin m) (Fin n) i).val) •
                single j j (1 : F)) := by
        rw [smul_sub, smul_smul]
        rcases i with i | i <;> rcases j with j | j <;>
          simp [blockParity, h11, ZMod.val_one]
      rw [e]
      exact J.smul_mem _ h
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨x', hx', hxx⟩ := Submodule.mem_map.1
      (mem_of_single_mem_of_supertrace (blockParity (Fin m) (Fin n)) hall hdiag x.2)
    have hx : x' = x := Subtype.ext hxx
    rwa [hx] at hx'

/-- For `m + n ≤ 1` the only matrix of size `m + n` of supertrace zero is zero. -/
theorem eq_zero_of_mem_ker_supertrace (m n : ℕ) (h : m + n ≤ 1)
    {X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F}
    (hX : X ∈ LinearMap.ker (supertrace (R := F) (blockParity (Fin m) (Fin n)))) : X = 0 := by
  have hsub : Subsingleton (Fin m ⊕ Fin n) := by
    refine ⟨fun a b => ?_⟩
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · have ha := a.pos
      have hb := b.pos
      omega
    · have ha := a.pos
      have hb := b.pos
      omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  rw [LinearMap.mem_ker, supertrace_apply] at hX
  ext a b
  rw [Fintype.sum_subsingleton _ a] at hX
  rw [Subsingleton.elim b a]
  rcases mul_eq_zero.1 hX with h0 | h0
  · exact absurd h0 (pow_ne_zero _ (by norm_num))
  · exact h0

end Sl

/-! ### The Lie superalgebra `psl(n|n)` -/

section Psl

/-- A sum of diagonal matrix units with coefficients of sum zero is a combination of differences
of diagonal matrix units. -/
theorem sum_single_mem {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {J : Submodule F (Matrix ι ι F)} (f : κ → ι) (x : κ → F) (hx : ∑ a, x a = 0)
    (hf : ∀ a b : κ, single (f a) (f a) (1 : F) - single (f b) (f b) (1 : F) ∈ J) :
    ∑ a, single (f a) (f a) (x a) ∈ J := by
  rcases isEmpty_or_nonempty κ with h | ⟨⟨a₀⟩⟩
  · simp
  · have e : ∑ a, single (f a) (f a) (x a) =
        ∑ a, x a • (single (f a) (f a) (1 : F) - single (f a₀) (f a₀) (1 : F)) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hx, zero_smul, sub_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_single, smul_eq_mul, mul_one]
    rw [e]
    exact J.sum_mem fun a _ => J.smul_mem _ (hf a a₀)

/-- A subspace that contains the off-diagonal matrix units and the differences of the diagonal
matrix units of equal degree contains the matrices of size `n + n` of supertrace zero and trace
zero. -/
theorem mem_of_single_mem [CharZero F] (n : ℕ)
    {J : Submodule F (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F)}
    (hall : ∀ i j : Fin n ⊕ Fin n, i ≠ j → single i j (1 : F) ∈ J)
    (hdiag : ∀ a b : Fin n ⊕ Fin n, blockParity (Fin n) (Fin n) a = blockParity (Fin n) (Fin n) b →
      single a a (1 : F) - single b b (1 : F) ∈ J)
    {X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F}
    (hXS : X ∈ LinearMap.ker (supertrace (R := F) (blockParity (Fin n) (Fin n))))
    (hXT : X ∈ LinearMap.ker (Matrix.traceLinearMap (Fin n ⊕ Fin n) F F)) : X ∈ J := by
  rw [LinearMap.mem_ker, supertrace_apply, Fintype.sum_sum_type] at hXS
  rw [LinearMap.mem_ker, Matrix.traceLinearMap_apply, Matrix.trace, Fintype.sum_sum_type] at hXT
  simp only [blockParity, Sum.elim_inl, Sum.elim_inr, ZMod.val_zero, pow_zero, one_mul,
    ZMod.val_one, pow_one, neg_mul, Finset.sum_neg_distrib, diag_apply] at hXS hXT
  have hl : ∑ a : Fin n, X (Sum.inl a) (Sum.inl a) = 0 := by
    have h2 : (2 : F) * ∑ a : Fin n, X (Sum.inl a) (Sum.inl a) = 0 := by
      linear_combination hXT + hXS
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  have hr : ∑ a : Fin n, X (Sum.inr a) (Sum.inr a) = 0 := by linear_combination hXT - hl
  have hX : X = ∑ i, single i i (X i i) +
      ∑ i, ∑ j ∈ Finset.univ.erase i, single i j (X i j) := by
    conv_lhs => rw [matrix_eq_sum_single X]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Finset.add_sum_erase _ (fun j => single i j (X i j)) (Finset.mem_univ i)).symm
  rw [hX, Fintype.sum_sum_type]
  refine J.add_mem (J.add_mem ?_ ?_) (J.sum_mem fun i _ => J.sum_mem fun j hj => ?_)
  · exact sum_single_mem Sum.inl _ hl fun a b => hdiag _ _ rfl
  · exact sum_single_mem Sum.inr _ hr fun a b => hdiag _ _ rfl
  · have h := J.smul_mem (X i j) (hall i j (Finset.ne_of_mem_erase hj).symm)
    rwa [smul_single, smul_eq_mul, mul_one] at h

/-- The Lie superalgebra `psl(n|n)` on the matrices of size `n + n` of supertrace zero and trace
zero, with the supercommutator followed by the projection along the scalar matrices, is simple for
`n ≥ 2`. -/
theorem modCentral_ker_supertrace_isSimple [CharZero F] (n : ℕ) (hn : 2 ≤ n)
    (hcl : ∀ x ∈ LinearMap.ker (supertrace (R := F) (blockParity (Fin n) (Fin n))),
      ∀ y ∈ LinearMap.ker (supertrace (R := F) (blockParity (Fin n) (Fin n))),
        LieSuper.superCommutator (parityPart (R := F) (blockParity (Fin n) (Fin n))) x y ∈
          LinearMap.ker (supertrace (R := F) (blockParity (Fin n) (Fin n))))
    (hgr : LinearMap.ker (supertrace (R := F) (blockParity (Fin n) (Fin n))) ≤
      (LinearMap.ker (supertrace (R := F) (blockParity (Fin n) (Fin n))) ⊓
          parityPart (R := F) (blockParity (Fin n) (Fin n)) 0) ⊔
        (LinearMap.ker (supertrace (R := F) (blockParity (Fin n) (Fin n))) ⊓
          parityPart (R := F) (blockParity (Fin n) (Fin n)) 1))
    (hcS : (2 * (n : F))⁻¹ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) ∈
      LinearMap.ker (supertrace (R := F) (blockParity (Fin n) (Fin n))))
    (hc0 : (2 * (n : F))⁻¹ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) ∈
      parityPart (R := F) (blockParity (Fin n) (Fin n)) 0)
    (hcr : ∀ x, LieSuper.superCommutator (parityPart (R := F) (blockParity (Fin n) (Fin n))) x
      ((2 * (n : F))⁻¹ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F)) = 0)
    (hτc : Matrix.traceLinearMap (Fin n ⊕ Fin n) F F
      ((2 * (n : F))⁻¹ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F)) = 1)
    (hτ : ∀ x ∈ parityPart (R := F) (blockParity (Fin n) (Fin n)) 1,
      Matrix.traceLinearMap (Fin n ⊕ Fin n) F F x = 0) :
    (modCentral (parityPart (R := F) (blockParity (Fin n) (Fin n)))
      (LinearMap.ker (supertrace (R := F) (blockParity (Fin n) (Fin n))))
      ((2 * (n : F))⁻¹ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F))
      (Matrix.traceLinearMap (Fin n ⊕ Fin n) F F) hcl hgr hcS hc0 hcr hτc hτ).IsSimple := by
  have hn0 : (n : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hV : ∀ a b : Fin n ⊕ Fin n, a ≠ b → single a b (1 : F) ∈
      LinearMap.ker (supertrace (R := F) (blockParity (Fin n) (Fin n))) ⊓
        LinearMap.ker (Matrix.traceLinearMap (Fin n ⊕ Fin n) F F) :=
    fun a b hab => ⟨single_mem_ker_supertrace _ hab, single_mem_ker_trace hab⟩
  have hbr : ∀ (i j : ZMod 2) (X Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F),
      X ∈ parityPart (R := F) (blockParity (Fin n) (Fin n)) i →
      Y ∈ parityPart (R := F) (blockParity (Fin n) (Fin n)) j →
      centralBracket (parityPart (R := F) (blockParity (Fin n) (Fin n)))
        ((2 * (n : F))⁻¹ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F))
        (Matrix.traceLinearMap (Fin n ⊕ Fin n) F F) X Y =
      X * Y - (-1 : F) ^ (i.val * j.val) • (Y * X) -
        (Matrix.trace (X * Y - (-1 : F) ^ (i.val * j.val) • (Y * X)) * (2 * (n : F))⁻¹) •
          (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) := by
    intro i j X Y hX hY
    rw [centralBracket, LieSuper.superCommutator_of_mem hX hY, Matrix.traceLinearMap_apply,
      smul_smul]
  refine ⟨?_, fun I hI => ?_⟩
  · have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h
      simpa using congrArg Fin.val h
    have hab : (Sum.inl ⟨0, by omega⟩ : Fin n ⊕ Fin n) ≠ Sum.inl ⟨1, by omega⟩ :=
      fun h => h01 (Sum.inl.inj h)
    refine ⟨⟨_, hV _ _ hab⟩, ⟨_, hV _ _ hab.symm⟩, fun h => ?_⟩
    have h1 := congrArg Subtype.val h
    have h2 := hbr _ _ _ _ (single_mem_parityPart (blockParity (Fin n) (Fin n))
      (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨1, by omega⟩))
      (single_mem_parityPart (blockParity (Fin n) (Fin n))
      (Sum.inl ⟨1, by omega⟩) (Sum.inl ⟨0, by omega⟩))
    change centralBracket _ _ _ (single _ _ (1 : F)) (single _ _ (1 : F)) = 0 at h1
    rw [h2] at h1
    have h3 := congrFun (congrFun h1 (Sum.inl ⟨0, by omega⟩)) (Sum.inl ⟨0, by omega⟩)
    simp [blockParity, trace_sub, hab.symm] at h3
  · by_cases hbot : I = ⊥
    · exact Or.inl hbot
    right
    let J : Submodule F (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) :=
      I.map (Submodule.subtype
        (LinearMap.ker (supertrace (R := F) (blockParity (Fin n) (Fin n))) ⊓
          LinearMap.ker (Matrix.traceLinearMap (Fin n ⊕ Fin n) F F)))
    have hJ : ∀ (i j : ZMod 2) (X Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F),
        X ∈ LinearMap.ker (supertrace (R := F) (blockParity (Fin n) (Fin n))) ⊓
          LinearMap.ker (Matrix.traceLinearMap (Fin n ⊕ Fin n) F F) →
        X ∈ parityPart (R := F) (blockParity (Fin n) (Fin n)) i → Y ∈ J →
        Y ∈ parityPart (R := F) (blockParity (Fin n) (Fin n)) j →
        X * Y - (-1 : F) ^ (i.val * j.val) • (Y * X) -
          (Matrix.trace (X * Y - (-1 : F) ^ (i.val * j.val) • (Y * X)) * (2 * (n : F))⁻¹) •
            (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) ∈ J := by
      intro i j X Y hXV hX hY hYj
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hY
      exact Submodule.mem_map.2 ⟨_, hI.2 ⟨X, hXV⟩ y hy, hbr i j X _ hX hYj⟩
    have hs : ∀ t : F, t • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) ∈ J → t = 0 := by
      intro t ht
      obtain ⟨y, -, hy⟩ := Submodule.mem_map.1 ht
      have h := LinearMap.mem_ker.1 y.2.2
      rw [Submodule.subtype_apply] at hy
      rw [hy, map_smul, Matrix.traceLinearMap_apply, trace_one, Fintype.card_sum,
        Fintype.card_fin, smul_eq_mul] at h
      push_cast at h
      rcases mul_eq_zero.1 h with h | h
      · exact h
      · have h2 : (2 : F) * n = 0 := by linear_combination h
        exact absurd ((mul_eq_zero.1 h2).resolve_left two_ne_zero) hn0
    have hκ : 2 * (2 * (n : F))⁻¹ ≠ 1 := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul, Ne, inv_eq_one]
      intro h
      have h1 : n = 1 := by exact_mod_cast h
      omega
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    have h3 : ∀ a b : Fin n ⊕ Fin n, a ≠ b → (∃ c, c ≠ a ∧ c ≠ b) ∨
        blockParity (Fin n) (Fin n) a = blockParity (Fin n) (Fin n) b := by
      intro a b _
      rcases a with a | a <;> rcases b with b | b
      · exact Or.inr rfl
      · obtain ⟨c, hc⟩ := exists_ne a
        exact Or.inl ⟨Sum.inl c, by simpa using hc, by simp⟩
      · obtain ⟨c, hc⟩ := exists_ne b
        exact Or.inl ⟨Sum.inl c, by simp, by simpa using hc⟩
      · exact Or.inr rfl
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff I).1 hbot
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (hI.1 hy)
    have hT : ∃ T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F, T ∈ J ∧
        T ∈ parityPart (R := F) (blockParity (Fin n) (Fin n)) 0 ∧ T ≠ 0 := by
      by_cases hv0 : v = 0
      · have hu0 : u ≠ 0 := by
          rintro rfl
          apply hy0
          rw [← huv, hv0, add_zero]
        exact ⟨u, Submodule.mem_map.2 ⟨u, hu.1, rfl⟩, hu.2, fun h => hu0 (Subtype.ext h)⟩
      · exact exists_even_mem_of_stable hJ hV hκ (Submodule.mem_map.2 ⟨v, hv.1, rfl⟩) hv.2
          (fun h => hv0 (Subtype.ext h))
    obtain ⟨T, hTJ, hT0, hTne⟩ := hT
    obtain ⟨a, b, hab, hE⟩ := exists_single_mem_of_stable hJ hV hs hTJ hT0 hTne
    have hall := single_mem_of_stable hJ hV h3 hab hE
    have hdiag : ∀ a b : Fin n ⊕ Fin n,
        blockParity (Fin n) (Fin n) a = blockParity (Fin n) (Fin n) b →
        single a a (1 : F) - single b b (1 : F) ∈ J := by
      intro a b hε
      by_cases hab : a = b
      · rw [hab, sub_self]
        exact J.zero_mem
      · exact single_sub_single_mem_of_stable hJ hV hall hab hε
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨x', hx', hxx⟩ := Submodule.mem_map.1 (mem_of_single_mem n hall hdiag x.2.1 x.2.2)
    have hx : x' = x := Subtype.ext hxx
    rwa [hx] at hx'

end Psl

end LieSuperalgebraB
