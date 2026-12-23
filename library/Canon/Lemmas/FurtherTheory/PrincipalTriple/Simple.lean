/-
The special unitary groups are connected with simple Lie algebra.
-/
import Canon.Lemmas.FurtherTheory.PrincipalTriple.SpecialUnitary
import Canon.Lemmas.JonesRep.UnitaryExp

/-!
# The special unitary groups are simple

For every `n` the group `SU(n)` is connected, and the only ideals of its Lie algebra are zero and
the Lie algebra itself.

## Main results

* `FurtherTheory.PrincipalTriple.isConnected_specialUnitaryGroup`: `SU(n)` is connected.
* `FurtherTheory.PrincipalTriple.mem_of_commutator_mem`: a subspace of the matrices that contains a
  non-scalar matrix, and the commutators of its members with the matrices of trace zero, contains
  all of these.
* `FurtherTheory.PrincipalTriple.eq_bot_or_eq_of_ideal_specialUnitaryGroup`: the Lie algebra of
  `SU(n)` has no ideals other than zero and itself.
-/

open Module Matrix Gauge
open scoped Matrix.Norms.Frobenius ComplexOrder

noncomputable section

namespace FurtherTheory.PrincipalTriple

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The group `SU(n)` is connected: every member lies on a one-parameter group. -/
theorem isConnected_specialUnitaryGroup :
    IsConnected (specialUnitaryGroup n ℂ : Set (Matrix n n ℂ)) := by
  refine ⟨⟨1, one_mem _⟩, isPreconnected_of_forall 1 fun U hU => ?_⟩
  obtain ⟨X, hX, hX0, rfl⟩ := JonesRep.exists_exp_eq_of_mem_specialUnitaryGroup hU
  have hmem : X ∈ lieAlgebra (specialUnitaryGroup n ℂ) :=
    (mem_lieAlgebra_specialUnitaryGroup_iff X).2 ⟨hX, hX0⟩
  refine ⟨Set.range fun s : ℝ => NormedSpace.exp (s • X), ?_, ⟨0, by simp⟩, ⟨1, by simp⟩,
    isPreconnected_range ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact hmem s
  · exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

/-- The Lie algebra of `SU(n)` is not abelian for `n ≥ 2`. -/
theorem exists_mul_ne_mul_specialUnitaryGroup [Nontrivial n] :
    ∃ X ∈ lieAlgebra (specialUnitaryGroup n ℂ), ∃ Y ∈ lieAlgebra (specialUnitaryGroup n ℂ),
      X * Y ≠ Y * X := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne n
  refine ⟨single i j 1 - single j i 1, (mem_lieAlgebra_specialUnitaryGroup_iff _).2 ⟨?_, ?_⟩,
    Complex.I • (single i j 1 + single j i 1),
    (mem_lieAlgebra_specialUnitaryGroup_iff _).2 ⟨?_, ?_⟩, fun h => ?_⟩
  · simp
  · simp [trace_single_eq_of_ne, hij, hij.symm]
  · rw [conjTranspose_smul, conjTranspose_add, conjTranspose_single, conjTranspose_single, star_one,
      add_comm, Complex.star_def, Complex.conj_I, neg_smul]
  · simp [trace_single_eq_of_ne, hij, hij.symm]
  · have h1 := congrFun (congrFun h i) i
    simp [mul_add, add_mul, sub_mul, mul_sub, hij, hij.symm, Complex.ext_iff] at h1
    norm_num at h1

/-- A subspace of the matrices that contains a non-scalar matrix, and all commutators of its members
with the matrices of trace zero, contains all of these. -/
theorem mem_of_commutator_mem {J : Submodule ℂ (Matrix n n ℂ)}
    (hJ : ∀ Z : Matrix n n ℂ, Z.trace = 0 → ∀ W ∈ J, Z * W - W * Z ∈ J) {X : Matrix n n ℂ}
    (hX : X ∈ J) (hne : ∀ c : ℂ, X ≠ scalar n c) {M : Matrix n n ℂ} (hM : M.trace = 0) :
    M ∈ J := by
  -- an off-diagonal entry of a member gives the elementary matrix at the transposed place
  have hoff : ∀ {i j : n}, i ≠ j → ∀ W ∈ J, W j i ≠ 0 → single i j (1 : ℂ) ∈ J := by
    intro i j hij W hW hne
    have h := hJ _ (trace_single_eq_of_ne i j 1 hij) _ (hJ _ (trace_single_eq_of_ne i j 1 hij) _ hW)
    have h0 : single i j (1 : ℂ) * single i j 1 = 0 := single_mul_single_of_ne _ _ _ _ hij.symm _
    have h1 : single i j (1 : ℂ) * W * single i j 1 = W j i • single i j 1 := by
      rw [single_mul_mul_single]
      simp
    have e : single i j (1 : ℂ) * (single i j 1 * W - W * single i j 1) -
        (single i j 1 * W - W * single i j 1) * single i j 1 = (-2 * W j i) • single i j 1 := by
      rw [mul_sub, sub_mul, ← mul_assoc, h0, zero_mul, mul_assoc W, h0, mul_zero, ← mul_assoc, h1]
      module
    rw [e] at h
    exact (Submodule.smul_mem_iff _ (by simpa using hne)).1 h
  -- elementary matrices move along rows and columns
  have hrow : ∀ {k l m : n}, m ≠ l → single k l (1 : ℂ) ∈ J → single m l (1 : ℂ) ∈ J := by
    intro k l m hml hkl
    rcases eq_or_ne m k with rfl | hmk
    · exact hkl
    · have h := hJ _ (trace_single_eq_of_ne m k 1 hmk) _ hkl
      rwa [single_mul_single_same, single_mul_single_of_ne _ _ _ _ hml.symm, mul_one,
        sub_zero] at h
  have hcol : ∀ {k l m : n}, m ≠ k → single k l (1 : ℂ) ∈ J → single k m (1 : ℂ) ∈ J := by
    intro k l m hmk hkl
    rcases eq_or_ne l m with rfl | hlm
    · exact hkl
    · have h := hJ _ (trace_single_eq_of_ne l m 1 hlm) _ hkl
      rw [single_mul_single_same, single_mul_single_of_ne _ _ _ _ hmk, mul_one, zero_sub] at h
      simpa using neg_mem h
  have hflip : ∀ {i j : n}, i ≠ j → single i j (1 : ℂ) ∈ J → single j i (1 : ℂ) ∈ J := by
    intro i j hij h
    have h1 := hJ _ (trace_single_eq_of_ne j i 1 hij.symm) _
      (hJ _ (trace_single_eq_of_ne j i 1 hij.symm) _ h)
    have e : single j i (1 : ℂ) * (single j i 1 * single i j 1 - single i j 1 * single j i 1) -
        (single j i 1 * single i j 1 - single i j 1 * single j i 1) * single j i 1 =
        (-2 : ℂ) • single j i 1 := by
      rw [single_mul_single_same, single_mul_single_same, mul_one, mul_sub, sub_mul,
        single_mul_single_same, single_mul_single_same, single_mul_single_of_ne _ _ _ _ hij,
        single_mul_single_of_ne _ _ _ _ hij, mul_one]
      module
    rw [e] at h1
    exact (Submodule.smul_mem_iff _ (by norm_num)).1 h1
  -- one elementary matrix, so all
  obtain ⟨i, j, hij, h⟩ : ∃ i j : n, i ≠ j ∧ single i j (1 : ℂ) ∈ J := by
    by_contra! hno
    have h0 : ∀ i j, i ≠ j → X j i = 0 := fun i j hij => by
      by_contra hne
      exact hno i j hij (hoff hij X hX hne)
    have h1 : ∀ i j, X i i = X j j := fun i j => by
      by_contra hne'
      have hij : i ≠ j := fun h => hne' (by rw [h])
      have h := hJ _ (trace_single_eq_of_ne i j 1 hij) _ hX
      have e : single i j (1 : ℂ) * X - X * single i j 1 = (X j j - X i i) • single i j 1 := by
        have hd : X = diagonal fun a => X a a := by
          ext a b
          rcases eq_or_ne a b with rfl | hab
          · simp
          · rw [diagonal_apply_ne _ hab, h0 b a hab.symm]
        ext a b
        rw [hd, Matrix.sub_apply, mul_diagonal, diagonal_mul, Matrix.smul_apply, diagonal_apply_eq,
          diagonal_apply_eq, single_apply]
        split_ifs with hab
        · rw [← hab.1, ← hab.2, smul_eq_mul]
          ring
        · simp
      rw [e] at h
      exact hno i j hij ((Submodule.smul_mem_iff _ (sub_ne_zero.2 (Ne.symm hne'))).1 h)
    rcases isEmpty_or_nonempty n with hn | ⟨⟨i⟩⟩
    · exact hne 0 (Subsingleton.elim _ _)
    · refine hne (X i i) (Matrix.ext fun a b => ?_)
      rcases eq_or_ne a b with rfl | hab
      · simp [h1 a i]
      · simp [h0 b a hab.symm, hab]
  have hall : ∀ {k l : n}, k ≠ l → single k l (1 : ℂ) ∈ J := by
    intro k l hkl
    rcases eq_or_ne k j with rfl | hkj
    · exact hcol hkl.symm (hflip hij h)
    · exact hcol hkl.symm (hrow hkj h)
  have hdiag : ∀ k, single k k (1 : ℂ) - single i i 1 ∈ J := by
    intro k
    rcases eq_or_ne k i with rfl | hki
    · simp
    · have h := hJ _ (trace_single_eq_of_ne k i 1 hki) _ (hall hki.symm)
      rwa [single_mul_single_same, single_mul_single_same, mul_one] at h
  have e : M = ∑ k, ∑ l, M k l • (single k l (1 : ℂ) - if k = l then single i i 1 else 0) := by
    have hs : ∑ k, M k k • single i i (1 : ℂ) = 0 := by
      rw [← Finset.sum_smul, show ∑ k, M k k = 0 from hM, zero_smul]
    simp only [smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, hs, sub_zero]
    simpa [smul_single] using matrix_eq_sum_single M
  rw [e]
  refine sum_mem fun k _ => sum_mem fun l _ => J.smul_mem _ ?_
  split_ifs with hkl
  · rw [← hkl]
    exact hdiag k
  · rw [sub_zero]
    exact hall hkl

/-- The only ideals of the Lie algebra of `SU(n)` are zero and the Lie algebra itself. -/
theorem eq_bot_or_eq_of_ideal_specialUnitaryGroup (I : Submodule ℝ (Matrix n n ℂ))
    (hI : (I : Set (Matrix n n ℂ)) ⊆ lieAlgebra (specialUnitaryGroup n ℂ))
    (h : ∀ X ∈ lieAlgebra (specialUnitaryGroup n ℂ), ∀ Y ∈ I, X * Y - Y * X ∈ I) :
    I = ⊥ ∨ (I : Set (Matrix n n ℂ)) = lieAlgebra (specialUnitaryGroup n ℂ) := by
  refine or_iff_not_imp_left.2 fun hbot => hI.antisymm fun X hX => ?_
  have hskew : ∀ {Y}, Y ∈ lieAlgebra (specialUnitaryGroup n ℂ) → Yᴴ = -Y := fun hY =>
    ((mem_lieAlgebra_specialUnitaryGroup_iff _).1 hY).1
  obtain ⟨Y, hY, hY0⟩ := (Submodule.ne_bot_iff I).1 hbot
  -- the complex span of the ideal
  have hspan : ∀ {Z}, Z ∈ Submodule.span ℂ (I : Set (Matrix n n ℂ)) →
      ∃ A ∈ I, ∃ B ∈ I, Z = A + Complex.I • B := by
    intro Z hZ
    induction hZ using Submodule.span_induction with
    | mem A hA => exact ⟨A, hA, 0, I.zero_mem, by simp⟩
    | zero => exact ⟨0, I.zero_mem, 0, I.zero_mem, by simp⟩
    | add Z Z' _ _ ih ih' =>
      obtain ⟨A, hA, B, hB, rfl⟩ := ih
      obtain ⟨A', hA', B', hB', rfl⟩ := ih'
      exact ⟨A + A', I.add_mem hA hA', B + B', I.add_mem hB hB', by module⟩
    | smul c Z _ ih =>
      obtain ⟨A, hA, B, hB, rfl⟩ := ih
      refine ⟨c.re • A - c.im • B, I.sub_mem (I.smul_mem _ hA) (I.smul_mem _ hB),
        c.im • A + c.re • B, I.add_mem (I.smul_mem _ hA) (I.smul_mem _ hB), ?_⟩
      ext a b
      simp [Complex.ext_iff]
      constructor <;> ring
  have hJ : ∀ Z : Matrix n n ℂ, Z.trace = 0 → ∀ W ∈ Submodule.span ℂ (I : Set (Matrix n n ℂ)),
      Z * W - W * Z ∈ Submodule.span ℂ (I : Set (Matrix n n ℂ)) := by
    intro Z hZ W hW
    have hZ' := mem_span_lieAlgebra_specialUnitaryGroup_iff.2 hZ
    clear hZ
    induction hZ' using Submodule.span_induction with
    | mem A hA =>
      induction hW using Submodule.span_induction with
      | mem B hB => exact Submodule.subset_span (h A hA B hB)
      | zero => simp
      | add B B' _ _ ih ih' =>
        rw [mul_add, add_mul, add_sub_add_comm]
        exact add_mem ih ih'
      | smul c B _ ih =>
        rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
        exact Submodule.smul_mem _ c ih
    | zero => simp
    | add A A' _ _ ih ih' =>
      rw [mul_add, add_mul, add_sub_add_comm]
      exact add_mem ih ih'
    | smul c A _ ih =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      exact Submodule.smul_mem _ c ih
  have hne : ∀ c : ℂ, Y ≠ scalar n c := by
    rintro c rfl
    have ht := ((mem_lieAlgebra_specialUnitaryGroup_iff _).1 (hI hY)).2
    rcases isEmpty_or_nonempty n with hn | hn
    · exact hY0 (Subsingleton.elim _ _)
    · refine hY0 ?_
      rw [scalar_apply, trace_diagonal, Finset.sum_const, nsmul_eq_mul] at ht
      rcases mul_eq_zero.1 ht with h | h
      · simp at h
      · rw [h, map_zero]
  obtain ⟨A, hA, B, hB, rfl⟩ := hspan (mem_of_commutator_mem hJ (Submodule.subset_span hY) hne
    ((mem_lieAlgebra_specialUnitaryGroup_iff X).1 hX).2)
  have hB0 : B = 0 := by
    have h1 := hskew hX
    rw [conjTranspose_add, conjTranspose_smul, hskew (hI hA), hskew (hI hB), neg_add] at h1
    have h2 : Complex.I • B = -(Complex.I • B) := by simpa using h1
    have h3 : (2 * Complex.I) • B = 0 := by
      rw [two_mul, add_smul]
      nth_rewrite 2 [h2]
      exact add_neg_cancel _
    simpa using h3
  rw [hB0, smul_zero, add_zero]
  exact hA

end FurtherTheory.PrincipalTriple

end
