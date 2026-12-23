import Mathlib.Algebra.CharZero.Defs
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-!
# Sums of commuting idempotent endomorphisms

Let `P i`, for `i` in a finite set `s`, be pairwise commuting idempotent endomorphisms of a
module `V` over a field of characteristic zero, and `H = -∑ i ∈ s, P i`.

* `Module.End.iSup_eigenspace_sum_idempotent`: the eigenspaces of the sum for the eigenvalues
  `0, …, #s` span `V`.
* `Module.End.eigenspace_sum_idempotent_card`: the eigenspace of the sum for `#s` is the common
  fixed space of the `P i`.
* `Module.End.iSup_eigenspace_neg_sum_idempotent`,
  `Module.End.exists_nat_of_hasEigenvalue_neg_sum_idempotent`,
  `Module.End.eigenspace_neg_sum_idempotent_card`: the same for `H`.
* `Module.End.restrict_isIdempotentElem`, `Module.End.restrict_commute`: such a family stays one
  on an invariant subspace.
-/

namespace Module.End

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] {P : ι → Module.End K V}

/-- The eigenspaces of a sum of commuting idempotents for the eigenvalues `0, …, #s` span the
whole space. -/
theorem iSup_eigenspace_sum_idempotent (s : Finset ι) (hid : ∀ i ∈ s, IsIdempotentElem (P i))
    (hcomm : ∀ i ∈ s, ∀ j ∈ s, Commute (P i) (P j)) :
    ⨆ k ∈ Finset.range (s.card + 1), eigenspace (∑ i ∈ s, P i) (k : K) = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine eq_top_iff.2 fun v _ => ?_
    refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by simp) ?_)
    simp
  | insert j s hj ih =>
    have ih' := ih (fun i hi => hid i (Finset.mem_insert_of_mem hi))
      fun i hi l hl => hcomm i (Finset.mem_insert_of_mem hi) l (Finset.mem_insert_of_mem hl)
    rw [eq_top_iff, ← ih', iSup₂_le_iff]
    intro k hk v hv
    rw [mem_eigenspace_iff] at hv
    have hk' : k + 1 < (insert j s).card + 1 := by
      rw [Finset.card_insert_of_notMem hj]
      simp only [Finset.mem_range] at hk
      omega
    have hPP : P j (P j v) = P j v := by
      rw [← Module.End.mul_apply, (hid j (Finset.mem_insert_self j s)).eq]
    have hSP : (∑ i ∈ s, P i) (P j v) = (k : K) • P j v := by
      have hc : Commute (∑ i ∈ s, P i) (P j) := Commute.sum_left _ _ _ fun i hi =>
        hcomm i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_self j s)
      rw [← Module.End.mul_apply, hc.eq, Module.End.mul_apply, hv, map_smul]
    rw [← sub_add_cancel v (P j v)]
    refine Submodule.add_mem _ (Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem ?_ ?_))
      (Submodule.mem_iSup_of_mem (k + 1) (Submodule.mem_iSup_of_mem ?_ ?_))
    · simp only [Finset.mem_range]
      omega
    · rw [mem_eigenspace_iff, Finset.sum_insert hj, LinearMap.add_apply, map_sub, map_sub, hPP,
        sub_self, zero_add, hv, hSP, smul_sub]
    · simpa using hk'
    · rw [mem_eigenspace_iff, Finset.sum_insert hj, LinearMap.add_apply, hPP, hSP]
      push_cast
      rw [add_smul, one_smul, add_comm]

/-- An eigenvalue of a sum of commuting idempotents is a natural number at most their number. -/
theorem exists_nat_of_hasEigenvalue_sum_idempotent (s : Finset ι)
    (hid : ∀ i ∈ s, IsIdempotentElem (P i)) (hcomm : ∀ i ∈ s, ∀ j ∈ s, Commute (P i) (P j))
    {μ : K} (hμ : HasEigenvalue (∑ i ∈ s, P i) μ) : ∃ k ≤ s.card, μ = (k : K) := by
  by_contra h
  push Not at h
  refine hμ (disjoint_self.1 ((eigenspaces_iSupIndep (∑ i ∈ s, P i) μ).mono_right ?_))
  calc eigenspace (∑ i ∈ s, P i) μ ≤ ⊤ := le_top
    _ = _ := (iSup_eigenspace_sum_idempotent s hid hcomm).symm
    _ ≤ _ := iSup₂_le fun k hk => le_iSup₂_of_le (k : K)
        (fun hk' => h k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hk'.symm) le_rfl

/-- The eigenspace of a sum of commuting idempotents for their number is their common fixed
space. -/
theorem eigenspace_sum_idempotent_card [CharZero K] (s : Finset ι)
    (hid : ∀ i ∈ s, IsIdempotentElem (P i)) (hcomm : ∀ i ∈ s, ∀ j ∈ s, Commute (P i) (P j)) :
    eigenspace (∑ i ∈ s, P i) (s.card : K) = ⨅ i ∈ s, LinearMap.ker (P i - 1) := by
  classical
  refine le_antisymm (le_iInf₂ fun j hj v hv => ?_) fun v hv => ?_
  · rw [mem_eigenspace_iff] at hv
    have hc : Commute (∑ i ∈ s, P i) (P j) := Commute.sum_left _ _ _ fun i hi => hcomm i hi j hj
    have hw : (∑ i ∈ s, P i) (v - P j v) = (s.card : K) • (v - P j v) := by
      rw [map_sub, hv, ← Module.End.mul_apply (∑ i ∈ s, P i) (P j), hc.eq, Module.End.mul_apply,
        hv, map_smul, smul_sub]
    have h0 : P j (v - P j v) = 0 := by
      rw [map_sub, ← Module.End.mul_apply (P j) (P j), (hid j hj).eq, sub_self]
    rw [← Finset.add_sum_erase s P hj, LinearMap.add_apply, h0, zero_add] at hw
    by_contra hne
    obtain ⟨k, hk, he⟩ := exists_nat_of_hasEigenvalue_sum_idempotent (s.erase j)
      (fun i hi => hid i (Finset.mem_of_mem_erase hi))
      (fun i hi l hl => hcomm i (Finset.mem_of_mem_erase hi) l (Finset.mem_of_mem_erase hl))
      (hasEigenvalue_of_hasEigenvector (x := v - P j v) ⟨mem_eigenspace_iff.2 hw, fun h => hne
        (by simpa [LinearMap.mem_ker, sub_eq_zero] using (sub_eq_zero.1 h).symm)⟩)
    rw [Finset.card_erase_of_mem hj] at hk
    have := Nat.cast_injective he
    have := Finset.card_pos.2 ⟨j, hj⟩
    omega
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
      sub_eq_zero] at hv
    rw [mem_eigenspace_iff, LinearMap.sum_apply, Finset.sum_congr rfl hv, Finset.sum_const,
      Nat.cast_smul_eq_nsmul]

/-- The eigenspaces of `-T` are those of `T` for the negated eigenvalues. -/
theorem eigenspace_neg_neg (T : Module.End K V) (μ : K) :
    eigenspace (-T) (-μ) = eigenspace T μ := by
  ext v
  simp [neg_inj]

/-- The operator `-∑ i, P i` of commuting idempotents is diagonalisable, with the eigenvalues
among `0, -1, …, -n`. -/
theorem iSup_eigenspace_neg_sum_idempotent [Fintype ι] (hid : ∀ i, IsIdempotentElem (P i))
    (hcomm : ∀ i j, Commute (P i) (P j)) :
    ⨆ μ : K, eigenspace (-∑ i, P i) μ = ⊤ := by
  rw [eq_top_iff, ← iSup_eigenspace_sum_idempotent Finset.univ (fun i _ => hid i)
    fun i _ j _ => hcomm i j]
  refine iSup₂_le fun k _ => ?_
  rw [← eigenspace_neg_neg]
  exact le_iSup (eigenspace (-∑ i, P i)) _

/-- An eigenvalue of `-∑ i, P i` is `-k` for a natural number `k` at most the number of
idempotents. -/
theorem exists_nat_of_hasEigenvalue_neg_sum_idempotent [Fintype ι]
    (hid : ∀ i, IsIdempotentElem (P i)) (hcomm : ∀ i j, Commute (P i) (P j)) {μ : K}
    (hμ : HasEigenvalue (-∑ i, P i) μ) : ∃ k ≤ Fintype.card ι, μ = -(k : K) := by
  have h : HasEigenvalue (∑ i, P i) (-μ) := by
    rw [hasEigenvalue_iff] at hμ ⊢
    rwa [← eigenspace_neg_neg, neg_neg]
  obtain ⟨k, hk, he⟩ := exists_nat_of_hasEigenvalue_sum_idempotent Finset.univ (fun i _ => hid i)
    (fun i _ j _ => hcomm i j) h
  exact ⟨k, hk, by rw [← he, neg_neg]⟩

/-- The eigenspace of `-∑ i, P i` for minus the number of idempotents is their common fixed
space. -/
theorem eigenspace_neg_sum_idempotent_card [CharZero K] [Fintype ι]
    (hid : ∀ i, IsIdempotentElem (P i)) (hcomm : ∀ i j, Commute (P i) (P j)) :
    eigenspace (-∑ i, P i) (-(Fintype.card ι : K)) = ⨅ i, LinearMap.ker (P i - 1) := by
  rw [eigenspace_neg_neg, Fintype.card, eigenspace_sum_idempotent_card Finset.univ
    (fun i _ => hid i) fun i _ j _ => hcomm i j]
  simp

/-- An idempotent restricted to an invariant subspace is idempotent. -/
theorem restrict_isIdempotentElem {T : Module.End K V} (hT : IsIdempotentElem T)
    {W : Submodule K V} (h : ∀ v ∈ W, T v ∈ W) :
    IsIdempotentElem (T.restrict h : Module.End K W) := by
  refine LinearMap.ext fun w => Subtype.ext ?_
  exact LinearMap.congr_fun hT w

/-- Commuting endomorphisms restricted to an invariant subspace commute. -/
theorem restrict_commute {S T : Module.End K V} (hST : Commute S T) {W : Submodule K V}
    (hS : ∀ v ∈ W, S v ∈ W) (hT : ∀ v ∈ W, T v ∈ W) :
    Commute (S.restrict hS : Module.End K W) (T.restrict hT) := by
  refine LinearMap.ext fun w => Subtype.ext ?_
  exact LinearMap.congr_fun hST w

end Module.End
