/-
Sums of the lifts of all permutations, weighted by a root of the quadratic relation.
-/
import Canon.Lemmas.Garside.PermBraid
import Canon.Lemmas.Hecke.PermSum
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Module

/-!
# Weighted sums of the lifts of all permutations

Let `T i`, for `i : Fin m`, be elements of an algebra over a commutative ring that satisfy the
braid relations and the quadratic relation `T i * T i = z • T i + 1`, and let `c` be a scalar
with `c * c = z * c + 1`.  The sum `∑ π, c ^ ℓ(π) • T_π` of the lifts `T_π` of all permutations
`π` of `Fin (m + 1)`, weighted by the powers of `c` of the numbers of inversions, is an
eigenvector of the multiplication by each `T i`, on either side, for the eigenvalue `c`.  It
follows that the product of two such sums is a scalar multiple of the second one.

## Main results

* `Garside.Perm.permSum T c`: the weighted sum.
* `Garside.Perm.gen_mul_permSum`, `Garside.Perm.permSum_mul_gen`: the eigenvector equations.
* `Garside.Perm.permBraid_mul_permSum`: the product of a lift with the sum.
* `Garside.Perm.permSum_mul_permSum`: the product of two sums.
* `Garside.Perm.permBraid_smul`: the lifts for rescaled generators.
* `Garside.Perm.map_permBraid`: the image of a lift under a homomorphism.
-/

open Equiv Finset

namespace Garside.Perm

variable {m : ℕ} {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The sum of the lifts of all permutations of `Fin (m + 1)` to an algebra with elements `T i`,
the lift of `π` weighted by `c ^ invCount π`. -/
noncomputable def permSum (T : Fin m → A) (c : R) : A :=
  ∑ π : Equiv.Perm (Fin (m + 1)), c ^ invCount π • permBraid T π

/-- Multiplying a permutation on the left by an adjacent transposition changes the number of
inversions by one, up or down. -/
theorem invCount_adjSwap_mul_eq_or (i : Fin m) (π : Equiv.Perm (Fin (m + 1))) :
    invCount (adjSwap i * π) = invCount π + 1 ∨ invCount (adjSwap i * π) + 1 = invCount π := by
  rcases lt_trichotomy (π⁻¹ i.castSucc) (π⁻¹ i.succ) with h | h | h
  · exact Or.inl (invCount_adjSwap_mul_of_lt h)
  · simp [Fin.ext_iff] at h
  · exact Or.inr (invCount_adjSwap_mul_of_gt h)

/-- Multiplying a permutation on the right by an adjacent transposition changes the number of
inversions by one, up or down. -/
theorem invCount_mul_adjSwap_eq_or (i : Fin m) (π : Equiv.Perm (Fin (m + 1))) :
    invCount (π * adjSwap i) = invCount π + 1 ∨ invCount (π * adjSwap i) + 1 = invCount π := by
  rcases lt_trichotomy (π i.castSucc) (π i.succ) with h | h | h
  · exact Or.inl (invCount_mul_adjSwap_of_lt h)
  · simp [Fin.ext_iff] at h
  · exact Or.inr (invCount_mul_adjSwap_of_gt h)

variable {T : Fin m → A} {z c : R}

/-- The sum `permSum T c` is an eigenvector of the left multiplication by each `T i`, for the
eigenvalue `c`. -/
theorem gen_mul_permSum (hT : BraidRel T) (hq : ∀ i, T i * T i = z • T i + 1)
    (hc : c * c = z * c + 1) (i : Fin m) : T i * permSum T c = c • permSum T c := by
  classical
  have key : ∀ (Y : A) (l : ℕ), T i * (c ^ l • Y + c ^ (l + 1) • (T i * Y)) =
      c • (c ^ l • Y + c ^ (l + 1) • (T i * Y)) := by
    intro Y l
    have h1 : T i * (T i * Y) = z • (T i * Y) + Y := by
      rw [← mul_assoc, hq, add_mul, one_mul, smul_mul_assoc]
    have h2 : c • c ^ (l + 1) • (T i * Y) = (c ^ l * (z * c + 1)) • (T i * Y) := by
      rw [← hc, smul_smul]
      congr 1
      ring
    rw [mul_add, mul_smul_comm, mul_smul_comm, h1, smul_add c, h2]
    module
  have hU : ∀ π : Equiv.Perm (Fin (m + 1)), invCount (adjSwap i * π) = invCount π + 1 →
      permBraid T (adjSwap i * π) = T i * permBraid T π := by
    intro π h
    rw [permBraid_mul hT (by rw [invCount_adjSwap, h, add_comm]), permBraid_adjSwap hT]
  have hsplit : permSum T c = ∑ π ∈ univ.filter
      (fun π : Equiv.Perm (Fin (m + 1)) => invCount (adjSwap i * π) = invCount π + 1),
      (c ^ invCount π • permBraid T π + c ^ (invCount π + 1) • (T i * permBraid T π)) := by
    rw [permSum, ← sum_filter_add_sum_filter_not univ
      (fun π : Equiv.Perm (Fin (m + 1)) => invCount (adjSwap i * π) = invCount π + 1),
      sum_add_distrib]
    congr 1
    refine sum_nbij' (fun π => adjSwap i * π) (fun π => adjSwap i * π) ?_ ?_ ?_ ?_ ?_
    · intro π hπ
      rw [mem_filter] at hπ ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [adjSwap_mul_cancel_left]
      rcases invCount_adjSwap_mul_eq_or i π with h | h
      · exact absurd h hπ.2
      · exact h.symm
    · intro π hπ
      rw [mem_filter] at hπ ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [adjSwap_mul_cancel_left, hπ.2]
      omega
    · intro π _
      exact adjSwap_mul_cancel_left i π
    · intro π _
      exact adjSwap_mul_cancel_left i π
    · intro π hπ
      rw [mem_filter] at hπ
      have h : invCount (adjSwap i * π) + 1 = invCount π := by
        rcases invCount_adjSwap_mul_eq_or i π with h | h
        · exact absurd h hπ.2
        · exact h
      have h' := hU (adjSwap i * π) (by rw [adjSwap_mul_cancel_left, h])
      rw [adjSwap_mul_cancel_left] at h'
      rw [h, h']
  rw [hsplit, mul_sum, smul_sum]
  exact sum_congr rfl fun π _ => key _ _

/-- The sum `permSum T c` is an eigenvector of the right multiplication by each `T i`, for the
eigenvalue `c`. -/
theorem permSum_mul_gen (hT : BraidRel T) (hq : ∀ i, T i * T i = z • T i + 1)
    (hc : c * c = z * c + 1) (i : Fin m) : permSum T c * T i = c • permSum T c := by
  classical
  have key : ∀ (Y : A) (l : ℕ), (c ^ l • Y + c ^ (l + 1) • (Y * T i)) * T i =
      c • (c ^ l • Y + c ^ (l + 1) • (Y * T i)) := by
    intro Y l
    have h1 : Y * T i * T i = z • (Y * T i) + Y := by
      rw [mul_assoc, hq, mul_add, mul_one, mul_smul_comm]
    have h2 : c • c ^ (l + 1) • (Y * T i) = (c ^ l * (z * c + 1)) • (Y * T i) := by
      rw [← hc, smul_smul]
      congr 1
      ring
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, h1, smul_add c, h2]
    module
  have hU : ∀ π : Equiv.Perm (Fin (m + 1)), invCount (π * adjSwap i) = invCount π + 1 →
      permBraid T (π * adjSwap i) = permBraid T π * T i := by
    intro π h
    rw [permBraid_mul hT (by rw [invCount_adjSwap, h]), permBraid_adjSwap hT]
  have hcancel : ∀ π : Equiv.Perm (Fin (m + 1)), π * adjSwap i * adjSwap i = π := by
    intro π
    rw [mul_assoc, adjSwap_mul_self, mul_one]
  have hsplit : permSum T c = ∑ π ∈ univ.filter
      (fun π : Equiv.Perm (Fin (m + 1)) => invCount (π * adjSwap i) = invCount π + 1),
      (c ^ invCount π • permBraid T π + c ^ (invCount π + 1) • (permBraid T π * T i)) := by
    rw [permSum, ← sum_filter_add_sum_filter_not univ
      (fun π : Equiv.Perm (Fin (m + 1)) => invCount (π * adjSwap i) = invCount π + 1),
      sum_add_distrib]
    congr 1
    refine sum_nbij' (fun π => π * adjSwap i) (fun π => π * adjSwap i) ?_ ?_ ?_ ?_ ?_
    · intro π hπ
      rw [mem_filter] at hπ ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [hcancel]
      rcases invCount_mul_adjSwap_eq_or i π with h | h
      · exact absurd h hπ.2
      · exact h.symm
    · intro π hπ
      rw [mem_filter] at hπ ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [hcancel, hπ.2]
      omega
    · intro π _
      exact hcancel π
    · intro π _
      exact hcancel π
    · intro π hπ
      rw [mem_filter] at hπ
      have h : invCount (π * adjSwap i) + 1 = invCount π := by
        rcases invCount_mul_adjSwap_eq_or i π with h | h
        · exact absurd h hπ.2
        · exact h
      have h' := hU (π * adjSwap i) (by rw [hcancel, h])
      rw [hcancel] at h'
      rw [h, h']
  rw [hsplit, sum_mul, smul_sum]
  exact sum_congr rfl fun π _ => key _ _

/-- The product of the lift of a permutation `π` with the sum `permSum T c` is the sum times
`c ^ invCount π`. -/
theorem permBraid_mul_permSum (hT : BraidRel T) (hq : ∀ i, T i * T i = z • T i + 1)
    (hc : c * c = z * c + 1) (π : Equiv.Perm (Fin (m + 1))) :
    permBraid T π * permSum T c = c ^ invCount π • permSum T c := by
  obtain ⟨w, rfl, hw⟩ := exists_isReduced π
  rw [permBraid_wordPerm hT hw, hw]
  clear hw
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc, ih, mul_smul_comm,
      gen_mul_permSum hT hq hc, smul_smul, List.length_cons, pow_succ]

/-- The product of two of the sums, for scalars `c` and `c'`, is the second sum times the sum of
the powers `(c * c') ^ invCount π`. -/
theorem permSum_mul_permSum (hT : BraidRel T) (hq : ∀ i, T i * T i = z • T i + 1) (c : R)
    {c' : R} (hc' : c' * c' = z * c' + 1) :
    permSum T c * permSum T c' =
      (∑ π : Equiv.Perm (Fin (m + 1)), (c * c') ^ invCount π) • permSum T c' := by
  have h : permSum T c * permSum T c' =
      ∑ π : Equiv.Perm (Fin (m + 1)), c ^ invCount π • (permBraid T π * permSum T c') := by
    show (∑ π : Equiv.Perm (Fin (m + 1)), c ^ invCount π • permBraid T π) * permSum T c' = _
    rw [sum_mul]
    exact sum_congr rfl fun π _ => smul_mul_assoc _ _ _
  rw [h, sum_smul]
  refine sum_congr rfl fun π _ => ?_
  rw [permBraid_mul_permSum hT hq hc', smul_smul, mul_pow]

/-- Rescaled elements satisfy the braid relations. -/
theorem BraidRel.smul (hT : BraidRel T) (x : R) : BraidRel fun i => x • T i where
  comm i j h := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, hT.comm i j h]
  braid i j h := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
      hT.braid i j h]

/-- The lift of a permutation `π` for the rescaled elements `x • T i` is the lift for the
elements `T i` times `x ^ invCount π`. -/
theorem permBraid_smul (hT : BraidRel T) (x : R) (π : Equiv.Perm (Fin (m + 1))) :
    permBraid (fun i => x • T i) π = x ^ invCount π • permBraid T π := by
  obtain ⟨w, rfl, hw⟩ := exists_isReduced π
  rw [permBraid_wordPerm (hT.smul x) hw, permBraid_wordPerm hT hw, hw]
  clear hw
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, smul_mul_smul_comm,
      List.length_cons, pow_succ']

/-- A homomorphism of monoids carries the lift of a permutation to the lift for the images of
the elements. -/
theorem map_permBraid {M N : Type*} [Monoid M] [Monoid N] {σ : Fin m → M} (hσ : BraidRel σ)
    (f : M →* N) (π : Equiv.Perm (Fin (m + 1))) :
    f (permBraid σ π) = permBraid (fun i => f (σ i)) π := by
  have hf : BraidRel fun i => f (σ i) :=
    ⟨fun i j h => by rw [← map_mul, ← map_mul, hσ.comm i j h],
      fun i j h => by rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, hσ.braid i j h]⟩
  obtain ⟨w, rfl, hw⟩ := exists_isReduced π
  rw [permBraid_wordPerm hσ hw, permBraid_wordPerm hf hw, map_list_prod, List.map_map]
  rfl

end Garside.Perm
