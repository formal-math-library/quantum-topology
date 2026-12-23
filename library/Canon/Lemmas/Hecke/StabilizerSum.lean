/-
Weighted sums of the lifts of the permutations that preserve a colouring of the points.
-/
import Canon.Lemmas.Garside.PermBraid
import Canon.Lemmas.Hecke.PermSum
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Weighted sums over the stabiliser of a colouring

Let `T i` satisfy the braid relations and `T i * T i = a • T i + b • 1`, let `c` be a scalar with
`c * c * b = 1 + c * a`, and let `f` colour the points of `Fin (m + 1)`.  The sum of the lifts of
the permutations that preserve `f`, weighted by the powers of `c` of the numbers of inversions, is
an eigenvector, for the eigenvalue `c * b`, of the multiplication on either side by each `T i`
whose two points have one colour.

For the relation `(T - t) (T + 1) = 0` the scalars are `c = 1`, with the eigenvalue `t`, and
`c = -t⁻¹`, with the eigenvalue `-1`: these are the products of the symmetrisers of the rows and of
the antisymmetrisers of the columns in the idempotents of Aiston and Morton.

## Main results

* `Garside.Perm.stabSum`: the weighted sum.
* `Garside.Perm.gen_mul_stabSum`, `Garside.Perm.stabSum_mul_gen`: the eigenvector equations.
-/

open Equiv Finset

namespace Garside.Perm

variable {m : ℕ} {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A] [DecidableEq ι]

/-- The permutations that preserve the colouring `f`. -/
def colourStab (f : Fin (m + 1) → ι) : Finset (Equiv.Perm (Fin (m + 1))) :=
  univ.filter fun π => ∀ a, f (π a) = f a

/-- Membership in the stabiliser of a colouring. -/
theorem mem_colourStab {f : Fin (m + 1) → ι} {π : Equiv.Perm (Fin (m + 1))} :
    π ∈ colourStab f ↔ ∀ a, f (π a) = f a := by
  simp [colourStab]

/-- The identity preserves every colouring. -/
theorem one_mem_colourStab (f : Fin (m + 1) → ι) : (1 : Equiv.Perm (Fin (m + 1))) ∈ colourStab f :=
  mem_colourStab.2 fun _ => rfl

/-- The stabiliser is closed under products. -/
theorem mul_mem_colourStab {f : Fin (m + 1) → ι} {π ρ : Equiv.Perm (Fin (m + 1))}
    (hπ : π ∈ colourStab f) (hρ : ρ ∈ colourStab f) : π * ρ ∈ colourStab f :=
  mem_colourStab.2 fun a => (mem_colourStab.1 hπ (ρ a)).trans (mem_colourStab.1 hρ a)

/-- The stabiliser is closed under inverses. -/
theorem inv_mem_colourStab {f : Fin (m + 1) → ι} {π : Equiv.Perm (Fin (m + 1))}
    (hπ : π ∈ colourStab f) : π⁻¹ ∈ colourStab f :=
  mem_colourStab.2 fun a => by
    have h := mem_colourStab.1 hπ (π⁻¹ a)
    rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h
    exact h.symm

/-- The adjacent transposition of two points of one colour preserves the colouring. -/
theorem adjSwap_mem_colourStab {f : Fin (m + 1) → ι} {i : Fin m} (h : f i.castSucc = f i.succ) :
    adjSwap i ∈ colourStab f :=
  mem_colourStab.2 fun a => by
    rw [adjSwap, swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, h]
    · rw [h2, h]
    · rfl

/-- The sum of the lifts of the permutations that preserve the colouring `f`, the lift of `π`
weighted by `c ^ invCount π`. -/
noncomputable def stabSum (T : Fin m → A) (c : R) (f : Fin (m + 1) → ι) : A :=
  ∑ π ∈ colourStab f, c ^ invCount π • permBraid T π

variable {T : Fin m → A} {a b c : R} {f : Fin (m + 1) → ι}

/-- The weighted sum over the stabiliser is an eigenvector of the left multiplication by a
generator whose two points have one colour. -/
theorem gen_mul_stabSum (hT : BraidRel T) (hq : ∀ i, T i * T i = a • T i + b • (1 : A))
    (hc : c * c * b = 1 + c * a) {i : Fin m} (hi : f i.castSucc = f i.succ) :
    T i * stabSum T c f = (c * b) • stabSum T c f := by
  classical
  obtain ⟨s, hs, hss, hs'⟩ : ∃ s, s = adjSwap i ∧ s * s = 1 ∧ s ∈ colourStab f :=
    ⟨_, rfl, adjSwap_mul_self i, adjSwap_mem_colourStab hi⟩
  have hsc : ∀ π : Equiv.Perm (Fin (m + 1)), s * (s * π) = π := fun π => by
    rw [← mul_assoc, hss, one_mul]
  have hdich : ∀ π : Equiv.Perm (Fin (m + 1)),
      invCount (s * π) = invCount π + 1 ∨ invCount (s * π) + 1 = invCount π := by
    intro π
    rw [hs]
    rcases lt_trichotomy (π⁻¹ i.castSucc) (π⁻¹ i.succ) with h | h | h
    · exact Or.inl (invCount_adjSwap_mul_of_lt h)
    · simp [Fin.ext_iff] at h
    · exact Or.inr (invCount_adjSwap_mul_of_gt h)
  have hU : ∀ π, invCount (s * π) = invCount π + 1 →
      permBraid T (s * π) = T i * permBraid T π := by
    intro π h
    rw [hs] at h ⊢
    rw [permBraid_mul hT (by rw [invCount_adjSwap, h, add_comm]), permBraid_adjSwap hT]
  have key : ∀ (Y : A) (l : ℕ), T i * (c ^ l • Y + c ^ (l + 1) • (T i * Y)) =
      (c * b) • (c ^ l • Y + c ^ (l + 1) • (T i * Y)) := by
    intro Y l
    have h1 : T i * (T i * Y) = a • (T i * Y) + b • Y := by
      rw [← mul_assoc, hq, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
    rw [mul_add, mul_smul_comm, mul_smul_comm, h1]
    linear_combination (norm := module) (-c ^ l * hc) • (T i * Y)
  have hsplit : stabSum T c f = ∑ π ∈ (colourStab f).filter
      (fun π => invCount (s * π) = invCount π + 1),
      (c ^ invCount π • permBraid T π + c ^ (invCount π + 1) • (T i * permBraid T π)) := by
    rw [stabSum, ← sum_filter_add_sum_filter_not (colourStab f)
      (fun π => invCount (s * π) = invCount π + 1), sum_add_distrib]
    congr 1
    refine sum_nbij' (fun π => s * π) (fun π => s * π) ?_ ?_ (fun π _ => hsc π) (fun π _ => hsc π)
      ?_
    · intro π hπ
      rw [mem_filter] at hπ ⊢
      refine ⟨mul_mem_colourStab hs' hπ.1, ?_⟩
      rw [hsc]
      exact ((hdich π).resolve_left hπ.2).symm
    · intro π hπ
      rw [mem_filter] at hπ ⊢
      refine ⟨mul_mem_colourStab hs' hπ.1, ?_⟩
      rw [hsc, hπ.2]
      omega
    · intro π hπ
      rw [mem_filter] at hπ
      have h := (hdich π).resolve_left hπ.2
      have h' := hU (s * π) (by rw [hsc, h])
      rw [hsc] at h'
      rw [h, h']
  rw [hsplit, mul_sum, smul_sum]
  exact sum_congr rfl fun π _ => key _ _

/-- The weighted sum over the stabiliser is an eigenvector of the right multiplication by a
generator whose two points have one colour. -/
theorem stabSum_mul_gen (hT : BraidRel T) (hq : ∀ i, T i * T i = a • T i + b • (1 : A))
    (hc : c * c * b = 1 + c * a) {i : Fin m} (hi : f i.castSucc = f i.succ) :
    stabSum T c f * T i = (c * b) • stabSum T c f := by
  classical
  obtain ⟨s, hs, hss, hs'⟩ : ∃ s, s = adjSwap i ∧ s * s = 1 ∧ s ∈ colourStab f :=
    ⟨_, rfl, adjSwap_mul_self i, adjSwap_mem_colourStab hi⟩
  have hsc : ∀ π : Equiv.Perm (Fin (m + 1)), π * s * s = π := fun π => by
    rw [mul_assoc, hss, mul_one]
  have hdich : ∀ π : Equiv.Perm (Fin (m + 1)),
      invCount (π * s) = invCount π + 1 ∨ invCount (π * s) + 1 = invCount π := by
    intro π
    rw [hs]
    rcases lt_trichotomy (π i.castSucc) (π i.succ) with h | h | h
    · exact Or.inl (invCount_mul_adjSwap_of_lt h)
    · simp [Fin.ext_iff] at h
    · exact Or.inr (invCount_mul_adjSwap_of_gt h)
  have hU : ∀ π, invCount (π * s) = invCount π + 1 →
      permBraid T (π * s) = permBraid T π * T i := by
    intro π h
    rw [hs] at h ⊢
    rw [permBraid_mul hT (by rw [invCount_adjSwap, h]), permBraid_adjSwap hT]
  have key : ∀ (Y : A) (l : ℕ), (c ^ l • Y + c ^ (l + 1) • (Y * T i)) * T i =
      (c * b) • (c ^ l • Y + c ^ (l + 1) • (Y * T i)) := by
    intro Y l
    have h1 : Y * T i * T i = a • (Y * T i) + b • Y := by
      rw [mul_assoc, hq, mul_add, mul_smul_comm, mul_smul_comm, mul_one]
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, h1]
    linear_combination (norm := module) (-c ^ l * hc) • (Y * T i)
  have hsplit : stabSum T c f = ∑ π ∈ (colourStab f).filter
      (fun π => invCount (π * s) = invCount π + 1),
      (c ^ invCount π • permBraid T π + c ^ (invCount π + 1) • (permBraid T π * T i)) := by
    rw [stabSum, ← sum_filter_add_sum_filter_not (colourStab f)
      (fun π => invCount (π * s) = invCount π + 1), sum_add_distrib]
    congr 1
    refine sum_nbij' (fun π => π * s) (fun π => π * s) ?_ ?_ (fun π _ => hsc π) (fun π _ => hsc π)
      ?_
    · intro π hπ
      rw [mem_filter] at hπ ⊢
      refine ⟨mul_mem_colourStab hπ.1 hs', ?_⟩
      rw [hsc]
      exact ((hdich π).resolve_left hπ.2).symm
    · intro π hπ
      rw [mem_filter] at hπ ⊢
      refine ⟨mul_mem_colourStab hπ.1 hs', ?_⟩
      rw [hsc, hπ.2]
      omega
    · intro π hπ
      rw [mem_filter] at hπ
      have h := (hdich π).resolve_left hπ.2
      have h' := hU (π * s) (by rw [hsc, h])
      rw [hsc] at h'
      rw [h, h']
  rw [hsplit, sum_mul, smul_sum]
  exact sum_congr rfl fun π _ => key _ _

end Garside.Perm
