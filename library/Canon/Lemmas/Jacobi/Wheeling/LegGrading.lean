import Canon.Lemmas.Jacobi.Wheeling.LinkKernel
import Canon.Lemmas.Jacobi.Wheeling.LegSpan
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Roots

/-!
# The grading of Jacobi diagrams by the number of legs of a plain colour

The relations between Jacobi diagrams keep the number of legs at a plain colour, so the space of
diagrams is graded by this number. This file gives the operators that multiply a diagram by a
scalar depending on the number of its legs at a plain colour, among them the operator that
multiplies a diagram with `n` legs by `t ^ n`. A polynomial identity with values in a vector
space, valid at all positive integers, holds coefficient by coefficient.

## Main definitions

* `Jacobi.TangleSpace.legWeight`: the operator that multiplies the class of a diagram by a scalar
  depending on the number of its legs at a plain colour.
* `Jacobi.TangleSpace.legScale`: the operator that multiplies a diagram with `n` legs by `t ^ n`.

## Main statements

* `Jacobi.eq_of_forall_sum_pow_smul_eq`: two polynomial functions with values in a vector space
  over a field of characteristic zero that agree at the positive integers have the same
  coefficients.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind) (s : S)

/-- The operator that multiplies the class of a diagram by `g n`, where `n` is the number of legs
of the diagram at the plain colour `s`. The relations between diagrams keep the number of legs
at a plain colour, so the operator is well defined. -/
def legWeight (hs : κ s = SiteKind.asterisk) (g : ℕ → k) :
    TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  lift (fun D => g (D.numLegs s) • of k κ D)
    (fun D E h => by rw [numLegs_eq_of_iso h s, of_iso h])
    (fun D v i j hij => by
      have h : (D.swapSlots v i j).numLegs s = D.numLegs s := rfl
      rw [h, of_swapSlots D v hij, smul_neg])
    (fun D v w hD hvw => by
      have h1 : (D.ihxSwap v w 1 hD (by decide)).numLegs s = D.numLegs s := rfl
      have h2 : (D.ihxSwap v w 2 hD (by decide)).numLegs s = D.numLegs s := rfl
      rw [h1, h2, ← smul_add, ← of_ihx D hD hvw])
    (fun D t l₁ l₂ p q hpq ht hl => by
      have hts : t ≠ s := by
        rintro rfl
        rcases ht with ht | ht <;> rw [hs] at ht <;> cases ht
      have hq : q ∉ D.legs s := fun h =>
        D.legs_disjoint t s hts (by rw [hl]; simp) h
      have h1 : (D.fuse p q hpq).numLegs s = D.numLegs s :=
        TangleDiagram.numLegs_fuse_of_notMem D p q hpq s hq
      have h2 : (D.permLegs (Equiv.swap p q)).numLegs s = D.numLegs s :=
        List.length_map _
      rw [h1, h2, ← smul_sub, ← of_stu D hpq ht hl])
    (fun D t ℓ ht hℓ => by
      have hts : t ≠ s := by
        rintro rfl
        rw [hs] at ht
        cases ht
      have hq : ℓ ∉ D.legs s := fun h => D.legs_disjoint t s hts hℓ h
      have h1 : ∀ v : {v : D.L // v ≠ ℓ}, (D.fuse v.1 ℓ v.2).numLegs s = D.numLegs s :=
        fun v => TangleDiagram.numLegs_fuse_of_notMem D v.1 ℓ v.2 s hq
      have h2 : ∀ v : {v : D.L // v ≠ ℓ},
          (if v.1 ∈ D.legs t then
              g ((D.fuse v.1 ℓ v.2).numLegs s) • of k κ (D.fuse v.1 ℓ v.2)
            else 0) =
          g (D.numLegs s) • (if v.1 ∈ D.legs t then of k κ (D.fuse v.1 ℓ v.2) else 0) :=
        fun v => by
          rw [h1 v]
          split_ifs
          · rfl
          · exact (smul_zero _).symm
      rw [Finset.sum_congr rfl fun v _ => h2 v, ← Finset.smul_sum, of_link D ht hℓ, smul_zero])

variable {κ s}

/-- The value of `legWeight` on the class of a diagram. -/
@[simp]
theorem legWeight_of (hs : κ s = SiteKind.asterisk) (g : ℕ → k) (D : TangleDiagram S) :
    legWeight k κ s hs g (of k κ D) = g (D.numLegs s) • of k κ D :=
  lift_of _ _ _ _ _ _ D

variable (κ s)

/-- The operator that multiplies the class of a diagram with `n` legs at the plain colour `s` by
`t ^ n`. -/
def legScale (hs : κ s = SiteKind.asterisk) (t : k) :
    TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  legWeight k κ s hs fun n => t ^ n

variable {κ s}

/-- The operator `legScale t` on the class of a diagram. -/
theorem legScale_of (hs : κ s = SiteKind.asterisk) (t : k) (D : TangleDiagram S) :
    legScale k κ s hs t (of k κ D) = t ^ D.numLegs s • of k κ D :=
  legWeight_of k hs _ D

end TangleSpace

/-- Two polynomial functions of an integer `n`, with values in a vector space over a field of
characteristic zero, that agree at all `n ≥ 1` have the same coefficients. -/
theorem eq_of_forall_sum_pow_smul_eq {k : Type*} [Field k] [CharZero k] {M : Type*}
    [AddCommGroup M] [Module k M] (N : ℕ) (a b : ℕ → M)
    (h : ∀ n : ℕ, 1 ≤ n → ∑ j ∈ Finset.range (N + 1), (n : k) ^ j • a j
      = ∑ j ∈ Finset.range (N + 1), (n : k) ^ j • b j)
    {j : ℕ} (hj : j ≤ N) : a j = b j := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  set p : Polynomial k :=
    ∑ i ∈ Finset.range (N + 1), Polynomial.monomial i (φ (a i - b i)) with hp
  have hroot : ∀ n : ℕ, 1 ≤ n → p.IsRoot (n : k) := by
    intro n hn
    have h1 : φ (∑ i ∈ Finset.range (N + 1), (n : k) ^ i • (a i - b i)) = 0 := by
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, h n hn, sub_self, map_zero]
    rw [Polynomial.IsRoot, hp, Polynomial.eval_finsetSum]
    rw [map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_monomial, map_smul, smul_eq_mul, mul_comm]
  have hinf : Set.Infinite {x : k | p.IsRoot x} := by
    refine Set.Infinite.mono (s := Set.range fun n : ℕ => ((n + 1 : ℕ) : k)) ?_ ?_
    · rintro _ ⟨n, rfl⟩
      exact hroot (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    · exact Set.infinite_range_of_injective fun m n hmn =>
        Nat.succ_injective (Nat.cast_injective hmn)
  have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p hinf
  have hc : p.coeff j = φ (a j - b j) := by
    rw [hp, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
    · rw [Polynomial.coeff_monomial, if_pos rfl]
    · intro i _ hij
      rw [Polynomial.coeff_monomial, if_neg hij]
    · intro hjN
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hjN
  rw [← hc, hp0, Polynomial.coeff_zero]

end Jacobi

end
