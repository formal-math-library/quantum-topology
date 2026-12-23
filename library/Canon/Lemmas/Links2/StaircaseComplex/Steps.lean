/-
Knot complexes in the shape of a staircase.
-/
import Canon.KnotFloer.MappingCone
import Mathlib.Data.Fin.VecNotation

/-!
# Staircases

A staircase has generators `x₀, …, xₙ` and `y₁, …, yₙ`, and `∂ yₖ` is the sum of `xₖ₋₁`, at the end
of a horizontal step, and `xₖ`, at the end of a vertical one.  The steps are given by the Alexander
gradings of the generators.  Here they may have length zero.

## Main definitions

* `Published2.Staircase n`: the gradings of the generators of a staircase with `n` corners.
* `Published2.Staircase.knotComplex`: its knot complex.
* `Published2.Staircase.trefoil`: the staircase of the right-handed trefoil.
-/

noncomputable section

namespace Published2

open Finsupp

/-- The gradings of the generators `x₀, …, xₙ` and `y₁, …, yₙ` of a *staircase*, in which steps may
have length zero: the Alexander gradings do not rise from `x₀` over `y₁`, `x₁`, `y₂` to `xₙ`. -/
structure Staircase (n : ℕ) where
  /-- The Alexander gradings of the generators `x₀, …, xₙ`. -/
  lower : Fin (n + 1) → ℤ
  /-- The Alexander gradings of the generators `y₁, …, yₙ`. -/
  upper : Fin n → ℤ
  /-- The Maslov gradings of the generators `x₀, …, xₙ`. -/
  maslov : Fin (n + 1) → ℤ
  /-- A horizontal step. -/
  upper_le : ∀ k, upper k ≤ lower k.castSucc
  /-- A vertical step. -/
  lower_le : ∀ k, lower k.succ ≤ upper k
  /-- The Maslov grading falls by twice the length of the horizontal step. -/
  maslov_succ : ∀ k, maslov k.succ = maslov k.castSucc - 2 * (lower k.castSucc - upper k)

namespace Staircase

variable {n : ℕ} (S : Staircase n)

/-- The polynomials in `U`. -/
abbrev Poly : Type := MvPolynomial (Fin 1) (ZMod 2)

/-- The boundary of a generator: that of `yₖ` is `Uᵖ xₖ₋₁ + xₖ`, where `p` is the length of the
horizontal step. -/
def boundary : Fin (n + 1) ⊕ Fin n → (Fin (n + 1) ⊕ Fin n →₀ Poly) :=
  Sum.elim 0 fun k =>
    single (.inl k.castSucc) (MvPolynomial.X 0 ^ (S.lower k.castSucc - S.upper k).toNat) +
      single (.inl k.succ) 1

/-- The terms of a power of `U` at one place. -/
private theorem eq_of_mem_support {X : Type*} {a y : X} {q : ℕ} {m : Fin 1 →₀ ℕ}
    (h : m ∈ (single a (MvPolynomial.X 0 ^ q : Poly) y).support) : y = a ∧ m 0 = q := by
  classical
  rw [single_apply] at h
  split_ifs at h with hy
  · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.support_monomial, if_neg one_ne_zero,
      Finset.mem_singleton] at h
    exact ⟨hy.symm, by rw [h, single_eq_same]⟩
  · simp at h

/-- The terms of the boundary of a generator. -/
theorem mem_support_boundary {x y : Fin (n + 1) ⊕ Fin n} {m : Fin 1 →₀ ℕ}
    (h : m ∈ (S.boundary x y).support) : ∃ k, x = .inr k ∧
      ((y = .inl k.castSucc ∧ (m 0 : ℤ) = S.lower k.castSucc - S.upper k) ∨
        (y = .inl k.succ ∧ m 0 = 0)) := by
  classical
  rcases x with j | k
  · simp [boundary] at h
  have hk := S.upper_le k
  refine ⟨k, rfl, (Finset.mem_union.1 (MvPolynomial.support_add h)).imp (fun h => ?_) fun h => ?_⟩
  · obtain ⟨h1, h2⟩ := eq_of_mem_support h
    exact ⟨h1, by omega⟩
  · exact eq_of_mem_support (q := 0) (by rwa [pow_zero])

/-- The knot complex of a staircase. -/
def knotComplex : KnotFloer.KnotComplex (Fin (n + 1) ⊕ Fin n) where
  differential := linearCombination _ S.boundary
  maslov := Sum.elim S.maslov fun k => S.maslov k.succ + 1
  alexander := Sum.elim S.lower S.upper
  finite_generator := inferInstance
  differential_sq := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.zero_apply, linearCombination_single,
      one_smul]
    rcases x with j | k <;> simp [boundary]
  maslov_differential x y m hm := by
    rw [linearCombination_single, one_smul] at hm
    obtain ⟨k, rfl, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ := S.mem_support_boundary hm
    · have := S.maslov_succ k
      simp only [Sum.elim_inl, Sum.elim_inr]
      omega
    · simp [h]
  alexander_differential x y m hm := by
    rw [linearCombination_single, one_smul] at hm
    obtain ⟨k, rfl, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ := S.mem_support_boundary hm
    · simp [h]
    · simpa [h] using S.lower_le k

/-- The staircase of the right-handed trefoil, with one corner. -/
def trefoil : Staircase 1 where
  lower := ![1, -1]
  upper := ![0]
  maslov := ![0, -2]
  upper_le := by decide
  lower_le := by decide
  maslov_succ := by decide

end Staircase

end Published2
