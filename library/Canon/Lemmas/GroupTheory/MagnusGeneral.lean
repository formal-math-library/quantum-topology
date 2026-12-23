/-
The leading term, on the lower central series of a free group, of every expansion of Magnus type.
-/
import Canon.Lemmas.GroupTheory.LieClass

/-!
# Leading terms of expansions of a free group

Let `φ` be a homomorphism from the free group on `X` to the units of the completed free algebra
on `X` which sends every generator `x` to a series with constant term `1` and linear term
`q • x`, for a fixed scalar `q`.  The Magnus expansion is the case `q = 1` in which the series of
`x` is `1 + x`; the holonomy of a flat connection with residues the generators is another.

For `g` in the `k`-th term `F_k` of the lower central series, the series `φ g` is `1` plus terms
of degree at least `k`, and its term of degree `k` is `q ^ k` times the noncommutative polynomial
of the class of `g` in the free Lie algebra: the leading term does not depend on the expansion.
The proof runs along the construction of the lower central series, as for the Magnus expansion:
leading terms add up on products, change sign on inverses, and the leading term of a commutator
is the bracket of the leading terms.

## Main results

* `FreeGroup.LeadsWith`: a series is `1` plus terms of degree at least `n`, with a given Lie
  element, scaled by `q ^ n`, as its term of degree `n`.
* `FreeGroup.component_eq_of_mem_lowerCentralSeries`: the leading term of `φ g` for `g` in `F_k`,
  over a field of characteristic zero.
-/

open GradedCompletion

namespace FreeGroup

open FreeLieAlgebra

section Ring

variable {R : Type*} [CommRing R] {X : Type*}

/-- The series `u` of the completed free algebra is `1` plus terms of degree at least `n`, and
its term of degree `n` is `q ^ n` times the noncommutative polynomial of the Lie element `ℓ`. -/
def LeadsWith (q : R) (n : ℕ) (u : GradedCompletion (FreeAlgebra.gradedPart R X))
    (ℓ : FreeLieAlgebra R X) : Prop :=
  u - 1 ∈ degreeGE (FreeAlgebra.gradedPart R X) n ∧
    component (FreeAlgebra.gradedPart R X) n (u - 1) = q ^ n • toFreeAlgebra R X ℓ

/-- The series `1` leads with zero in every degree. -/
theorem leadsWith_one (q : R) (n : ℕ) :
    LeadsWith q n (1 : GradedCompletion (FreeAlgebra.gradedPart R X)) 0 := by
  refine ⟨?_, ?_⟩ <;> simp

variable {q : R} {u v u' v' : GradedCompletion (FreeAlgebra.gradedPart R X)}
  {ℓ ℓ' : FreeLieAlgebra R X}

/-- Leading Lie elements in a positive degree add up on products. -/
theorem LeadsWith.mul {n : ℕ} (hn : 0 < n) (hu : LeadsWith q n u ℓ) (hv : LeadsWith q n v ℓ') :
    LeadsWith q n (u * v) (ℓ + ℓ') :=
  ⟨sub_one_mul_mem_degreeGE hu.1 hv.1, by
    rw [component_mul_of_sub_one_mem_degreeGE hn hu.1 hv.1, hu.2, hv.2, map_add, smul_add]⟩

/-- The leading Lie element of a right inverse, in a positive degree, is the opposite. -/
theorem LeadsWith.of_mul_eq_one {n : ℕ} (hn : 0 < n) (h : u * u' = 1)
    (hu : LeadsWith q n u ℓ) : LeadsWith q n u' (-ℓ) :=
  ⟨sub_one_mem_degreeGE_of_mul_eq_one h hu.1, by
    rw [component_of_mul_eq_one hn h hu.1, hu.2, map_neg, smul_neg]⟩

/-- The commutator `u * v * u⁻¹ * v⁻¹` of series which lead in the degrees `m` and `n` leads in
the degree `m + n`, with the bracket of their leading Lie elements. -/
theorem LeadsWith.commutator {m n : ℕ} (hu : LeadsWith q m u ℓ) (hv : LeadsWith q n v ℓ')
    (huu' : u * u' = 1) (hvv' : v * v' = 1)
    (hu' : component (FreeAlgebra.gradedPart R X) 0 u' = 1)
    (hv' : component (FreeAlgebra.gradedPart R X) 0 v' = 1) :
    LeadsWith q (m + n) (u * v * u' * v') ⁅ℓ, ℓ'⁆ := by
  have e := commutator_sub_one_eq huu' hvv'
  have hc : (u - 1) * (v - 1) - (v - 1) * (u - 1) ∈
      degreeGE (FreeAlgebra.gradedPart R X) (m + n) :=
    Submodule.sub_mem _ (mul_mem_degreeGE hu.1 hv.1)
      (by rw [add_comm]; exact mul_mem_degreeGE hv.1 hu.1)
  have h0 : u' * v' ∈ degreeGE (FreeAlgebra.gradedPart R X) 0 := by simp
  refine ⟨?_, ?_⟩
  · rw [e]
    have := mul_mem_degreeGE hc h0
    simpa using this
  · have h1 := component_add_mul_of_mem_degreeGE hc h0
    rw [add_zero] at h1
    rw [e, h1, component_zero_mul, hu', hv', mul_one, mul_one, map_sub,
      component_add_mul_of_mem_degreeGE hu.1 hv.1, add_comm m n,
      component_add_mul_of_mem_degreeGE hv.1 hu.1, hu.2, hv.2, toFreeAlgebra_lie,
      smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (q ^ n) (q ^ m), ← smul_sub, ← pow_add,
      add_comm n m]

variable (φ : FreeGroup X →* (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ)

/-- The product of the series of an element and of its inverse is `1`. -/
theorem val_mul_val_inv (g : FreeGroup X) :
    ((φ g : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) :
      GradedCompletion (FreeAlgebra.gradedPart R X)) * (φ g⁻¹ :
        (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) = 1 := by
  rw [← Units.val_mul, ← _root_.map_mul, mul_inv_cancel, _root_.map_one, Units.val_one]

variable {φ}

/-- If the series of the generators have the constant term `1`, so has the series of every
element. -/
theorem component_zero_eq_one
    (h0 : ∀ x, component (FreeAlgebra.gradedPart R X) 0
      (φ (of x) : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) = 1) (g : FreeGroup X) :
    component (FreeAlgebra.gradedPart R X) 0
      (φ g : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) = 1 := by
  induction g using FreeGroup.induction_on with
  | C1 => rw [_root_.map_one, Units.val_one, component_zero_one]
  | of x => exact h0 x
  | inv_of x ih =>
    have h := congrArg (component (FreeAlgebra.gradedPart R X) 0) (val_mul_val_inv φ (of x))
    rwa [component_zero_mul, ih, one_mul, component_zero_one] at h
  | mul g h hg hh => rw [_root_.map_mul, Units.val_mul, component_zero_mul, hg, hh, one_mul]

/-- If the series of every generator `x` has the constant term `1` and the linear term `q • x`,
the series of every element leads in degree one with the Lie element with which its Magnus
expansion leads. -/
theorem exists_leadsIn_leadsWith_one
    (h0 : ∀ x, component (FreeAlgebra.gradedPart R X) 0
      (φ (of x) : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) = 1)
    (h1 : ∀ x, component (FreeAlgebra.gradedPart R X) 1
      (φ (of x) : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) = q • FreeAlgebra.ι R x)
    (g : FreeGroup X) :
    ∃ ℓ, LeadsIn R X 1 g ℓ ∧
      LeadsWith q 1 (φ g : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) ℓ := by
  induction g using FreeGroup.induction_on with
  | C1 =>
    refine ⟨0, leadsIn_one 1, ?_⟩
    rw [_root_.map_one, Units.val_one]
    exact leadsWith_one q 1
  | of x =>
    refine ⟨_, leadsIn_of x, mem_degreeGE.mpr fun d hd => ?_, ?_⟩
    · obtain rfl : d = 0 := by omega
      rw [map_sub, h0, component_zero_one, sub_self]
    · rw [map_sub, h1, component_one, if_neg one_ne_zero, sub_zero, toFreeAlgebra_of, pow_one]
  | inv_of x ih =>
    obtain ⟨ℓ, hℓ, hℓ'⟩ := ih
    exact ⟨_, hℓ.inv Nat.one_pos, hℓ'.of_mul_eq_one Nat.one_pos (val_mul_val_inv φ (of x))⟩
  | mul g h hg hh =>
    obtain ⟨ℓ, hℓ, hℓ'⟩ := hg
    obtain ⟨ℓ₂, hℓ₂, hℓ₂'⟩ := hh
    refine ⟨_, hℓ.mul Nat.one_pos hℓ₂, ?_⟩
    rw [_root_.map_mul, Units.val_mul]
    exact hℓ'.mul Nat.one_pos hℓ₂'

/-- If the series of every generator `x` has the constant term `1` and the linear term `q • x`,
the series of an element of the term `F_{k+1}` of the lower central series (index `k` in
Mathlib) leads in degree `k + 1` with the Lie element with which its Magnus expansion leads. -/
theorem exists_leadsIn_leadsWith_of_mem_lowerCentralSeries
    (h0 : ∀ x, component (FreeAlgebra.gradedPart R X) 0
      (φ (of x) : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) = 1)
    (h1 : ∀ x, component (FreeAlgebra.gradedPart R X) 1
      (φ (of x) : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) = q • FreeAlgebra.ι R x)
    (k : ℕ) {g : FreeGroup X} (hg : g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k) :
    ∃ ℓ, LeadsIn R X (k + 1) g ℓ ∧
      LeadsWith q (k + 1) (φ g : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) ℓ := by
  induction k generalizing g with
  | zero => exact exists_leadsIn_leadsWith_one h0 h1 g
  | succ k ih =>
    rw [Subgroup.mem_lowerCentralSeries_succ_iff] at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, ha, b, -, rfl⟩ := hx
      obtain ⟨ℓ, hℓ, hℓ'⟩ := ih ha
      obtain ⟨ℓ₂, hℓ₂, hℓ₂'⟩ := exists_leadsIn_leadsWith_one h0 h1 b
      refine ⟨_, hℓ.commutator hℓ₂, ?_⟩
      rw [commutatorElement_def, _root_.map_mul, _root_.map_mul, _root_.map_mul, Units.val_mul,
        Units.val_mul, Units.val_mul]
      exact hℓ'.commutator hℓ₂' (val_mul_val_inv φ a) (val_mul_val_inv φ b)
        (component_zero_eq_one h0 a⁻¹) (component_zero_eq_one h0 b⁻¹)
    | one =>
      refine ⟨0, leadsIn_one _, ?_⟩
      rw [_root_.map_one, Units.val_one]
      exact leadsWith_one q _
    | mul x y _ _ hx hy =>
      obtain ⟨ℓ, hℓ, hℓ'⟩ := hx
      obtain ⟨ℓ₂, hℓ₂, hℓ₂'⟩ := hy
      refine ⟨_, hℓ.mul (Nat.succ_pos _) hℓ₂, ?_⟩
      rw [_root_.map_mul, Units.val_mul]
      exact hℓ'.mul (Nat.succ_pos _) hℓ₂'
    | inv x _ hx =>
      obtain ⟨ℓ, hℓ, hℓ'⟩ := hx
      exact ⟨_, hℓ.inv (Nat.succ_pos _),
        hℓ'.of_mul_eq_one (Nat.succ_pos _) (val_mul_val_inv φ x)⟩

end Ring

variable {K : Type*} [Field K] [CharZero K] {X : Type*} {q : K}
  {φ : FreeGroup X →* (GradedCompletion (FreeAlgebra.gradedPart K X))ˣ}

/-- **The leading term of an expansion on the lower central series.**  Over a field of
characteristic zero, let `φ` be a homomorphism from the free group on `X` to the units of the
completed free algebra such that the series of every generator `x` has the constant term `1` and
the linear term `q • x`.  For `k ≥ 1` and `g` in the `k`-th term `F_k` of the lower central
series (index `k - 1` in Mathlib), the series of `g` has the constant term `1`, no term of degree
`d` for `0 < d < k`, and its term of degree `k` is `q ^ k` times the noncommutative polynomial of
the class of `g` in the free Lie algebra. -/
theorem component_eq_of_mem_lowerCentralSeries
    (h0 : ∀ x, component (FreeAlgebra.gradedPart K X) 0
      (φ (of x) : (GradedCompletion (FreeAlgebra.gradedPart K X))ˣ) = 1)
    (h1 : ∀ x, component (FreeAlgebra.gradedPart K X) 1
      (φ (of x) : (GradedCompletion (FreeAlgebra.gradedPart K X))ˣ) = q • FreeAlgebra.ι K x)
    {k : ℕ} (hk : 1 ≤ k) {g : FreeGroup X}
    (hg : g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k - 1)) :
    component (FreeAlgebra.gradedPart K X) 0
        (φ g : (GradedCompletion (FreeAlgebra.gradedPart K X))ˣ) = 1 ∧
      (∀ d, 0 < d → d < k → component (FreeAlgebra.gradedPart K X) d
        (φ g : (GradedCompletion (FreeAlgebra.gradedPart K X))ˣ) = 0) ∧
      component (FreeAlgebra.gradedPart K X) k
        (φ g : (GradedCompletion (FreeAlgebra.gradedPart K X))ˣ) =
          q ^ k • toFreeAlgebra K X (lieClass K k g) := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hg
  obtain ⟨ℓ, hℓ, hℓ'⟩ := exists_leadsIn_leadsWith_of_mem_lowerCentralSeries h0 h1 k hg
  refine ⟨component_zero_eq_one h0 g, fun d hd hdk => ?_, ?_⟩
  · have h := mem_degreeGE.mp hℓ'.1 d hdk
    rwa [map_sub, component_one, if_neg hd.ne', sub_zero] at h
  · have h := hℓ'.2
    rwa [map_sub, component_one, if_neg (Nat.succ_ne_zero k), sub_zero, ← hℓ.lieClass_eq] at h

end FreeGroup
