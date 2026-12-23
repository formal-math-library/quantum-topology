import Canon.Lemmas.Hecke.LimitLift
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.GroupTheory.Perm.Support

/-!
# The symmetric group model of the Hecke tower at `a = 0`, `b = 1`

For `a = 0` and `b = 1` the Hecke relations are those of the adjacent transpositions, so the
inductive limit of the tower maps to the group algebra of the permutations of `ℕ`, the generator
`T i` going to the transposition of `i` and `i + 1`.  The image of the algebra on `n` strands is
supported on the permutations that fix every `j ≥ n`.  Composing with coefficient functionals
gives linear functionals on the limit: the coefficient of the identity is a trace that vanishes
on `x * T n` for `x` from the algebra on `n + 1` strands, and adding the coefficient of a
`3`-cycle gives a functional with the same vanishing that is not a trace.
-/

namespace HeckeAlgebraB

open Equiv

variable (R : Type*) [CommRing R]

/-- The transposition of `i` and `i + 1`, as an element of the group algebra of the permutations
of `ℕ`. -/
noncomputable def adjSwap (i : ℕ) : MonoidAlgebra R (Perm ℕ) :=
  MonoidAlgebra.of R (Perm ℕ) (swap i (i + 1))

/-- An adjacent transposition squares to one. -/
theorem adjSwap_mul_self (i : ℕ) : adjSwap R i * adjSwap R i = 1 := by
  rw [adjSwap, ← map_mul, swap_mul_self, map_one]

/-- Neighbouring adjacent transpositions satisfy the braid relation. -/
theorem adjSwap_braid (i : ℕ) :
    adjSwap R i * adjSwap R (i + 1) * adjSwap R i =
      adjSwap R (i + 1) * adjSwap R i * adjSwap R (i + 1) := by
  have h : swap i (i + 1) * swap (i + 1) (i + 1 + 1) * swap i (i + 1) =
      swap (i + 1) (i + 1 + 1) * swap i (i + 1) * swap (i + 1) (i + 1 + 1) := by
    rw [swap_mul_swap_mul_swap (x := i) (y := i + 1) (z := i + 1 + 1) (by omega) (by omega),
      swap_comm i (i + 1), swap_comm (i + 1) (i + 1 + 1),
      swap_mul_swap_mul_swap (x := i + 1 + 1) (y := i + 1) (z := i) (by omega) (by omega),
      swap_comm]
  simp only [adjSwap, ← map_mul, h]

/-- Adjacent transpositions at distance at least two commute. -/
theorem adjSwap_comm (i j : ℕ) (h : i + 2 ≤ j) :
    adjSwap R i * adjSwap R j = adjSwap R j * adjSwap R i := by
  have hd : Perm.Disjoint (swap i (i + 1)) (swap j (j + 1)) :=
    Perm.disjoint_swap_swap (by simp; omega)
  simp only [adjSwap, ← map_mul, hd.commute.eq]

variable {R}

/-- The symmetric group model: for `a = 0` and `b = 1`, the algebra map from the inductive limit
of the Hecke tower to the group algebra of the permutations of `ℕ` that sends the generator
`T i` to the transposition of `i` and `i + 1`. -/
noncomputable def permModel (a b : R) (ha : a = 0) (hb : b = 1) :
    Limit R a b →ₐ[R] MonoidAlgebra R (Perm ℕ) :=
  limitLift a b (adjSwap R)
    (fun i => by rw [adjSwap_mul_self, ha, hb, zero_smul, zero_add, map_one])
    (adjSwap_braid R) (adjSwap_comm R)

/-- The symmetric group model sends the image of `T i` to the transposition of `i` and `i + 1`. -/
theorem permModel_toLimit_T (a b : R) (ha : a = 0) (hb : b = 1) (n : ℕ) (i : Fin (n - 1)) :
    permModel a b ha hb (toLimit a b n (T a b i)) = adjSwap R i.val :=
  limitLift_toLimit_T a b _ _ _ _ n i

variable (R)

/-- The elements of the group algebra of the permutations of `ℕ` that are supported on the
permutations fixing every `j ≥ n`. -/
def permLevel (n : ℕ) : Subalgebra R (MonoidAlgebra R (Perm ℕ)) where
  carrier := {y | ∀ σ : Perm ℕ, y.coeff σ ≠ 0 → ∀ j, n ≤ j → σ j = j}
  mul_mem' := by
    classical
    intro x y hx hy σ hσ j hj
    have hmem : σ ∈ (x * y).coeff.support := Finsupp.mem_support_iff.mpr hσ
    obtain ⟨σ₁, h₁, σ₂, h₂, rfl⟩ :=
      Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset x y hmem)
    rw [Perm.mul_apply, hy σ₂ (Finsupp.mem_support_iff.mp h₂) j hj,
      hx σ₁ (Finsupp.mem_support_iff.mp h₁) j hj]
  add_mem' := by
    intro x y hx hy σ hσ j hj
    by_cases h : x.coeff σ = 0
    · refine hy σ (fun h' => hσ ?_) j hj
      rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, h, h', add_zero]
    · exact hx σ h j hj
  algebraMap_mem' := by
    classical
    intro r σ hσ j _
    have h1 : σ = 1 := by
      by_contra hne
      apply hσ
      change (MonoidAlgebra.single (1 : Perm ℕ) r).coeff σ = 0
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Ne.symm hne)]
    rw [h1]
    rfl

variable {R}

/-- Membership in `permLevel`: every permutation with nonzero coefficient fixes every `j ≥ n`. -/
theorem mem_permLevel {n : ℕ} {y : MonoidAlgebra R (Perm ℕ)} :
    y ∈ permLevel R n ↔ ∀ σ : Perm ℕ, y.coeff σ ≠ 0 → ∀ j, n ≤ j → σ j = j :=
  Iff.rfl

/-- An element of `permLevel R n` has coefficient zero at every permutation that moves
some `j ≥ n`. -/
theorem coeff_eq_zero_of_mem_permLevel {n : ℕ} {y : MonoidAlgebra R (Perm ℕ)}
    (hy : y ∈ permLevel R n) (σ : Perm ℕ) (j : ℕ) (hj : n ≤ j) (hσ : σ j ≠ j) :
    y.coeff σ = 0 := by
  by_contra h
  exact hσ (hy σ h j hj)

/-- The transposition of `i` and `i + 1` is supported on the permutations fixing every
`j ≥ i + 2`. -/
theorem adjSwap_mem_permLevel (i n : ℕ) (h : i + 2 ≤ n) : adjSwap R i ∈ permLevel R n := by
  classical
  intro σ hσ j hj
  have h1 : σ = swap i (i + 1) := by
    by_contra hne
    apply hσ
    change (MonoidAlgebra.single (swap i (i + 1)) (1 : R)).coeff σ = 0
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Ne.symm hne)]
  rw [h1]
  exact swap_apply_of_ne_of_ne (by omega) (by omega)

/-- The symmetric group model sends the algebra on `n` strands into the elements supported on
the permutations that fix every `j ≥ n`. -/
theorem permModel_toLimit_mem (a b : R) (ha : a = 0) (hb : b = 1) (n : ℕ)
    (x : HeckeAlgebraB R a b n) : permModel a b ha hb (toLimit a b n x) ∈ permLevel R n :=
  familyLift_mem a b _ _ _ _ (permLevel R n) n
    (fun i => adjSwap_mem_permLevel i.val n (by have := i.isLt; omega)) x

/-- The coefficient of a permutation, as a linear functional on the group algebra. -/
noncomputable def permCoeff (σ : Perm ℕ) : MonoidAlgebra R (Perm ℕ) →ₗ[R] R :=
  (Finsupp.lapply σ).comp (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- The functional `permCoeff σ` takes the coefficient at `σ`. -/
theorem permCoeff_apply (σ : Perm ℕ) (y : MonoidAlgebra R (Perm ℕ)) :
    permCoeff σ y = y.coeff σ :=
  rfl

/-- The coefficient of the identity is a trace on the group algebra. -/
theorem permCoeff_one_mul_comm (x y : MonoidAlgebra R (Perm ℕ)) :
    permCoeff 1 (x * y) = permCoeff 1 (y * x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [add_mul, mul_add, map_add, h₁, h₂]
  | single g r =>
    simp only [permCoeff_apply, MonoidAlgebra.coeff_single_mul_apply,
      MonoidAlgebra.coeff_mul_single_apply, mul_one, one_mul, mul_comm]

/-- The `3`-cycle `0 ↦ 2 ↦ 1 ↦ 0`, the product of the transposition of `1`, `2` and the
transposition of `0`, `1`. -/
def threeCycle : Perm ℕ :=
  swap 1 2 * swap 0 1

/-- The `3`-cycle sends no `n` to `n + 1`. -/
theorem threeCycle_apply_ne (n : ℕ) : threeCycle n ≠ n + 1 := by
  rw [threeCycle, Perm.mul_apply]
  rcases Nat.lt_or_ge n 3 with h | h
  · obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    all_goals simp [swap_apply_def]
  · rw [swap_apply_of_ne_of_ne (a := 0) (b := 1) (x := n) (by omega) (by omega),
      swap_apply_of_ne_of_ne (a := 1) (b := 2) (x := n) (by omega) (by omega)]
    omega

/-- The `3`-cycle is not the identity. -/
theorem threeCycle_ne_one : threeCycle ≠ 1 := by
  intro h
  have := congrArg (fun σ : Perm ℕ => σ 0) h
  simp [threeCycle] at this

/-- The product of the transpositions of `0`, `1` and of `1`, `2`, in this order, is neither the
identity nor the `3`-cycle `threeCycle`. -/
theorem swap_mul_swap_ne :
    swap 0 1 * swap 1 2 ≠ (1 : Perm ℕ) ∧ swap 0 1 * swap 1 2 ≠ threeCycle := by
  constructor
  · intro h
    have := congrArg (fun σ : Perm ℕ => σ 0) h
    simp [swap_apply_def] at this
  · intro h
    have := congrArg (fun σ : Perm ℕ => σ 0) h
    simp [threeCycle, swap_apply_def] at this

section Functionals

variable (a b : R) (ha : a = 0) (hb : b = 1)

/-- The regular trace of the symmetric group model: the coefficient of the identity
permutation, as a linear functional on the inductive limit of the Hecke tower with `a = 0`,
`b = 1`. -/
noncomputable def regularTrace : Limit R a b →ₗ[R] R :=
  (permCoeff 1).comp (permModel a b ha hb).toLinearMap

/-- The regular trace takes the value one at one. -/
theorem regularTrace_one : regularTrace a b ha hb 1 = 1 := by
  classical
  change permCoeff 1 (permModel a b ha hb 1) = 1
  rw [map_one, permCoeff_apply, MonoidAlgebra.coeff_one_one]

/-- The regular trace is a trace. -/
theorem regularTrace_mul_comm (x y : Limit R a b) :
    regularTrace a b ha hb (x * y) = regularTrace a b ha hb (y * x) := by
  change permCoeff 1 (permModel a b ha hb (x * y)) = permCoeff 1 (permModel a b ha hb (y * x))
  rw [map_mul (permModel a b ha hb), map_mul (permModel a b ha hb), permCoeff_one_mul_comm]

/-- A coefficient of the symmetric group model at `x * T n`, for `x` from the algebra on `n + 1`
strands, vanishes at every permutation that does not send `n` to `n + 1`. -/
theorem permCoeff_permModel_mul_T (σ : Perm ℕ) (n : ℕ) (hσ : σ n ≠ n + 1)
    (x : HeckeAlgebraB R a b (n + 1)) :
    permCoeff σ (permModel a b ha hb
      (toLimit a b (n + 1) x * toLimit a b (n + 2) (T a b (Fin.last n)))) = 0 := by
  rw [map_mul (permModel a b ha hb), permModel_toLimit_T, permCoeff_apply, adjSwap,
    MonoidAlgebra.of_apply, MonoidAlgebra.coeff_mul_single_apply, mul_one]
  refine coeff_eq_zero_of_mem_permLevel (permModel_toLimit_mem a b ha hb (n + 1) x) _ (n + 1)
    le_rfl ?_
  rw [Fin.val_last, swap_inv, Perm.mul_apply, swap_apply_right]
  exact hσ

/-- The regular trace vanishes on `x * T n` when `x` comes from the algebra on `n + 1`
strands. -/
theorem regularTrace_mul_T (n : ℕ) (x : HeckeAlgebraB R a b (n + 1)) :
    regularTrace a b ha hb
      (toLimit a b (n + 1) x * toLimit a b (n + 2) (T a b (Fin.last n))) = 0 :=
  permCoeff_permModel_mul_T a b ha hb 1 n (by simp) x

/-- A functional on the limit at `a = 0`, `b = 1` that is not a trace: the sum of the
coefficients of the identity and of the `3`-cycle `threeCycle` in the symmetric group model. -/
noncomputable def skewFunctional : Limit R a b →ₗ[R] R :=
  (permCoeff 1 + permCoeff threeCycle).comp (permModel a b ha hb).toLinearMap

/-- The functional `skewFunctional` takes the value one at one. -/
theorem skewFunctional_one : skewFunctional a b ha hb 1 = 1 := by
  classical
  change permCoeff 1 (permModel a b ha hb 1) + permCoeff threeCycle (permModel a b ha hb 1) = 1
  rw [map_one, permCoeff_apply, permCoeff_apply, MonoidAlgebra.coeff_one_one,
    MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    if_neg (Ne.symm threeCycle_ne_one), add_zero]

/-- The functional `skewFunctional` vanishes on `x * T n` when `x` comes from the algebra on
`n + 1` strands. -/
theorem skewFunctional_mul_T (n : ℕ) (x : HeckeAlgebraB R a b (n + 1)) :
    skewFunctional a b ha hb
      (toLimit a b (n + 1) x * toLimit a b (n + 2) (T a b (Fin.last n))) = 0 := by
  change permCoeff 1 (permModel a b ha hb _) + permCoeff threeCycle (permModel a b ha hb _) = 0
  rw [permCoeff_permModel_mul_T a b ha hb 1 n (by simp) x,
    permCoeff_permModel_mul_T a b ha hb threeCycle n (threeCycle_apply_ne n) x, add_zero]

/-- The functional `skewFunctional` takes the value one at `T 1 * T 0`. -/
theorem skewFunctional_T_one_mul_T_zero :
    skewFunctional a b ha hb (toLimit a b 3 (T a b 1 * T a b 0)) = 1 := by
  classical
  change permCoeff 1 (permModel a b ha hb _) + permCoeff threeCycle (permModel a b ha hb _) = 1
  rw [map_mul (toLimit a b 3), map_mul (permModel a b ha hb), permModel_toLimit_T,
    permModel_toLimit_T, adjSwap, adjSwap, ← map_mul (MonoidAlgebra.of R (Perm ℕ)),
    permCoeff_apply, permCoeff_apply, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply]
  have h : (swap ((1 : Fin (3 - 1)) : ℕ) (((1 : Fin (3 - 1)) : ℕ) + 1) *
      swap ((0 : Fin (3 - 1)) : ℕ) (((0 : Fin (3 - 1)) : ℕ) + 1) : Perm ℕ) = threeCycle := rfl
  rw [h, if_neg threeCycle_ne_one, if_pos rfl, zero_add]

/-- The functional `skewFunctional` vanishes at `T 0 * T 1`. -/
theorem skewFunctional_T_zero_mul_T_one :
    skewFunctional a b ha hb (toLimit a b 3 (T a b 0 * T a b 1)) = 0 := by
  classical
  change permCoeff 1 (permModel a b ha hb _) + permCoeff threeCycle (permModel a b ha hb _) = 0
  rw [map_mul (toLimit a b 3), map_mul (permModel a b ha hb), permModel_toLimit_T,
    permModel_toLimit_T, adjSwap, adjSwap, ← map_mul (MonoidAlgebra.of R (Perm ℕ)),
    permCoeff_apply, permCoeff_apply, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply]
  have h : (swap ((0 : Fin (3 - 1)) : ℕ) (((0 : Fin (3 - 1)) : ℕ) + 1) *
      swap ((1 : Fin (3 - 1)) : ℕ) (((1 : Fin (3 - 1)) : ℕ) + 1) : Perm ℕ) =
        swap 0 1 * swap 1 2 := rfl
  rw [h, if_neg swap_mul_swap_ne.1, if_neg swap_mul_swap_ne.2, add_zero]

end Functionals

end HeckeAlgebraB
