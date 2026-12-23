/-
Path elements of the Hecke algebra on joint eigenvectors of the Jucys–Murphy elements.
-/
import Canon.Lemmas.Hecke.JucysMurphyCommutator
import Canon.Lemmas.Hecke.Seminormal.JucysMurphyMul
import Canon.Lemmas.Hecke.Seminormal.PathElement
import Canon.Lemmas.Young.AlcovePath
import Mathlib.Tactic.Module

/-!
# Path elements on eigenvectors of the Jucys–Murphy elements

The element `stdElt t n m S` of a standard tableau is a product of Lagrange polynomials in the
Jucys–Murphy elements, so in every algebra that receives the Hecke algebra it acts on a joint
eigenvector of the Jucys–Murphy elements by the product of the values of these polynomials.

* `HeckeAlgebraB.ContentRep.jm_succ_mul_T`, `T_mul_jm_succ`, `commute_T_jm_of_lt`,
  `commute_T_jm_of_ge`: the relations between the generators and the Jucys–Murphy elements.
* `HeckeAlgebraB.ContentRep.map_stdElt_mul_of_eigen`: the element of a regular tableau fixes the
  joint eigenvectors with the contents of the tableau.
* `HeckeAlgebraB.ContentRep.map_stdElt_mul_eq_zero_of_swap`: the element of a tableau kills
  the joint eigenvectors with the contents of a regular tableau obtained by exchanging two
  consecutive entries.
* `HeckeAlgebraB.ContentRep.map_stdElt_swap`: **the swap identity.** If the image `p` of the
  element of a regular tableau `S` is an idempotent on which the Jucys–Murphy elements act by
  the contents of `S`, and the tableau `S'` obtained by exchanging the entries `i + 1`, `i + 2`
  is regular, with image `p'`, then `p T_i p' T_i p = (t + α (t - 1 - α)) p`, where
  `α ([c'] - [c]) = 1 + (t - 1) [c']` for the contents `c`, `c'` of the two entries.
* `HeckeAlgebraB.ContentRep.isUnit_qnum_sub_of_swap`, `swap_factor_eq`: the quantum integers of
  the two contents differ by a unit, and over a field the factor is
  `t [d - 1] [d + 1] / [d] ^ 2` for the axial distance `d = c' - c`.
-/

namespace HeckeAlgebraB

namespace ContentRep

open YoungDiagram Polynomial

variable {R : Type*} [CommRing R]

section Abstract

variable {B : Type*} [Ring B] [Algebra R B]

/-- The relation between consecutive Jucys–Murphy elements, in an algebra: for
`L' = t⁻¹ (A L A + A)` with `A * A = (t - 1) A + t`, `L' * A = (t - 1) L' + A * L + 1`. -/
theorem jmStep_mul {t tinv : R} (ht : tinv * t = 1) {A L : B}
    (hA : A * A = (t - 1) • A + t • (1 : B)) :
    tinv • (A * L * A + A) * A = (t - 1) • (tinv • (A * L * A + A)) + (A * L + 1) := by
  have key : A * L * A * A = (t - 1) • (A * L * A) + t • (A * L) := by
    rw [mul_assoc (A * L), hA, mul_add, mul_smul_comm, mul_smul_comm, mul_one]
  calc tinv • (A * L * A + A) * A = tinv • (A * L * A * A + A * A) := by
        rw [smul_mul_assoc, add_mul]
    _ = tinv • ((t - 1) • (A * L * A + A) + t • (A * L + 1)) := by
        rw [key, hA]
        module
    _ = (t - 1) • (tinv • (A * L * A + A)) + (A * L + 1) := by
        rw [smul_add, smul_comm tinv (t - 1), smul_smul tinv t, ht, one_smul]

/-- The relation between consecutive Jucys–Murphy elements, in an algebra, on the other side:
`A * L' = (t - 1) L' + L * A + 1`. -/
theorem mul_jmStep {t tinv : R} (ht : tinv * t = 1) {A L : B}
    (hA : A * A = (t - 1) • A + t • (1 : B)) :
    A * tinv • (A * L * A + A) = (t - 1) • (tinv • (A * L * A + A)) + (L * A + 1) := by
  have key : A * (A * L * A) = (t - 1) • (A * L * A) + t • (L * A) := by
    rw [mul_assoc A L A, ← mul_assoc A A, hA, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  calc A * tinv • (A * L * A + A) = tinv • (A * (A * L * A) + A * A) := by
        rw [mul_smul_comm, mul_add]
    _ = tinv • ((t - 1) • (A * L * A + A) + t • (L * A + 1)) := by
        rw [key, hA]
        module
    _ = (t - 1) • (tinv • (A * L * A + A)) + (L * A + 1) := by
        rw [smul_add, smul_comm tinv (t - 1), smul_smul tinv t, ht, one_smul]

/-- The Jucys–Murphy element two steps above commutes with a generator: for braided `A`, `B`
with `B` commuting with `L`, the element `t⁻¹ (B (t⁻¹ (A L A + A)) B + B)` commutes with `A`. -/
theorem commute_jmStep_jmStep {t tinv : R} (ht : tinv * t = 1) {A C L : B}
    (hbr : A * C * A = C * A * C) (hA : A * A = (t - 1) • A + t • (1 : B))
    (hCL : C * L = L * C) :
    Commute A (tinv • (C * (tinv • (A * L * A + A)) * C + C)) := by
  have h1 : A * (C * A * L * A * C) = C * A * L * A * C * A := by
    calc A * (C * A * L * A * C) = A * C * A * L * A * C := by simp only [mul_assoc]
      _ = C * A * (C * L) * A * C := by rw [hbr]; simp only [mul_assoc]
      _ = C * A * L * (C * A * C) := by rw [hCL]; simp only [mul_assoc]
      _ = C * A * L * A * C * A := by rw [← hbr]; simp only [mul_assoc]
  have h2 : A * (C * A * C) = (t - 1) • (A * C * A) + t • (C * A) := by
    rw [← hbr, ← mul_assoc, ← mul_assoc, hA, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc, smul_mul_assoc, one_mul]
  have h3 : C * A * C * A = (t - 1) • (A * C * A) + t • (A * C) := by
    rw [← hbr, mul_assoc (A * C), hA, mul_add, mul_smul_comm, mul_smul_comm, mul_one, mul_assoc]
  have e : C * (tinv • (A * L * A + A)) * C = tinv • (C * A * L * A * C + C * A * C) := by
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
    simp only [mul_assoc]
  have h4 : A * (C * A * L * A * C + C * A * C) - (C * A * L * A * C + C * A * C) * A =
      t • (C * A - A * C) := by
    rw [mul_add, add_mul, h1, h2, h3]
    module
  change A * _ = _ * A
  rw [e, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have h5 : A * (C * A * L * A * C + C * A * C) =
      (C * A * L * A * C + C * A * C) * A + t • (C * A - A * C) := by
    rw [← h4]
    abel
  have h6 : tinv • (t • (C * A - A * C)) = C * A - A * C := by rw [smul_smul, ht, one_smul]
  rw [h5, smul_add tinv ((C * A * L * A * C + C * A * C) * A), h6]
  congr 1
  abel

end Abstract

section Relations

variable (t : Rˣ) {m : ℕ}

/-- The quadratic relation of a generator, with scalars. -/
theorem T_mul_self_smul (i : Fin (m - 1)) :
    T ((t : R) - 1) (t : R) i * T ((t : R) - 1) (t : R) i =
      ((t : R) - 1) • T ((t : R) - 1) (t : R) i +
        (t : R) • (1 : HeckeAlgebraB R ((t : R) - 1) t m) := by
  rw [T_mul_self, Algebra.algebraMap_eq_smul_one]

/-- The recursion of the Jucys–Murphy elements below the number of strands. -/
theorem jm_succ_of_lt {i : ℕ} (hi : i < m - 1) :
    jm t m (i + 1) = ((t⁻¹ : Rˣ) : R) •
      (T ((t : R) - 1) (t : R) ⟨i, hi⟩ * jm t m i * T ((t : R) - 1) (t : R) ⟨i, hi⟩ +
        T ((t : R) - 1) (t : R) ⟨i, hi⟩) := by
  rw [jm_succ, genN_of_lt _ _ hi]

/-- `L_(i+1) T_i = (t - 1) L_(i+1) + T_i L_i + 1`. -/
theorem jm_succ_mul_T {i : ℕ} (hi : i < m - 1) :
    jm t m (i + 1) * T ((t : R) - 1) (t : R) ⟨i, hi⟩ =
      ((t : R) - 1) • jm t m (i + 1) + (T ((t : R) - 1) (t : R) ⟨i, hi⟩ * jm t m i + 1) := by
  rw [jm_succ_of_lt t hi]
  exact jmStep_mul (Units.inv_mul t) (T_mul_self_smul t ⟨i, hi⟩)

/-- `T_i L_(i+1) = (t - 1) L_(i+1) + L_i T_i + 1`. -/
theorem T_mul_jm_succ {i : ℕ} (hi : i < m - 1) :
    T ((t : R) - 1) (t : R) ⟨i, hi⟩ * jm t m (i + 1) =
      ((t : R) - 1) • jm t m (i + 1) + (jm t m i * T ((t : R) - 1) (t : R) ⟨i, hi⟩ + 1) := by
  rw [jm_succ_of_lt t hi]
  exact mul_jmStep (Units.inv_mul t) (T_mul_self_smul t ⟨i, hi⟩)

/-- A generator commutes with the Jucys–Murphy elements of the strands before it. -/
theorem commute_T_jm_of_lt (i : Fin (m - 1)) {j : ℕ} (hj : j < i.val) :
    Commute (T ((t : R) - 1) (t : R) i) (jm t m j) := by
  induction j with
  | zero =>
    rw [jm_zero]
    exact Commute.zero_right _
  | succ j ih =>
    have hj' : j < m - 1 := by have := i.isLt; omega
    have h1 : Commute (T ((t : R) - 1) (t : R) i) (T ((t : R) - 1) (t : R) ⟨j, hj'⟩) :=
      (T_comm _ _ ⟨j, hj'⟩ i (by simp only; omega)).symm
    rw [jm_succ_of_lt t hj']
    exact (((h1.mul_right (ih (by omega))).mul_right h1).add_right h1).smul_right _

/-- A generator commutes with the Jucys–Murphy elements of the strands after its two strands. -/
theorem commute_T_jm_of_ge (i : Fin (m - 1)) {j : ℕ} (hj : i.val + 2 ≤ j) :
    Commute (T ((t : R) - 1) (t : R) i) (jm t m j) := by
  induction j, hj using Nat.le_induction with
  | base =>
    by_cases h : i.val + 1 < m - 1
    · rw [jm_succ_of_lt t h, jm_succ_of_lt t i.isLt]
      refine commute_jmStep_jmStep (Units.inv_mul t) ?_ (T_mul_self_smul t i) ?_
      · exact T_braid _ _ i ⟨i.val + 1, h⟩ rfl
      · exact (commute_T_jm_of_lt t ⟨i.val + 1, h⟩ (Nat.lt_succ_self _)).eq
    · rw [jm_succ, genN, dif_neg h]
      simp
  | succ j hj ih =>
    by_cases h : j < m - 1
    · have h1 : Commute (T ((t : R) - 1) (t : R) i) (T ((t : R) - 1) (t : R) ⟨j, h⟩) :=
        T_comm _ _ i ⟨j, h⟩ hj
      rw [jm_succ_of_lt t h]
      exact (((h1.mul_right ih).mul_right h1).add_right h1).smul_right _
    · rw [jm_succ, genN, dif_neg h]
      simp

end Relations

section Eval

variable (t : Rˣ) (n : ℕ)

/-- The Lagrange polynomial of a content takes the value `1` at its quantum integer, when the
differences to the quantum integers of the other contents are units. -/
theorem eval_lagPoly_self (μ : YoungDiagram) (c : ℤ)
    (h : ∀ c' ∈ (addContents n μ).erase c, IsUnit (qnum t c - qnum t c')) :
    (lagPoly t n μ c).eval (qnum t c) = 1 := by
  unfold lagPoly
  rw [eval_prod]
  refine Finset.prod_eq_one fun c' hc' => ?_
  rw [eval_mul, eval_C, eval_sub, eval_X, eval_C, Ring.inverse_mul_cancel _ (h c' hc')]

/-- The Lagrange polynomial of a content vanishes at the quantum integers of the other
contents. -/
theorem eval_lagPoly_of_mem (μ : YoungDiagram) (c : ℤ) {c' : ℤ}
    (h : c' ∈ (addContents n μ).erase c) : (lagPoly t n μ c).eval (qnum t c') = 0 := by
  unfold lagPoly
  rw [eval_prod]
  refine Finset.prod_eq_zero h ?_
  rw [eval_mul, eval_sub, eval_X, eval_C, eval_C, sub_self, mul_zero]

/-- The Jucys–Murphy elements are compatible with the inclusions of the Hecke algebras. -/
theorem incl_jm_of_lt {m j : ℕ} (hj : j < m) :
    incl ((t : R) - 1) (t : R) (Nat.le_succ m) (jm t m j) = jm t (m + 1) j := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  exact incl_jm t m' (by omega)

variable {B : Type*} [Ring B] [Algebra R B]

/-- **The element of a regular tableau fixes the joint eigenvectors of its contents.** Let `φ`
be a homomorphism from the Hecke algebra on `m` strands to an algebra and `X` an element on
which the Jucys–Murphy elements act by the quantum integers of the contents of a regular
tableau `S`. Then the element of `S` fixes `X`. -/
theorem map_stdElt_mul_of_eigen : ∀ (m : ℕ) (S : Std m), IsRegular t n S →
    ∀ (φ : HeckeAlgebraB R ((t : R) - 1) t m →ₐ[R] B) (X : B),
      (∀ (j : ℕ) (hj : j < m), φ (jm t m j) * X = qnum t (S.content ⟨j, hj⟩) • X) →
      φ (stdElt t n m S) * X = X
  | 0, S, _, φ, X, _ => by rw [stdElt_zero, map_one, one_mul]
  | m + 1, S, hS, φ, X, hX => by
    have h1 : φ (lagElt t n S.trunc.shape (S.content (Fin.last m)) m) * X = X := by
      unfold lagElt
      rw [← aeval_algHom_apply, aeval_mul_of_mul_eq_smul (hX m (Nat.lt_succ_self m))]
      have e : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
      rw [e, eval_lagPoly_self t n _ _ hS.2.2, one_smul]
    rw [stdElt_succ, map_mul, mul_assoc, h1]
    refine map_stdElt_mul_of_eigen m S.trunc hS.1
      (φ.comp (incl ((t : R) - 1) (t : R) (Nat.le_succ m))) X fun j hj => ?_
    rw [AlgHom.comp_apply, incl_jm_of_lt t hj]
    exact hX j (Nat.lt_succ_of_lt hj)

/-- If the tableau obtained from `S` by exchanging its last two entries is regular, then the
content of the last entry of `S` is one of the other contents of the cells that can be added
at the last but one step of `S`. -/
theorem content_mem_erase_of_swap {i : ℕ} (S : Std (i + 2)) (h : i + 1 < i + 2)
    (hd : 2 ≤ |S.content ⟨i + 1, h⟩ - S.content ⟨i, Nat.lt_of_succ_lt h⟩|)
    (hS' : IsRegular t n (S.swap ⟨i, Nat.lt_of_succ_lt h⟩ h hd)) :
    S.content ⟨i + 1, h⟩ ∈
      (addContents n S.trunc.trunc.shape).erase (S.trunc.content (Fin.last i)) := by
  refine Finset.mem_erase.2 ⟨fun h0 => ?_, ?_⟩
  · have h3 : S.trunc.content (Fin.last i) = S.content ⟨i, Nat.lt_of_succ_lt h⟩ := rfl
    rw [h0, h3, sub_self, abs_zero] at hd
    omega
  · have h3 := hS'.1.2.1
    rw [Std.trunc_trunc_swap S hd] at h3
    have h4 : (S.swap ⟨i, Nat.lt_of_succ_lt h⟩ h hd).trunc.content (Fin.last i) =
        S.content ⟨i + 1, h⟩ := by
      rw [Std.trunc_content, Std.swap_content]
      congr 1
      have e1 : (Fin.last i).castSucc = (⟨i, Nat.lt_of_succ_lt h⟩ : Fin (i + 1 + 1)) := rfl
      rw [e1, Equiv.swap_apply_left]
    rw [h4] at h3
    exact h3

/-- For a regular tableau whose entries `i + 1` and `i + 2` can be exchanged to a regular
tableau, the quantum integers of the contents of the two entries differ by a unit. -/
theorem isUnit_qnum_sub_of_swap : ∀ (m : ℕ) (S : Std m) (i : ℕ) (h : i + 1 < m)
    (hd : 2 ≤ |S.content ⟨i + 1, h⟩ - S.content ⟨i, Nat.lt_of_succ_lt h⟩|),
    IsRegular t n S → IsRegular t n (S.swap ⟨i, Nat.lt_of_succ_lt h⟩ h hd) →
    IsUnit (qnum t (S.content ⟨i, Nat.lt_of_succ_lt h⟩) - qnum t (S.content ⟨i + 1, h⟩))
  | 0, _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | m + 1, S, i, h, hd, hS, hS' => by
    by_cases h2 : i + 1 < m
    · have e := Std.trunc_swap S ⟨i, Nat.lt_of_succ_lt h2⟩ h2 hd hd
      exact isUnit_qnum_sub_of_swap m S.trunc i h2 hd hS.1 (e ▸ hS'.1)
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨i, by omega⟩
      have hik : i = k := by omega
      subst hik
      exact hS.1.2.2 _ (content_mem_erase_of_swap t n S h hd hS')

/-- **The element of a tableau kills the joint eigenvectors of the contents of a swapped
tableau.** Let the tableau obtained from `S` by exchanging the entries `i + 1` and `i + 2` be
regular, and let `X` be an eigenvector of the Jucys–Murphy elements `L_j`, `j > i`, on which
`L_i` acts by the quantum integer of the content of the entry `i + 2` of `S`. Then the element
of `S` kills `X`. -/
theorem map_stdElt_mul_eq_zero_of_swap : ∀ (m : ℕ) (S : Std m) (i : ℕ) (h : i + 1 < m)
    (hd : 2 ≤ |S.content ⟨i + 1, h⟩ - S.content ⟨i, Nat.lt_of_succ_lt h⟩|),
    IsRegular t n (S.swap ⟨i, Nat.lt_of_succ_lt h⟩ h hd) →
    ∀ (φ : HeckeAlgebraB R ((t : R) - 1) t m →ₐ[R] B) (X : B),
      (∀ j : ℕ, i < j → j < m → ∃ β : R, φ (jm t m j) * X = β • X) →
      φ (jm t m i) * X = qnum t (S.content ⟨i + 1, h⟩) • X →
      φ (stdElt t n m S) * X = 0
  | 0, _, _, h, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | m + 1, S, i, h, hd, hS', φ, X, hX, hi => by
    obtain ⟨β, hβ⟩ := hX m (by omega) (Nat.lt_succ_self m)
    have h1 : φ (lagElt t n S.trunc.shape (S.content (Fin.last m)) m) * X =
        (lagPoly t n S.trunc.shape (S.content (Fin.last m))).eval β • X := by
      unfold lagElt
      rw [← aeval_algHom_apply, aeval_mul_of_mul_eq_smul hβ]
    rw [stdElt_succ, map_mul, mul_assoc, h1, mul_smul_comm]
    suffices hz : φ (incl ((t : R) - 1) (t : R) (Nat.le_succ m) (stdElt t n m S.trunc)) * X = 0 by
      rw [hz, smul_zero]
    by_cases h2 : i + 1 < m
    · have e := Std.trunc_swap S ⟨i, Nat.lt_of_succ_lt h2⟩ h2 hd hd
      refine map_stdElt_mul_eq_zero_of_swap m S.trunc i h2 hd (e ▸ hS'.1)
        (φ.comp (incl ((t : R) - 1) (t : R) (Nat.le_succ m))) X (fun j hj1 hj2 => ?_) ?_
      · obtain ⟨β', hβ'⟩ := hX j hj1 (Nat.lt_succ_of_lt hj2)
        exact ⟨β', by rw [AlgHom.comp_apply, incl_jm_of_lt t hj2]; exact hβ'⟩
      · rw [AlgHom.comp_apply, incl_jm_of_lt t (Nat.lt_of_succ_lt h2)]
        exact hi
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨i, by omega⟩
      have hik : i = k := by omega
      subst hik
      have hmem := content_mem_erase_of_swap t n S h hd hS'
      have h5 : φ (incl ((t : R) - 1) (t : R) (Nat.le_succ (i + 1))
          (lagElt t n S.trunc.trunc.shape (S.trunc.content (Fin.last i)) i)) * X = 0 := by
        unfold lagElt
        rw [← aeval_algHom_apply, ← aeval_algHom_apply, incl_jm_of_lt t (Nat.lt_succ_self i),
          aeval_mul_of_mul_eq_smul hi, eval_lagPoly_of_mem t n _ _ hmem, zero_smul]
      rw [stdElt_succ, map_mul, map_mul, mul_assoc, h5, mul_zero]

end Eval
section Swap

variable (t : Rˣ) (n : ℕ) {B : Type*} [Ring B] [Algebra R B]

/-- **The swap identity for path elements.** Let `φ` be a homomorphism from the Hecke algebra
on `m` strands to an algebra, `S` a regular tableau such that the image `p` of its element is
an idempotent on which the Jucys–Murphy elements act by the quantum integers of the contents
of `S`, and let the tableau `S'` obtained from `S` by exchanging the entries `i + 1` and `i + 2`
be regular, with image `p'` of its element. Then `p T_i p' T_i p = (t + α (t - 1 - α)) p`, for
every `α` with `α ([c'] - [c]) = 1 + (t - 1) [c']`, where `c` and `c'` are the contents of the
entries `i + 1` and `i + 2` of `S`. -/
theorem map_stdElt_swap {m : ℕ} (S : Std m) (i : ℕ) (h : i + 1 < m)
    (hd : 2 ≤ |S.content ⟨i + 1, h⟩ - S.content ⟨i, Nat.lt_of_succ_lt h⟩|)
    (hS : IsRegular t n S) (hS' : IsRegular t n (S.swap ⟨i, Nat.lt_of_succ_lt h⟩ h hd))
    (φ : HeckeAlgebraB R ((t : R) - 1) t m →ₐ[R] B)
    (hE : ∀ (j : ℕ) (hj : j < m), φ (jm t m j) * φ (stdElt t n m S) =
      qnum t (S.content ⟨j, hj⟩) • φ (stdElt t n m S))
    (hI : φ (stdElt t n m S) * φ (stdElt t n m S) = φ (stdElt t n m S))
    (α : R)
    (hα : α * (qnum t (S.content ⟨i + 1, h⟩) - qnum t (S.content ⟨i, Nat.lt_of_succ_lt h⟩)) =
      1 + ((t : R) - 1) * qnum t (S.content ⟨i + 1, h⟩)) :
    φ (stdElt t n m S) * φ (T ((t : R) - 1) (t : R) ⟨i, Nat.lt_sub_of_add_lt h⟩) *
        φ (stdElt t n m (S.swap ⟨i, Nat.lt_of_succ_lt h⟩ h hd)) *
        φ (T ((t : R) - 1) (t : R) ⟨i, Nat.lt_sub_of_add_lt h⟩) * φ (stdElt t n m S) =
      ((t : R) + α * ((t : R) - 1 - α)) • φ (stdElt t n m S) := by
  have hi : i < m - 1 := Nat.lt_sub_of_add_lt h
  have him : i < m := Nat.lt_of_succ_lt h
  obtain ⟨p, hp⟩ : ∃ p, p = φ (stdElt t n m S) := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p', p' = φ (stdElt t n m (S.swap ⟨i, him⟩ h hd)) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = φ (T ((t : R) - 1) (t : R) ⟨i, hi⟩) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = qnum t (S.content ⟨i, him⟩) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = qnum t (S.content ⟨i + 1, h⟩) := ⟨_, rfl⟩
  rw [← hp, ← hp', ← hA]
  rw [← hp] at hE hI
  rw [← ha, ← hb] at hα
  have hEa : φ (jm t m i) * p = a • p := by rw [ha]; exact hE i him
  have hEb : φ (jm t m (i + 1)) * p = b • p := by rw [hb]; exact hE (i + 1) h
  -- the relations in the target algebra
  have hAA : A * A = ((t : R) - 1) • A + (t : R) • (1 : B) := by
    rw [hA, ← map_mul, T_mul_self_smul, map_add, map_smul, map_smul, map_one]
  have h1 : φ (jm t m (i + 1)) * A =
      ((t : R) - 1) • φ (jm t m (i + 1)) + (A * φ (jm t m i) + 1) := by
    rw [hA, ← map_mul, jm_succ_mul_T t hi, map_add, map_smul, map_add, map_mul, map_one]
  have h2 : A * φ (jm t m (i + 1)) =
      ((t : R) - 1) • φ (jm t m (i + 1)) + (φ (jm t m i) * A + 1) := by
    rw [hA, ← map_mul, T_mul_jm_succ t hi, map_add, map_smul, map_add, map_mul, map_one]
  -- the eigenvector of the swapped contents
  obtain ⟨U, hU⟩ : ∃ U, U = A * p - α • p := ⟨_, rfl⟩
  have hAp : A * p = U + α • p := by rw [hU]; abel
  have hUi : φ (jm t m i) * U = b • U := by
    have e1 : φ (jm t m i) * A * p = b • (A * p) - (((t : R) - 1) * b + 1) • p := by
      have e2 : φ (jm t m i) * A =
          A * φ (jm t m (i + 1)) - ((t : R) - 1) • φ (jm t m (i + 1)) - 1 := by
        rw [h2]
        abel
      rw [e2, sub_mul, sub_mul, mul_assoc, hEb, smul_mul_assoc, hEb, one_mul, mul_smul_comm]
      module
    rw [hU, mul_sub, ← mul_assoc, e1, mul_smul_comm, hEa]
    linear_combination (norm := module) hα • p
  have hUi1 : φ (jm t m (i + 1)) * U = a • U := by
    have e1 : φ (jm t m (i + 1)) * A * p = a • (A * p) + (((t : R) - 1) * b + 1) • p := by
      rw [h1, add_mul, add_mul, smul_mul_assoc, hEb, mul_assoc, hEa, one_mul, mul_smul_comm]
      module
    rw [hU, mul_sub, ← mul_assoc, e1, mul_smul_comm, hEb]
    linear_combination (norm := module) (-hα) • p
  have hUj : ∀ (j : ℕ) (hj : j < m), j ≠ i → j ≠ i + 1 →
      φ (jm t m j) * U = qnum t (S.content ⟨j, hj⟩) • U := by
    intro j hj hji hji1
    have hc : Commute A (φ (jm t m j)) := by
      rw [hA]
      rcases Nat.lt_or_ge j i with h3 | h3
      · exact (commute_T_jm_of_lt t ⟨i, hi⟩ h3).map φ
      · exact (commute_T_jm_of_ge t ⟨i, hi⟩ (j := j) (by simp only; omega)).map φ
    rw [hU, mul_sub, ← mul_assoc, ← hc.eq, mul_assoc, hE j hj, mul_smul_comm, mul_smul_comm,
      hE j hj, smul_sub, smul_comm α]
  -- the swapped element fixes it, the element of `S` kills it
  have hp'U : p' * U = U := by
    rw [hp']
    refine map_stdElt_mul_of_eigen t n m _ hS' φ U fun j hj => ?_
    rw [Std.swap_content]
    by_cases hji : j = i
    · subst hji
      rw [Equiv.swap_apply_left, hUi, hb]
    · by_cases hji1 : j = i + 1
      · subst hji1
        rw [Equiv.swap_apply_right, hUi1, ha]
      · rw [Equiv.swap_apply_of_ne_of_ne (fun e => hji (congrArg Fin.val e))
          (fun e => hji1 (congrArg Fin.val e))]
        exact hUj j hj hji hji1
  have hpU : p * U = 0 := by
    rw [hp]
    refine map_stdElt_mul_eq_zero_of_swap t n m S i h hd hS' φ U (fun j hj1 hj2 => ?_)
      (by rw [hUi, hb])
    by_cases hji1 : j = i + 1
    · subst hji1
      exact ⟨a, hUi1⟩
    · exact ⟨_, hUj j hj2 (by omega) hji1⟩
  have hp'p : p' * p = 0 := by
    have hd' : 2 ≤ |(S.swap ⟨i, him⟩ h hd).content ⟨i + 1, h⟩ -
        (S.swap ⟨i, him⟩ h hd).content ⟨i, him⟩| := by
      rw [Std.swap_content, Std.swap_content, Equiv.swap_apply_right, Equiv.swap_apply_left,
        abs_sub_comm]
      exact hd
    rw [hp', hp]
    refine map_stdElt_mul_eq_zero_of_swap t n m (S.swap ⟨i, him⟩ h hd) i h hd'
      (by rw [Std.swap_swap]; exact hS) φ _ (fun j _ hj2 => ⟨_, hp ▸ hE j hj2⟩) ?_
    rw [Std.swap_content, Equiv.swap_apply_right]
    exact hp ▸ hE i him
  -- the computation
  have e1 : p' * A * p = U := by
    rw [mul_assoc, hAp, mul_add, hp'U, mul_smul_comm, hp'p, smul_zero, add_zero]
  have e2 : p * A * p = α • p := by
    rw [mul_assoc, hAp, mul_add, hpU, mul_smul_comm, hI, zero_add]
  have e3 : p * A * U = ((t : R) + α * ((t : R) - 1 - α)) • p := by
    have e4 : p * A * (A * p) = ((t : R) - 1) • (p * A * p) + (t : R) • p := by
      rw [mul_assoc p A, ← mul_assoc A A, hAA, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul,
        mul_add, mul_smul_comm, mul_smul_comm, hI, mul_assoc]
    rw [hU, mul_sub, e4, mul_smul_comm, e2]
    module
  calc p * A * p' * A * p = p * A * (p' * A * p) := by simp only [mul_assoc]
    _ = ((t : R) + α * ((t : R) - 1 - α)) • p := by rw [e1, e3]

end Swap

section Factor

variable {k : Type*} [Field k] (t : kˣ)

/-- The factor of the swap in quantum integers: if `[d] ≠ 0` and `α = t ^ d / [d]`, then
`t + α (t - 1 - α) = t [d - 1] [d + 1] / [d] ^ 2`. -/
theorem swap_factor_eq {d : ℤ} (hd : qnum t d ≠ 0) :
    (t : k) + zp t d / qnum t d * ((t : k) - 1 - zp t d / qnum t d) =
      (t : k) * qnum t (d - 1) * qnum t (d + 1) / qnum t d ^ 2 := by
  have h1 : qnum t (d + 1) = qnum t d + zp t d := qnum_add_one t d
  have h2 : qnum t d = qnum t (d - 1) + zp t (d - 1) := by
    have := qnum_add_one t (d - 1)
    rwa [sub_add_cancel] at this
  have h3 : zp t d = zp t (d - 1) * (t : k) := by
    have := zp_add t (d - 1) 1
    rwa [sub_add_cancel, zp_one] at this
  rw [h1]
  field_simp
  linear_combination (t : k) * (qnum t d + zp t d) * h2 - (qnum t d + zp t d) * h3

end Factor

end ContentRep

end HeckeAlgebraB
