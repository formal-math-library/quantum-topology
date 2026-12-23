/-
Traces of powers in the representation of `sl_2` of each dimension.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Traces of powers in the representations of `sl_2`

On polynomials of degree at most `N = n - 1`, in the basis of powers of `X`, the elements `H`,
`E`, `F` act as `N - 2 X d`, `d` and `N X - X ^ 2 d`, `d` the derivative. An element
`a H + b E + c F` has the trace of its `k`-th power equal to the sum of `((N - 2 i) s) ^ k`, where
`s` is a square root of `a ^ 2 + b c`.

## Main definitions and results

* `SlTwoTrace.rep n a b c`: the matrix of `a H + b E + c F`.
* `SlTwoTrace.trace_rep_pow_eq_powerSum`
-/

noncomputable section

open Finset Polynomial

namespace SlTwoTrace

variable {R S : Type*} [CommRing R] [CommRing S] (n : ℕ)

/-- The weight of the `i`-th basis vector. -/
def weight (i : Fin n) : ℤ :=
  (n : ℤ) - 1 - 2 * (i : ℕ)

/-- The matrix of `a H + b E + c F` in dimension `n`. -/
def rep (a b c : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n =>
    if i = j then (weight n i : R) * a
    else if (j : ℕ) = i + 1 then ((j : ℕ) : R) * b
    else if (i : ℕ) = j + 1 then (((n : ℤ) - 1 - (j : ℕ) : ℤ) : R) * c
    else 0

/-- Ring homomorphisms carry the matrices to each other. -/
theorem map_rep (φ : R →+* S) (a b c : R) :
    (rep n a b c).map φ = rep n (φ a) (φ b) (φ c) := by
  ext i j
  simp only [rep, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- The action of `a H + b E + c F` on polynomials. -/
def action (a b c : ℂ) (p : ℂ[X]) : ℂ[X] :=
  C b * derivative p - C (2 * a) * (X * derivative p) - C c * (X * (X * derivative p)) +
    C (((n : ℂ) - 1) * a) * p + C (((n : ℂ) - 1) * c) * (X * p)

/-- The matrix gives the action on the coefficients of polynomials of degree below `n`. -/
theorem rep_mulVec_coeff (a b c : ℂ) {p : ℂ[X]} (hp : ∀ j, n ≤ j → p.coeff j = 0) (i : Fin n) :
    (rep n a b c).mulVec (fun j : Fin n => p.coeff j) i = (action n a b c p).coeff i := by
  obtain ⟨i, hi⟩ := i
  simp only [Matrix.mulVec, dotProduct, rep, Matrix.of_apply]
  rw [Finset.sum_congr rfl (g := fun j : Fin n =>
      (if (j : ℕ) = i then ((n : ℂ) - 1 - 2 * i) * a * p.coeff j else 0) +
      (if (j : ℕ) = i + 1 then (j : ℕ) * b * p.coeff j else 0) +
      (if (j : ℕ) + 1 = i then ((n : ℂ) - 1 - (j : ℕ)) * c * p.coeff j else 0)) fun j _ => ?_]
  swap
  · rcases j with ⟨j, hj⟩
    simp only [Fin.mk.injEq, weight]
    push_cast
    split_ifs <;> first | omega | ring1
  rw [sum_add_distrib, sum_add_distrib]
  have h1 : ∀ (m : ℕ) (f : ℕ → ℂ), (n ≤ m → f m = 0) →
      (∑ j : Fin n, if (j : ℕ) = m then f j else 0) = f m := by
    intro m f hf
    rw [Fin.sum_univ_eq_sum_range (fun j => if j = m then f j else 0), sum_ite_eq']
    split_ifs with h
    · rfl
    · exact (hf (by simpa using h)).symm
  rw [h1 i (fun j => ((n : ℂ) - 1 - 2 * i) * a * p.coeff j) (fun h => by omega),
    h1 (i + 1) (fun j => (j : ℕ) * b * p.coeff j) (fun h => by simp [hp _ h])]
  rcases i with _ | i
  · simp [action, coeff_derivative]
    ring
  · simp only [Nat.add_right_cancel_iff]
    rw [h1 i (fun j => ((n : ℂ) - 1 - (j : ℕ)) * c * p.coeff j) (fun h => by omega)]
    rcases i with _ | i <;>
      simp only [action, coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_X_mul_zero,
        coeff_derivative] <;> push_cast <;> ring

/-- The eigenvector of the `i`-th weight. -/
def eigenPoly (r₁ r₂ : ℂ) (i : Fin n) : ℂ[X] :=
  (X - C r₁) ^ (i : ℕ) * (X - C r₂) ^ (n - 1 - i)

/-- The derivative of a power of a linear factor, times that factor. -/
theorem mul_derivative_pow_sub_C (r : ℂ) (m : ℕ) :
    (X - C r) * derivative ((X - C r) ^ m) = C (m : ℂ) * (X - C r) ^ m := by
  rcases m with _ | m
  · simp
  · rw [derivative_pow, Nat.add_sub_cancel, derivative_X_sub_C, pow_succ]
    ring

/-- Products of powers of the two factors whose roots are fixed are eigenvectors. -/
theorem action_eigenPoly {a b c s r₁ r₂ : ℂ} (h₁ : c * r₁ = s - a) (h₂ : c * r₂ = -a - s)
    (hb : c * r₁ * r₂ = -b) (i : Fin n) :
    action n a b c (eigenPoly n r₁ r₂ i) = C ((weight n i : ℂ) * s) * eigenPoly n r₁ r₂ i := by
  have hq : C b - C (2 * a) * X - C c * (X * X) = -C c * ((X - C r₁) * (X - C r₂)) := by
    rw [show b = -(c * r₁ * r₂) by rw [hb, neg_neg],
      show (2 : ℂ) * a = -(c * r₁) - c * r₂ by rw [h₁, h₂]; ring]
    simp only [map_neg, map_sub, map_mul]
    ring
  have hd : (X - C r₁) * ((X - C r₂) * derivative (eigenPoly n r₁ r₂ i)) =
      (C ((i : ℕ) : ℂ) * (X - C r₂) + C ((n - 1 - i : ℕ) : ℂ) * (X - C r₁)) *
        eigenPoly n r₁ r₂ i := by
    simp only [eigenPoly, derivative_mul]
    linear_combination
      ((X - C r₂) * (X - C r₂) ^ (n - 1 - i)) * mul_derivative_pow_sub_C r₁ i +
      ((X - C r₁) * (X - C r₁) ^ (i : ℕ)) * mul_derivative_pow_sub_C r₂ (n - 1 - i)
  have hw : C ((weight n i : ℂ) * s) =
      -C c * (C ((i : ℕ) : ℂ) * (X - C r₂) + C ((n - 1 - i : ℕ) : ℂ) * (X - C r₁)) +
        C (((n : ℂ) - 1) * a) + C (((n : ℂ) - 1) * c) * X := by
    have hi : ((n - 1 - i : ℕ) : ℂ) = (n : ℂ) - 1 - (i : ℕ) := by
      rw [Nat.cast_sub (by have := i.2; omega), Nat.cast_sub (by have := i.2; omega), Nat.cast_one]
    have e : (weight n i : ℂ) * s =
        c * r₂ * (i : ℕ) + c * r₁ * ((n : ℂ) - 1 - (i : ℕ)) + ((n : ℂ) - 1) * a := by
      simp only [weight]
      rw [h₁, h₂]
      push_cast
      ring
    rw [e, hi]
    simp only [map_add, map_sub, map_mul, map_one]
    ring
  rw [hw]
  simp only [action]
  linear_combination derivative (eigenPoly n r₁ r₂ i) * hq - C c * hd

/-- Away from `c = 0` and a double root the matrix has the weights times `s` as eigenvalues. -/
theorem trace_rep_pow_of_ne {a b c s : ℂ} (hs : s ^ 2 = a ^ 2 + b * c) (hc : c ≠ 0) (hs0 : s ≠ 0)
    (k : ℕ) : Matrix.trace (rep n a b c ^ k) = ∑ i : Fin n, ((weight n i : ℂ) * s) ^ k := by
  classical
  set r₁ := (s - a) / c
  set r₂ := (-a - s) / c
  have h₁ : c * r₁ = s - a := mul_div_cancel₀ _ hc
  have h₂ : c * r₂ = -a - s := mul_div_cancel₀ _ hc
  have hb : c * r₁ * r₂ = -b := mul_left_cancel₀ hc (by
    linear_combination (c * r₂) * h₁ + (s - a) * h₂ - hs)
  set v : Fin n → Fin n → ℂ := fun i j => (eigenPoly n r₁ r₂ i).coeff j
  set d : Fin n → ℂ := fun i => (weight n i : ℂ) * s
  have hdeg : ∀ i : Fin n, (eigenPoly n r₁ r₂ i).natDegree ≤ n - 1 := fun i =>
    natDegree_mul_le.trans (by
      rw [natDegree_pow, natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C]
      omega)
  have hv : ∀ i, (rep n a b c).mulVec (v i) = d i • v i := fun i => funext fun j => by
    rw [rep_mulVec_coeff n a b c (fun m hm =>
      coeff_eq_zero_of_natDegree_lt (by have := hdeg i; have := i.2; omega)) j,
      action_eigenPoly n h₁ h₂ hb, coeff_C_mul]
    rfl
  have hv0 : ∀ i, v i ≠ 0 := by
    intro i h
    have hm : (eigenPoly n r₁ r₂ i).Monic :=
      ((monic_X_sub_C r₁).pow _).mul ((monic_X_sub_C r₂).pow _)
    have := congrFun h ⟨(eigenPoly n r₁ r₂ i).natDegree, by
      have := hdeg i; have := i.2; omega⟩
    simp [v, hm.coeff_natDegree] at this
  have hd : Function.Injective d := fun i j h => by
    have h' : (weight n i : ℂ) = weight n j := mul_right_cancel₀ hs0 h
    have h'' : weight n i = weight n j := by exact_mod_cast h'
    simp only [weight] at h''
    exact Fin.ext (by omega)
  set P : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j i => v i j
  have hP : IsUnit P := Matrix.linearIndependent_cols_iff_isUnit.1 (by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' (rep n a b c)) d hd _
      fun i => ⟨Module.End.mem_eigenspace_iff.2 ?_, hv0 i⟩
    rw [Matrix.toLin'_apply]
    exact hv i)
  obtain ⟨P', hP'⟩ := hP
  have hcomm : rep n a b c * P = P * Matrix.diagonal d := by
    ext j i
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    have := congrFun (hv i) j
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    simpa [P, mul_comm] using this
  have hconj : rep n a b c = (P' : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d *
      ((P'⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) := by
    rw [hP', ← hcomm, ← hP', mul_assoc, Units.mul_inv, mul_one]
  rw [hconj, Units.conj_pow, Matrix.trace_units_conj, Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

/-- The sum of odd powers of the weights vanishes. -/
theorem sum_weight_pow_of_odd {k : ℕ} (hk : Odd k) :
    ∑ i : Fin n, (weight n i : ℂ) ^ k = 0 := by
  have h : ∀ i : Fin n, weight n i.rev = -weight n i := fun i => by
    simp only [weight, Fin.val_rev]
    have := i.2
    omega
  have e := Fintype.sum_equiv Fin.revPerm (fun i => (weight n i : ℂ) ^ k)
    (fun i => -(weight n i : ℂ) ^ k) fun i => by
      rw [Fin.revPerm_apply, h, Int.cast_neg, hk.neg_pow, neg_neg]
  rw [sum_neg_distrib] at e
  linear_combination e / 2

/-- The power sum of the weights times a power of `a ^ 2 + b c`. -/
def powerSum (k : ℕ) (a b c : R) : R :=
  (∑ i : Fin n, (weight n i : R) ^ k) * (a ^ 2 + b * c) ^ (k / 2)

/-- Ring homomorphisms carry the power sums to each other. -/
theorem map_powerSum (φ : R →+* S) (k : ℕ) (a b c : R) :
    φ (powerSum n k a b c) = powerSum n k (φ a) (φ b) (φ c) := by
  simp [powerSum]

/-- The weighted powers of a square root give the power sum. -/
theorem sum_weight_mul_pow {a b c s : ℂ} (hs : s ^ 2 = a ^ 2 + b * c) (k : ℕ) :
    ∑ i : Fin n, ((weight n i : ℂ) * s) ^ k = powerSum n k a b c := by
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | hk
  · rw [powerSum, ← hs, ← pow_mul, sum_mul, show 2 * (k / 2) = k by omega]
    simp [mul_pow]
  · rw [powerSum, sum_weight_pow_of_odd n hk, zero_mul, ← mul_zero (s ^ k),
      ← sum_weight_pow_of_odd n hk, mul_sum]
    simp [mul_pow, mul_comm]

/-- The trace of a power for every choice of the three numbers: an identity of polynomials. -/
theorem trace_rep_pow_eq_powerSum (k : ℕ) (a b c : ℂ) :
    Matrix.trace (rep n a b c ^ k) = powerSum n k a b c := by
  have heval : ∀ (A B D : ℂ[X]) (x : ℂ),
      (Matrix.trace (rep n A B D ^ k)).eval x =
        Matrix.trace (rep n (A.eval x) (B.eval x) (D.eval x) ^ k) ∧
      (powerSum n k A B D).eval x = powerSum n k (A.eval x) (B.eval x) (D.eval x) := fun A B D x =>
    ⟨by
      rw [← coe_evalRingHom, ← map_rep, ← RingHom.mapMatrix_apply, ← map_pow,
      RingHom.mapMatrix_apply]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, map_sum], by
      rw [← coe_evalRingHom, map_powerSum]⟩
  have hgen : ∀ a b c : ℂ, c ≠ 0 → Matrix.trace (rep n a b c ^ k) = powerSum n k a b c := by
    intro a b c hc
    have h : Matrix.trace (rep n (C a) X (C c) ^ k) = powerSum n k (C a) X (C c) := by
      refine eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (fun x hx => ?_)
        (Set.finite_singleton (-a ^ 2 / c)).infinite_compl)
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 2 + x * c) (n := 2) two_pos
      have hs0 : s ≠ 0 := by
        rintro rfl
        exact hx ((eq_div_iff hc).2 (by linear_combination -hs))
      simp only [Set.mem_ofPred_eq, (heval _ _ _ _).1, (heval _ _ _ _).2, eval_C, eval_X]
      rw [trace_rep_pow_of_ne n hs hc hs0, sum_weight_mul_pow n hs]
    have := congrArg (eval b) h
    simpa only [(heval _ _ _ _).1, (heval _ _ _ _).2, eval_C, eval_X] using this
  have h : Matrix.trace (rep n (C a) (C b) X ^ k) = powerSum n k (C a) (C b) X := by
    refine eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (fun x hx => ?_)
      (Set.finite_singleton (0 : ℂ)).infinite_compl)
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
    simp only [Set.mem_ofPred_eq, (heval _ _ _ _).1, (heval _ _ _ _).2, eval_C, eval_X]
    exact hgen a b x hx
  have := congrArg (eval c) h
  simpa only [(heval _ _ _ _).1, (heval _ _ _ _).2, eval_C, eval_X] using this

end SlTwoTrace

end
