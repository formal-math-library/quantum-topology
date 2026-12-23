/-
The alternant series of type A and its quotients.
-/
import Canon.Lemmas.LieSuper.SlTrace.Vandermonde
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The series of the characters of `sl_n` on diagonal matrices

For weights `μ` in the coordinates `Fin n` the alternant `∑ sgn σ exp (s ∑ μ (σ i) x i)` is
`s ^ N` times the Vandermonde product times a series with symmetric coefficients, the orbit series.
At `μ = ρ` this series has constant term one; dividing by it gives the trace series, whose value
at `λ + ρ` is the character of highest weight `λ`.

## Main definitions and results

* `SlTrace.alternantSeries`, `SlTrace.orbitSeries`, `SlTrace.rhoVector`,
  `SlTrace.denominatorSeries`, `SlTrace.traceSeries`
* `SlTrace.constantCoeff_denominatorSeries`
* `SlTrace.map_eval_traceSeries_eq`: the value from Weyl's formula.
-/

noncomputable section

open Finset MvPolynomial

namespace SlTrace

variable (n : ℕ)

/-- The pairing of a permuted weight with the diagonal variables. -/
def pairingForm (σ : Equiv.Perm (Fin n)) : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℂ) :=
  ∑ i, C (X (σ i)) * X i

/-- The alternating sum of the exponentials of the permuted weights. -/
def alternantSeries : PowerSeries (MvPolynomial (Fin n) (MvPolynomial (Fin n) ℂ)) :=
  ∑ σ : Equiv.Perm (Fin n),
    ((Equiv.Perm.sign σ : ℤ) : PowerSeries (MvPolynomial (Fin n) (MvPolynomial (Fin n) ℂ))) *
      PowerSeries.rescale (pairingForm n σ) (PowerSeries.exp _)

theorem coeff_alternantSeries (k : ℕ) :
    PowerSeries.coeff k (alternantSeries n) = ∑ σ : Equiv.Perm (Fin n),
      C (C ((Equiv.Perm.sign σ : ℤ) * (k.factorial : ℂ)⁻¹)) * pairingForm n σ ^ k := by
  rw [alternantSeries, map_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [← map_intCast (PowerSeries.C (R := MvPolynomial (Fin n) (MvPolynomial (Fin n) ℂ))),
    PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    IsScalarTower.algebraMap_apply ℚ ℂ (MvPolynomial (Fin n) (MvPolynomial (Fin n) ℂ))]
  simp only [one_div, map_inv₀, map_natCast, MvPolynomial.algebraMap_apply,
    Algebra.algebraMap_self, map_mul, map_intCast]
  ring

/-- The coefficients of the alternant are homogeneous. -/
theorem isHomogeneous_coeff_alternantSeries (k : ℕ) :
    (PowerSeries.coeff k (alternantSeries n)).IsHomogeneous k := by
  rw [coeff_alternantSeries]
  refine IsHomogeneous.sum _ _ _ fun σ _ => IsHomogeneous.C_mul ?_ _
  have h : (pairingForm n σ).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X _ i).C_mul _
  simpa using h.pow k

/-- A permutation of the diagonal variables multiplies the coefficients by its sign. -/
theorem rename_coeff_alternantSeries (τ : Equiv.Perm (Fin n)) (k : ℕ) :
    rename τ (PowerSeries.coeff k (alternantSeries n)) =
      C (C ((Equiv.Perm.sign τ : ℤ) : ℂ)) * PowerSeries.coeff k (alternantSeries n) := by
  rw [coeff_alternantSeries, map_sum, mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun σ => ?_
  have hf : rename τ (pairingForm n σ) = pairingForm n (σ * τ⁻¹) := by
    simp only [pairingForm, map_sum, map_mul, rename_C, rename_X]
    exact Fintype.sum_equiv τ _ _ fun i => by simp
  rw [Equiv.coe_mulRight, map_mul, map_pow, hf, rename_C, ← mul_assoc, ← map_mul, ← map_mul]
  congr 3
  simp only [map_mul, Units.val_mul, Int.cast_mul, Equiv.Perm.sign_inv]
  rw [← mul_assoc, mul_left_comm ((Equiv.Perm.sign τ : ℤ) : ℂ), ← Int.cast_mul (Equiv.Perm.sign τ : ℤ),
    ← Units.val_mul, Int.units_mul_self]
  simp

/-- The Vandermonde product changes by the sign. -/
theorem rename_vandermondeProd {K : Type*} [CommRing K] (τ : Equiv.Perm (Fin n)) :
    rename τ (vandermondeProd n K) = C ((Equiv.Perm.sign τ : ℤ) : K) * vandermondeProd n K := by
  rw [vandermondeProd_eq_prod_Ioi, ← Matrix.det_vandermonde, AlgHom.map_det,
    map_intCast (C : K →+* MvPolynomial (Fin n) K), ← Matrix.det_permute]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp [Matrix.vandermonde_apply]

/-- The number of positive roots. -/
abbrev numPositiveRoots : ℕ := (orderedPairs n).card

theorem rename_swap_coeff_alternantSeries {i j : Fin n} (h : i ≠ j) (k : ℕ) :
    rename (Equiv.swap i j) (PowerSeries.coeff k (alternantSeries n)) =
      -PowerSeries.coeff k (alternantSeries n) := by
  rw [rename_coeff_alternantSeries, Equiv.Perm.sign_swap h, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one]
  simp only [map_neg, map_one]
  ring

/-- The alternant is divisible by the Vandermonde product and starts in degree `N`. -/
theorem exists_alternantSeries_eq :
    ∃ Q : PowerSeries (MvPolynomial (Fin n) (MvPolynomial (Fin n) ℂ)),
      alternantSeries n =
        PowerSeries.X ^ numPositiveRoots n * (PowerSeries.C (vandermondeProd n _) * Q) := by
  choose q hq using fun l => vandermondeProd_dvd (p := PowerSeries.coeff (l + numPositiveRoots n)
    (alternantSeries n)) fun i j h => rename_swap_coeff_alternantSeries n h _
  refine ⟨PowerSeries.mk q, PowerSeries.ext fun k => ?_⟩
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, ← hq, Nat.sub_add_cancel h]
  · exact eq_zero_of_antisymmetric_of_degree_lt
      (fun i j hij => rename_swap_coeff_alternantSeries n hij _)
      (isHomogeneous_coeff_alternantSeries n k) (not_le.1 h)

/-- The orbit series: the alternant over `s ^ N` times the Vandermonde product. -/
def orbitSeries : PowerSeries (MvPolynomial (Fin n) (MvPolynomial (Fin n) ℂ)) :=
  (exists_alternantSeries_eq n).choose

theorem alternantSeries_eq :
    alternantSeries n =
      PowerSeries.X ^ numPositiveRoots n *
        (PowerSeries.C (vandermondeProd n _) * orbitSeries n) :=
  (exists_alternantSeries_eq n).choose_spec

theorem vandermondeProd_mul_coeff_orbitSeries (l : ℕ) :
    vandermondeProd n _ * PowerSeries.coeff l (orbitSeries n) =
      PowerSeries.coeff (l + numPositiveRoots n) (alternantSeries n) := by
  rw [alternantSeries_eq, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_C_mul]

/-- The coefficients of the orbit series are symmetric. -/
theorem isSymmetric_coeff_orbitSeries (l : ℕ) :
    (PowerSeries.coeff l (orbitSeries n)).IsSymmetric := fun τ => by
  have h := congrArg (rename τ) (vandermondeProd_mul_coeff_orbitSeries n l)
  rw [map_mul, rename_vandermondeProd, rename_coeff_alternantSeries,
    ← vandermondeProd_mul_coeff_orbitSeries, map_intCast (C : ℂ →+* MvPolynomial (Fin n) ℂ),
    mul_assoc] at h
  refine mul_left_cancel₀ vandermondeProd_ne_zero (mul_left_cancel₀ ?_ h)
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with e | e <;> simp [e]

/-- The Weyl vector in the coordinates `Fin n`. -/
def rhoVector (i : Fin n) : ℂ :=
  (i : ℕ) - ((n : ℂ) - 1) / 2

/-- The orbit series at the Weyl vector. -/
def denominatorSeries : PowerSeries (MvPolynomial (Fin n) ℂ) :=
  PowerSeries.map (MvPolynomial.map (eval (rhoVector n))) (orbitSeries n)

/-- The orbit series at the Weyl vector starts with one. -/
theorem constantCoeff_denominatorSeries :
    PowerSeries.constantCoeff (denominatorSeries n) = 1 := by
  set φ : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℂ) →+* MvPolynomial (Fin n) ℂ :=
    MvPolynomial.map (eval (rhoVector n)) with hφ
  set v : Fin n → PowerSeries (MvPolynomial (Fin n) ℂ) :=
    fun i => PowerSeries.rescale (X i) (PowerSeries.exp _) with hv
  set e : PowerSeries (MvPolynomial (Fin n) ℂ) :=
    PowerSeries.rescale (∑ i, C (-(((n : ℂ) - 1) / 2)) * X i) (PowerSeries.exp _)
  have hexp : ∀ (a : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℂ)),
      PowerSeries.map φ (PowerSeries.rescale a (PowerSeries.exp _)) =
        PowerSeries.rescale (φ a) (PowerSeries.exp _) := fun a => by
    rw [← PowerSeries.rescale_map, PowerSeries.map_exp]
  have hmap : PowerSeries.map φ (alternantSeries n) = e * Matrix.det (Matrix.vandermonde v) := by
    rw [alternantSeries, map_sum, ← Matrix.det_transpose, Matrix.det_apply', mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [map_mul, map_intCast, hexp, mul_left_comm]
    congr 1
    have hprod : ∀ (s : Finset (Fin n)) (f : Fin n → MvPolynomial (Fin n) ℂ),
        PowerSeries.rescale (∑ i ∈ s, f i) (PowerSeries.exp _) =
          ∏ i ∈ s, PowerSeries.rescale (f i) (PowerSeries.exp (MvPolynomial (Fin n) ℂ)) := by
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [sum_insert ha, prod_insert ha, ← ih, PowerSeries.exp_mul_exp_eq_exp_add]
    simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, hv, ← map_pow,
      PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.rescale_rescale, e, ← hprod]
    rw [PowerSeries.exp_mul_exp_eq_exp_add, ← sum_add_distrib]
    refine congrArg (fun a => PowerSeries.rescale a _) ?_
    simp only [pairingForm, map_sum, map_mul, hφ, map_C, map_X, eval_X]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rhoVector, map_sub, map_natCast, map_neg]
    ring
  have hX : ∀ p : Fin n × Fin n, ∃ W, v p.2 - v p.1 = PowerSeries.X * W ∧
      PowerSeries.constantCoeff W = X p.2 - X p.1 := fun p => by
    obtain ⟨W, hW⟩ := PowerSeries.X_dvd_iff.2 (show PowerSeries.constantCoeff (v p.2 - v p.1) = 0 by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, hv]
      simp [PowerSeries.coeff_rescale, -PowerSeries.coeff_zero_eq_constantCoeff])
    refine ⟨W, hW, ?_⟩
    have h := congrArg (PowerSeries.coeff 1) hW
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
    rw [← h]
    simp [hv, PowerSeries.coeff_rescale]
  choose W hW hW0 using hX
  have hdet : Matrix.det (Matrix.vandermonde v) =
      PowerSeries.X ^ numPositiveRoots n * ∏ p ∈ orderedPairs n, W p := by
    rw [Matrix.det_vandermonde, ← prod_const, ← prod_mul_distrib,
      ← prod_congr rfl fun p _ => hW p, orderedPairs, Finset.prod_filter, Fintype.prod_prod_type]
    refine prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_filter]
    exact prod_congr (by ext j; simp) fun _ _ => rfl
  rw [alternantSeries_eq, map_mul, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C, hdet,
    mul_left_comm e] at hmap
  have h := congrArg PowerSeries.constantCoeff
    (mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) hmap)
  have hV : φ (vandermondeProd n (MvPolynomial (Fin n) ℂ)) = vandermondeProd n ℂ := by
    simp [vandermondeProd, hφ]
  have he : PowerSeries.constantCoeff e = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [e, PowerSeries.coeff_rescale, -PowerSeries.coeff_zero_eq_constantCoeff]
  rw [map_mul, map_mul, map_prod, PowerSeries.constantCoeff_C, hV, he, one_mul,
    prod_congr rfl fun p _ => hW0 p] at h
  exact mul_left_cancel₀ vandermondeProd_ne_zero (h.trans (mul_one _).symm)

/-- The orbit series at the Weyl vector as a series with constant coefficients. -/
abbrev denominatorLift : PowerSeries (MvPolynomial (Fin n) (MvPolynomial (Fin n) ℂ)) :=
  PowerSeries.map (MvPolynomial.map C) (denominatorSeries n)

/-- The trace series: the orbit series over its value at the Weyl vector. -/
def traceSeries : PowerSeries (MvPolynomial (Fin n) (MvPolynomial (Fin n) ℂ)) :=
  orbitSeries n * PowerSeries.invOfUnit (denominatorLift n) 1

theorem denominatorLift_mul_traceSeries :
    denominatorLift n * traceSeries n = orbitSeries n := by
  rw [traceSeries, mul_left_comm, PowerSeries.mul_invOfUnit, mul_one]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_denominatorSeries, map_one,
    Units.val_one]

/-- The coefficients of the trace series are symmetric. -/
theorem isSymmetric_coeff_traceSeries (l : ℕ) :
    (PowerSeries.coeff l (traceSeries n)).IsSymmetric := fun τ => by
  set B := MvPolynomial (Fin n) (MvPolynomial (Fin n) ℂ)
  set ψ : B →+* B := (rename (R := MvPolynomial (Fin n) ℂ) τ).toRingHom
  have hsym : PowerSeries.map ψ (orbitSeries n) = orbitSeries n := PowerSeries.ext fun k => by
    rw [PowerSeries.coeff_map]
    exact isSymmetric_coeff_orbitSeries n k τ
  have hden : PowerSeries.map ψ (denominatorLift n) = denominatorLift n :=
    PowerSeries.ext fun k => by
      simp only [denominatorLift, denominatorSeries, PowerSeries.coeff_map]
      change rename τ _ = _
      rw [← map_rename, ← map_rename, isSymmetric_coeff_orbitSeries n k τ]
  have h := congrArg (PowerSeries.map ψ) (denominatorLift_mul_traceSeries n)
  rw [map_mul, hsym, hden] at h
  have hne : denominatorLift n ≠ 0 := fun h0 => by
    have h1 := congrArg PowerSeries.constantCoeff h0
    rw [map_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_denominatorSeries, map_one] at h1
    exact one_ne_zero h1
  have h2 := congrArg (PowerSeries.coeff l)
    (mul_left_cancel₀ hne (h.trans (denominatorLift_mul_traceSeries n).symm))
  rw [PowerSeries.coeff_map] at h2
  exact h2

/-- **Weyl's formula:** if the alternant at `μ` is the one at `ρ` times a series, the trace series
at `μ` is that series. -/
theorem map_eval_traceSeries_eq (μ : Fin n → ℂ) (S : PowerSeries (MvPolynomial (Fin n) ℂ))
    (h : PowerSeries.map (MvPolynomial.map (eval μ)) (alternantSeries n) =
      PowerSeries.map (MvPolynomial.map (eval (rhoVector n))) (alternantSeries n) * S) :
    PowerSeries.map (MvPolynomial.map (eval μ)) (traceSeries n) = S := by
  have hV : ∀ ν : Fin n → ℂ,
      MvPolynomial.map (eval ν) (vandermondeProd n (MvPolynomial (Fin n) ℂ)) = vandermondeProd n ℂ :=
    fun ν => by simp [vandermondeProd]
  simp only [alternantSeries_eq, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C, hV,
    mul_assoc] at h
  have h1 := mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) h
  have h2 := mul_left_cancel₀ (fun h0 : PowerSeries.C (vandermondeProd n ℂ) = 0 =>
    vandermondeProd_ne_zero ((map_eq_zero_iff _ PowerSeries.C_injective).1 h0)) h1
  have h3 := congrArg (PowerSeries.map (MvPolynomial.map (eval μ)))
    (denominatorLift_mul_traceSeries n)
  have hden : PowerSeries.map (MvPolynomial.map (eval μ)) (denominatorLift n) =
      denominatorSeries n := PowerSeries.ext fun k => by
    simp only [denominatorLift, PowerSeries.coeff_map, MvPolynomial.map_map]
    rw [show (eval μ).comp (C : ℂ →+* MvPolynomial (Fin n) ℂ) = RingHom.id ℂ from
      RingHom.ext fun r => eval_C r, MvPolynomial.map_id]
  rw [map_mul, hden, h2] at h3
  refine mul_left_cancel₀ (fun h0 => ?_) h3
  have h4 := constantCoeff_denominatorSeries n
  rw [h0, map_zero] at h4
  exact zero_ne_one h4

end SlTrace

end
