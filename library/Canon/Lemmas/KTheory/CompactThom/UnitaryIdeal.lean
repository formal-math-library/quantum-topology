/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.JonesRep.UnitaryExp
import Canon.Lemmas.KTheory.CompactThom.UnitaryStates
import Canon.Lemmas.KTheory.FHT.CharacterInjective
import Canon.Lemmas.FurtherProofs.PushForward.CoherentStates.RepresentationRing
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# The symmetric powers generate the unit ideal of the representation ring

The generating series of the characters of the symmetric powers of the unitary group is inverse to
a polynomial whose coefficients are virtual characters, with constant term one and highest
coefficient plus or minus the determinant.  So each symmetric power is a combination of later ones.

## Main results

* `KTheory.CompactThom.generatesUnit_unitaryStates`: the unit ideal.
-/

noncomputable section

open Polynomial FurtherProofs.CoherentStates
open scoped Matrix ComplexConjugate

namespace KTheory.CompactThom

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The generating series of the traces of the symmetric powers. -/
def traceSeries (g : Matrix ι ι ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun N => (symPow N g).trace

/-- The series of a diagonal matrix. -/
theorem traceSeries_diagonal (d : ι → ℂ) :
    traceSeries (Matrix.diagonal d) = ∏ i, PowerSeries.mk fun k => d i ^ k := by
  ext N
  rw [traceSeries, PowerSeries.coeff_mk, symPow_diagonal, Matrix.trace_diagonal,
    PowerSeries.coeff_prod]
  simp only [PowerSeries.coeff_mk]
  exact Finset.sum_coe_sort ((Finset.univ : Finset ι).finsuppAntidiag N) fun a => ∏ i, d i ^ a i

/-- **The series is inverse to a polynomial** with highest coefficient plus or minus the
determinant. -/
theorem exists_polynomial_mul_traceSeries {g : Matrix ι ι ℂ} (hg : g ∈ Matrix.unitaryGroup ι ℂ) :
    ∃ p : ℂ[X], p.natDegree ≤ Fintype.card ι ∧
      p.coeff (Fintype.card ι) = (-1) ^ Fintype.card ι * g.det ∧
      (p : PowerSeries ℂ) * traceSeries g = 1 := by
  obtain ⟨U, θ, hU, hU', rfl⟩ := JonesRep.exists_unitary_diagonalization hg
  set d : ι → ℂ := fun j => Complex.exp (θ j * Complex.I)
  have hs : traceSeries (U * Matrix.diagonal d * star U) = traceSeries (Matrix.diagonal d) := by
    ext N
    rw [traceSeries, traceSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk, map_mul, map_mul,
      Matrix.trace_mul_comm, ← mul_assoc, ← map_mul, hU', map_one, one_mul]
  have hd : (U * Matrix.diagonal d * star U).det = ∏ i, d i := by
    rw [Matrix.det_mul_right_comm, hU, one_mul, Matrix.det_diagonal]
  have h1 : ∀ i, (1 - C (d i) * X : ℂ[X]).natDegree ≤ 1 := fun i => by
    compute_degree
  refine ⟨∏ i, (1 - C (d i) * X), ?_, ?_, ?_⟩
  · refine (natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun i _ => h1 i).trans ?_)
    simp
  · have h := coeff_prod_of_natDegree_le (s := Finset.univ) (fun i => (1 - C (d i) * X : ℂ[X])) 1
      fun i _ => h1 i
    rw [Finset.card_univ, mul_one] at h
    rw [h, hd]
    simp [coeff_one, Finset.prod_neg]
  · rw [hs, traceSeries_diagonal, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply, coe_sub, coe_one, coe_mul, coe_C, coe_X, sub_mul,
      one_mul, mul_assoc]
    ext (_ | n)
    · simp
    · rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, pow_succ', sub_self, PowerSeries.coeff_one, if_neg n.succ_ne_zero]

/-- The functions on a group that are characters of classes in its representation ring. -/
def characterRing (K : Type*) [Group K] [TopologicalSpace K] : Subring (K → ℂ) where
  carrier := Set.range fun (x : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ))) g =>
    equivariantK0.character g x
  zero_mem' := ⟨0, funext fun g => map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, funext fun g => map_add _ _ _⟩
  neg_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨-x, funext fun g => map_neg _ _⟩
  one_mem' := ⟨idemClass 1 (1 : K →* Matrix (Fin 1) (Fin 1) ℂ) continuous_const 1
    IsIdempotentElem.one intertwines_one, funext fun g => by
      refine (equivariantK0.character_idemClass_one _ g).trans ?_
      simp⟩
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨k0Product (isCommutingPair_scalars (1 : K →* (ℂ →ₐ[ℂ] ℂ))) x y,
      funext fun g => character_k0Product (isCommutingPair_scalars (1 : K →* (ℂ →ₐ[ℂ] ℂ))) g x y⟩

/-- The trace of a continuous representation is a character. -/
theorem trace_mem_characterRing {K : Type*} [Group K] [TopologicalSpace K] {d : ℕ}
    {ρ : K →* Matrix (Fin d) (Fin d) ℂ} (hρ : Continuous ρ) :
    (fun g => (ρ g).trace) ∈ characterRing K :=
  ⟨idemClass 1 ρ hρ 1 IsIdempotentElem.one intertwines_one,
    funext fun g => equivariantK0.character_idemClass_one hρ g⟩

/-- The characters of the symmetric powers of the unitary group. -/
def symCharacter (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) : Matrix.unitaryGroup ι ℂ → ℂ :=
  fun g => (symRep ι N g).trace

/-- The characters are the traces of the symmetric powers. -/
theorem symCharacter_apply (N : ℕ) (g : Matrix.unitaryGroup ι ℂ) :
    symCharacter ι N g = (symPow N (g : Matrix ι ι ℂ)).trace := by
  rw [symCharacter, symRep_apply]
  exact (exponentEquiv ι N).symm.sum_comp fun a => symPow N (g : Matrix ι ι ℂ) a a

/-- The coefficients of the inverse of the generating series. -/
def inverseCoeff (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) : Matrix.unitaryGroup ι ℂ → ℂ :=
  fun g => PowerSeries.coeff m (traceSeries (g : Matrix ι ι ℂ))⁻¹

/-- The symmetric power of degree zero is the trivial representation. -/
theorem symCharacter_zero : symCharacter ι 0 = 1 := by
  funext g
  have h : ∀ a : Exponent ι 0, a.1 = 0 := fun a =>
    (Finsupp.degree_eq_zero_iff a.1).1 (mem_exponent_iff.1 a.2)
  have : Unique (Exponent ι 0) := ⟨⟨⟨0, mem_exponent_iff.2 (map_zero _)⟩⟩, fun a =>
    Subtype.ext (h a)⟩
  rw [symCharacter_apply, Matrix.trace, Fintype.sum_unique, Matrix.diag_apply, symPow_apply, h]
  simp

/-- The inverse series is a polynomial. -/
theorem exists_polynomial_coeff (g : Matrix.unitaryGroup ι ℂ) :
    ∃ p : ℂ[X], p.natDegree ≤ Fintype.card ι ∧
      p.coeff (Fintype.card ι) = (-1) ^ Fintype.card ι * (g : Matrix ι ι ℂ).det ∧
      (p : PowerSeries ℂ) * traceSeries (g : Matrix ι ι ℂ) = 1 ∧
      ∀ m, inverseCoeff ι m g = p.coeff m := by
  obtain ⟨p, h1, h2, h3⟩ := exists_polynomial_mul_traceSeries g.2
  have h0 : PowerSeries.constantCoeff (traceSeries (g : Matrix ι ι ℂ)) ≠ 0 := fun h => by
    have := congrArg PowerSeries.constantCoeff h3
    rw [map_mul, h, mul_zero, map_one] at this
    exact zero_ne_one this
  refine ⟨p, h1, h2, h3, fun m => ?_⟩
  rw [inverseCoeff, (PowerSeries.inv_eq_iff_mul_eq_one h0).2 h3, Polynomial.coeff_coe]

/-- **The recurrence** of the characters of the symmetric powers. -/
theorem sum_inverseCoeff_mul (m : ℕ) :
    ∑ x ∈ Finset.antidiagonal m, inverseCoeff ι x.1 * symCharacter ι x.2 =
      if m = 0 then 1 else 0 := by
  funext g
  obtain ⟨p, -, -, hp, hc⟩ := exists_polynomial_coeff g
  have h := congrArg (PowerSeries.coeff m) hp
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at h
  rw [Finset.sum_apply, apply_ite (fun f : Matrix.unitaryGroup ι ℂ → ℂ => f g), Pi.one_apply,
    Pi.zero_apply, ← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.mul_apply, hc, symCharacter_apply, Polynomial.coeff_coe, traceSeries, PowerSeries.coeff_mk]

/-- The coefficients of the inverse series are virtual characters. -/
theorem inverseCoeff_mem [Nonempty ι] (m : ℕ) :
    inverseCoeff ι m ∈ characterRing (Matrix.unitaryGroup ι ℂ) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hs : ∀ N, symCharacter ι N ∈ characterRing (Matrix.unitaryGroup ι ℂ) := fun N =>
    trace_mem_characterRing (matrixIrrep_symRep i₀ N).continuous
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have h := sum_inverseCoeff_mul (ι := ι) m
    cases m with
    | zero =>
      rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, symCharacter_zero, mul_one,
        if_pos rfl] at h
      exact h ▸ one_mem _
    | succ m =>
      rw [Finset.Nat.sum_antidiagonal_succ', symCharacter_zero, mul_one, if_neg m.succ_ne_zero,
        add_eq_zero_iff_eq_neg] at h
      rw [h]
      exact neg_mem (sum_mem fun x hx => mul_mem (ih _ (by
        have := Finset.mem_antidiagonal.1 hx
        omega)) (hs _))

/-- The inverse of the determinant is a character. -/
theorem star_det_mem : (fun g : Matrix.unitaryGroup ι ℂ => conj (g : Matrix ι ι ℂ).det) ∈
    characterRing (Matrix.unitaryGroup ι ℂ) := by
  let ρ : Matrix.unitaryGroup ι ℂ →* Matrix (Fin 1) (Fin 1) ℂ :=
    (Matrix.scalar (Fin 1)).toMonoidHom.comp ((starRingEnd ℂ).toMonoidHom.comp
      (Matrix.detMonoidHom.comp (Matrix.unitaryGroup ι ℂ).subtype))
  have hρ : Continuous ρ := by
    refine continuous_matrix fun i j => ?_
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simpa [ρ, Function.comp_def] using
      Complex.continuous_conj.comp
        (continuous_subtype_val (p := (· ∈ Matrix.unitaryGroup ι ℂ))).matrix_det
  convert trace_mem_characterRing hρ using 1
  funext g
  simp [ρ]

/-- A character of a symmetric power is a combination of later ones. -/
theorem symCharacter_mem_span [Nonempty ι] (M m k : ℕ) (h : M ≤ k + m) :
    symCharacter ι k ∈ Submodule.span (characterRing (Matrix.unitaryGroup ι ℂ))
      (symCharacter ι '' Set.Ici M) := by
  induction m using Nat.strong_induction_on generalizing k with
  | _ m ih =>
  by_cases hk : M ≤ k
  · exact Submodule.subset_span ⟨k, hk, rfl⟩
  set n := Fintype.card ι
  have hn : 0 < n := Fintype.card_pos
  have hrec := sum_inverseCoeff_mul (ι := ι) (n + k)
  rw [if_neg (by omega), ← Finset.add_sum_erase _ _ (Finset.mem_antidiagonal.2
    (show (n, k).1 + (n, k).2 = n + k from rfl)), add_eq_zero_iff_eq_neg] at hrec
  -- the leading coefficient is invertible
  have hlead : (fun g : Matrix.unitaryGroup ι ℂ => (-1) ^ n * conj (g : Matrix ι ι ℂ).det) *
      inverseCoeff ι n = 1 := by
    funext g
    obtain ⟨p, -, hp, -, hc⟩ := exists_polynomial_coeff g
    have hdet : conj (g : Matrix ι ι ℂ).det * (g : Matrix ι ι ℂ).det = 1 := by
      have := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff'.1 g.2)
      rwa [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, Matrix.det_one]
        at this
    rw [Pi.mul_apply, hc, hp, mul_mul_mul_comm, hdet, ← mul_pow]
    simp
  have hL : (fun g : Matrix.unitaryGroup ι ℂ => (-1) ^ n * conj (g : Matrix ι ι ℂ).det) ∈
      characterRing (Matrix.unitaryGroup ι ℂ) :=
    mul_mem (pow_mem (neg_mem (one_mem _)) n) star_det_mem
  have hkey : symCharacter ι k =
      (⟨_, hL⟩ : characterRing (Matrix.unitaryGroup ι ℂ)) •
        -∑ x ∈ (Finset.antidiagonal (n + k)).erase (n, k),
          (⟨_, inverseCoeff_mem x.1⟩ : characterRing (Matrix.unitaryGroup ι ℂ)) •
            symCharacter ι x.2 := by
    simp only [Subring.smul_def, smul_eq_mul, ← hrec]
    rw [← mul_assoc, hlead, one_mul]
  rw [hkey]
  refine Submodule.smul_mem _ _ (neg_mem (sum_mem fun x hx => ?_))
  obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
  have hx' := Finset.mem_antidiagonal.1 hx
  by_cases hn' : n < x.1
  · have h0 : inverseCoeff ι x.1 = 0 := funext fun g => by
      obtain ⟨p, hp, -, -, hc⟩ := exists_polynomial_coeff g
      rw [hc, coeff_eq_zero_of_natDegree_lt (hp.trans_lt hn'), Pi.zero_apply]
    rw [show (⟨_, inverseCoeff_mem x.1⟩ : characterRing (Matrix.unitaryGroup ι ℂ)) = 0 from
      Subtype.ext h0, zero_smul]
    exact zero_mem _
  · refine Submodule.smul_mem _ _ (ih (m - 1) (by omega) _ ?_)
    have : x.2 ≠ k := fun h => hne (Prod.ext (by omega) h)
    omega

/-- **The symmetric powers generate the unit ideal** of the representation ring. -/
theorem generatesUnit_unitaryStates (i₀ : ι) : (unitaryStates i₀).GeneratesUnit := fun M => by
  have : Nonempty ι := ⟨i₀⟩
  have := compactSpace_unitaryGroup ι
  have h := symCharacter_mem_span (ι := ι) M M 0 (by omega)
  rw [symCharacter_zero] at h
  obtain ⟨f, hf, h1⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 h
  choose c hc using fun m => (f m).2
  refine ⟨f.support.image (· - M), fun j => c (M + j), ?_⟩
  rw [Finset.sum_image fun m hm m' hm' hmm => by
    have h1 : M ≤ m := hf hm
    have h2 : M ≤ m' := hf hm'
    have h3 : m - M = m' - M := hmm
    omega]
  refine equivariantK0.eq_of_character_eq fun g => ?_
  refine Eq.trans ?_ (equivariantK0.character_idemClass_one _ _).symm
  rw [map_sum, MonoidHom.one_apply, Matrix.trace_one, Fintype.card_fin, Nat.cast_one]
  refine Eq.trans ?_ (congrFun h1 g)
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : M ≤ m := hf hm
  refine (character_k0Product _ g (c (M + (m - M))) _).trans ?_
  rw [Nat.add_sub_cancel' hm', CoherentStates.repClass, equivariantK0.character_idemClass_one,
    Subring.smul_def, smul_eq_mul, Pi.mul_apply, ← hc m]
  rfl

end KTheory.CompactThom

end
