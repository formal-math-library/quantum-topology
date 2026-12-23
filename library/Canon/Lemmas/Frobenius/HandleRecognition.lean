/-
Commutative Frobenius algebras are recognised by the traces of the powers of their handle element.
-/
import Canon.Lemmas.Frobenius.Handle
import Canon.Lemmas.Frobenius.OfTrace
import Canon.Lemmas.OpenClosedTFT.SemisimpleBulk
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Artinian.Module
import Mathlib.LinearAlgebra.Projection

/-!
# Recognition of semisimple commutative Frobenius algebras by their handle traces

Let `B` be a commutative Frobenius algebra over an algebraically closed field of characteristic
zero, with counit `ε` and handle element `h = μ (Δ 1)`, and let `θ` be a finite family of nonzero
scalars.  If `ε (h ^ g) = ∑ i, θ i * (θ i)⁻¹ ^ g` for every `g`, the values of the semisimple
algebra with projector traces `θ` on the closed surfaces, then `B` is that algebra: `h` is a
unit, so the trace form `(x, y) ↦ ε (h * x * y)` is nondegenerate and `B` is split semisimple,
and the traces of its projectors are the `θ i`, as the sums `∑ i, q (θ i)⁻¹` determine the
multiplicity of every value.

## Main statements

* `FrobeniusAlgebra.trace_mulLeft`: `tr (y ↦ x * y) = ε (h * x)`.
* `FrobeniusAlgebra.isUnit_of_counit_pow`: the handle element is a unit.
* `FrobeniusAlgebra.exists_algEquiv_pi_of_counit_pow`: the recognition theorem.
-/

open Coalgebra Polynomial
open scoped TensorProduct

namespace FrobeniusAlgebra

section Trace

variable {R : Type*} {A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Coalgebra R A]
  [FrobeniusAlgebra R A]

/-- In a commutative Frobenius algebra the trace of the multiplication by `x` is
`ε (μ (Δ 1) * x)`. -/
theorem trace_mulLeft [Module.Free R A] (x : A) :
    LinearMap.trace R A (LinearMap.mulLeft R x) =
      counit (LinearMap.mul' R A (comul (1 : A)) * x) := by
  have := moduleFinite R A
  obtain ⟨S, hS⟩ := exists_comul_one_eq_sum R A
  have h₁ := sum_counit_mul_smul S Prod.fst Prod.snd hS
  have hid : LinearMap.mulLeft R x = dualTensorHom R A A
      (∑ i ∈ S, ((counit : A →ₗ[R] R) ∘ₗ LinearMap.mulRight R i.1) ⊗ₜ[R] (x * i.2)) := by
    ext a
    rw [map_sum, LinearMap.sum_apply, LinearMap.mulLeft_apply]
    conv_lhs => rw [← h₁ a, Finset.mul_sum]
    simp [dualTensorHom_apply]
  rw [hid, LinearMap.trace_eq_contract_apply, map_sum,
    mul'_comul_one_eq_sum_mul S _ _ h₁, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [contractLeft_apply, LinearMap.comp_apply, LinearMap.mulRight_apply]
  exact congrArg _ (by ring)

end Trace

section Field

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] [Coalgebra k B]
  [FrobeniusAlgebra k B] {ι : Type*} [Fintype ι] {θ : ι → k}

omit [FrobeniusAlgebra k B] in
/-- The counit of `h * p (h)` is the sum of the values of `p` at the inverse weights. -/
theorem counit_mul_aeval_of_counit_pow (hθ : ∀ i, θ i ≠ 0)
    (hg : ∀ g : ℕ, counit (LinearMap.mul' k B (comul (1 : B)) ^ g) = ∑ i, θ i * (θ i)⁻¹ ^ g)
    (p : k[X]) :
    counit (LinearMap.mul' k B (comul (1 : B)) * aeval (LinearMap.mul' k B (comul (1 : B))) p) =
      ∑ i, p.eval (θ i)⁻¹ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, hp, hq, eval_add, Finset.sum_add_distrib]
  | monomial n c =>
    rw [aeval_monomial, ← Algebra.smul_def, mul_smul_comm, map_smul, ← pow_succ', hg,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_monomial, pow_succ', ← mul_assoc (θ i), mul_inv_cancel₀ (hθ i), one_mul]

variable [CharZero k]

/-- If the handle traces are those of nonzero weights then the handle element is a unit. -/
theorem isUnit_of_counit_pow (hθ : ∀ i, θ i ≠ 0)
    (hg : ∀ g : ℕ, counit (LinearMap.mul' k B (comul (1 : B)) ^ g) = ∑ i, θ i * (θ i)⁻¹ ^ g) :
    IsUnit (LinearMap.mul' k B (comul (1 : B))) := by
  have := moduleFinite k B
  set h := LinearMap.mul' k B (comul (1 : B)) with hh
  have hint : IsIntegral k h := IsIntegral.of_finite k h
  obtain ⟨Q, hQ, hndvd⟩ :=
    exists_eq_pow_rootMultiplicity_mul_and_not_dvd (minpoly k h) (minpoly.ne_zero hint) 0
  rw [map_zero, sub_zero, X_dvd_iff] at hndvd
  rw [map_zero, sub_zero] at hQ
  generalize (minpoly k h).rootMultiplicity 0 = a at hQ
  have hzero : aeval h (X ^ a * Q) = 0 := hQ ▸ minpoly.aeval k h
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [pow_zero, one_mul, ← divX_mul_X_add Q, map_add, map_mul, aeval_X, aeval_C,
      add_eq_zero_iff_eq_neg, ← map_neg] at hzero
    exact isUnit_of_mul_isUnit_right
      (hzero ▸ (IsUnit.mk0 _ (neg_ne_zero.2 hndvd)).map (algebraMap k B))
  · exfalso
    let q : k[X] := ∏ i, (X - C (θ i)⁻¹)
    have hq : ∀ i, q.eval (θ i)⁻¹ = 0 := fun i => by
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hQq : ¬X ∣ Q * q := by
      rw [X_dvd_iff, mul_coeff_zero, mul_eq_zero, not_or, coeff_zero_eq_eval_zero q, eval_prod]
      exact ⟨hndvd, Finset.prod_ne_zero_iff.2 fun i _ => by simpa using hθ i⟩
    obtain ⟨u, v, huv⟩ :=
      ((Polynomial.irreducible_X.coprime_iff_not_dvd).2 hQq).pow_left (m := a)
    set p := v * (Q * q)
    have hidem : IsIdempotentElem (aeval h p) := by
      have hp : p * p = p - u * v * q * (X ^ a * Q) := by
        linear_combination (v * (Q * q)) * huv
      rw [IsIdempotentElem, ← map_mul, hp, map_sub, map_mul (aeval h) (u * v * q), hzero, mul_zero, sub_zero]
    have hidem' : IsIdempotentElem (LinearMap.mulLeft k (aeval h p)) := by
      rw [IsIdempotentElem, LinearMap.ext_iff]
      intro y
      rw [Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, ← mul_assoc,
        hidem.eq]
    have htr : LinearMap.trace k B (LinearMap.mulLeft k (aeval h p)) = 0 := by
      rw [trace_mulLeft, ← hh, counit_mul_aeval_of_counit_pow hθ hg]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [p, eval_mul, hq i, mul_zero]
    rw [(LinearMap.IsIdempotentElem.isProj_range _ hidem').trace, Nat.cast_eq_zero,
      Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at htr
    have hp0 : aeval h p = 0 := by simpa using LinearMap.congr_fun htr 1
    have hdvd : X ^ a ∣ p := (dvd_mul_right _ Q).trans (hQ ▸ minpoly.dvd k h hp0)
    have h1 : X ^ a ∣ (1 : k[X]) := huv ▸ dvd_add (dvd_mul_left _ u) hdvd
    exact not_isUnit_X (isUnit_of_dvd_one ((dvd_pow_self X ha.ne').trans h1))

omit [CharZero k] in
/-- A commutative Frobenius algebra with invertible handle element is reduced. -/
theorem isReduced_of_isUnit (hu : IsUnit (LinearMap.mul' k B (comul (1 : B)))) : IsReduced B := by
  have := moduleFinite k B
  refine ⟨fun x hx => ?_⟩
  refine (hu.mul_right_eq_zero).1 ((bijective_mul_compr₂_counit (R := k) (A := B)).1 ?_)
  rw [map_zero]
  ext y
  have hn : IsNilpotent (LinearMap.mulLeft k (x * y)) :=
    ((Commute.all x y).isNilpotent_mul_right hx).map (Algebra.lmul k B)
  have h0 := (LinearMap.isNilpotent_trace_of_isNilpotent hn).eq_zero
  rw [trace_mulLeft] at h0
  simpa [mul_assoc] using h0

omit [Fintype ι] in
/-- Two finite families in which every value occurs equally often agree up to a bijection. -/
theorem exists_equiv_of_card_eq {J γ : Type*} [Fintype J] [Fintype ι] [DecidableEq γ]
    (f : J → γ) (f' : ι → γ)
    (hf : ∀ c, (Finset.univ.filter (f · = c)).card = (Finset.univ.filter (f' · = c)).card) :
    ∃ e : J ≃ ι, ∀ j, f' (e j) = f j := by
  have hfib : ∀ c, Nonempty ({j // f j = c} ≃ {i // f' i = c}) := fun c =>
    ⟨Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, hf c])⟩
  exact ⟨Equiv.ofFiberEquiv fun c => (hfib c).some, Equiv.ofFiberEquiv_map _⟩

/-- **Recognition by handle traces.**  A commutative Frobenius algebra whose counit takes on the
powers of the handle element the values `∑ i, θ i * (θ i)⁻¹ ^ g` is split semisimple with
projector traces `θ`. -/
theorem exists_algEquiv_pi_of_counit_pow [IsAlgClosed k] [DecidableEq ι] (hθ : ∀ i, θ i ≠ 0)
    (hg : ∀ g : ℕ, counit (LinearMap.mul' k B (comul (1 : B)) ^ g) = ∑ i, θ i * (θ i)⁻¹ ^ g) :
    ∃ Φ : B ≃ₐ[k] (ι → k), ∀ b, counit b = ∑ i, θ i * Φ b i := by
  classical
  have := moduleFinite k B
  have := isReduced_of_isUnit (isUnit_of_counit_pow hθ hg)
  have : IsArtinianRing B := .of_finite k B
  have := IsArtinianRing.isSemisimpleRing_of_isReduced B
  obtain ⟨n, ⟨Φ⟩⟩ := OpenClosedTFT.exists_algEquiv_pi (k := k) (C := B)
  set h := LinearMap.mul' k B (comul (1 : B))
  let φ : Fin n → k := fun j => counit (Φ.symm (Pi.single j 1))
  have hcounit : ∀ b, counit b = ∑ j, Φ b j * φ j := fun b =>
    OpenClosedTFT.apply_eq_sum_mul Φ counit b
  have hsum : ∀ b, counit (h * b) = ∑ j, Φ b j := fun b => by
    have hconj : Φ.toLinearEquiv.conj (LinearMap.mulLeft k b) = LinearMap.mulLeft k (Φ b) := by
      refine LinearMap.ext fun v => ?_
      simp [LinearEquiv.conj_apply]
    rw [← trace_mulLeft, ← LinearMap.trace_conj' _ Φ.toLinearEquiv, hconj,
      LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin n)), Matrix.trace]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  have hφ : ∀ j, Φ h j * φ j = 1 := fun j => by
    have hj := hsum (Φ.symm (Pi.single j 1))
    rw [OpenClosedTFT.mul_symm_single, map_smul, smul_eq_mul, AlgEquiv.apply_symm_apply] at hj
    exact hj.trans (Fintype.sum_pi_single' j 1)
  have hinv : ∀ j, Φ h j = (φ j)⁻¹ := fun j => eq_inv_of_mul_eq_one_left (hφ j)
  have hpoly : ∀ p : k[X], ∑ j, p.eval (φ j)⁻¹ = ∑ i, p.eval (θ i)⁻¹ := fun p => by
    rw [← counit_mul_aeval_of_counit_pow hθ hg p, hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hinv, ← aeval_algHom_apply, ← coe_aeval_eq_eval]
    exact (aeval_algHom_apply (Pi.evalAlgHom k (fun _ => k) j) (Φ h) p)
  obtain ⟨e, he⟩ := exists_equiv_of_card_eq φ θ fun c => by
    let q : k[X] := ∏ d ∈ ((Finset.univ.image φ ∪ Finset.univ.image θ).erase c), (X - C d⁻¹)
    have hK : q.eval c⁻¹ ≠ 0 := by
      rw [eval_prod, Finset.prod_ne_zero_iff]
      intro d hd
      simpa [sub_eq_zero, eq_comm] using Finset.ne_of_mem_erase hd
    have hoff : ∀ d ∈ Finset.univ.image φ ∪ Finset.univ.image θ,
        q.eval d⁻¹ = if d = c then q.eval c⁻¹ else 0 := fun d hd => by
      split_ifs with hdc
      · rw [hdc]
      · rw [eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hdc, hd⟩) (by simp)
    have := hpoly q
    simp only [hoff _ (Finset.mem_union_left _ (Finset.mem_image_of_mem φ (Finset.mem_univ _))),
      hoff _ (Finset.mem_union_right _ (Finset.mem_image_of_mem θ (Finset.mem_univ _)))] at this
    rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const] at this
    exact Nat.cast_injective (mul_right_cancel₀ hK
      ((nsmul_eq_mul _ _).symm.trans (this.trans (nsmul_eq_mul _ _))))
  refine ⟨Φ.trans (AlgEquiv.piCongrLeft' k (fun _ => k) e), fun b => ?_⟩
  rw [hcounit, ← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [he, mul_comm]

end Field

end FrobeniusAlgebra
