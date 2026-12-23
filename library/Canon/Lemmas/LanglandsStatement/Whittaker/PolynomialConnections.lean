import Canon.Lemmas.ClassicalLanglands.Exponential.Polynomial
import Canon.Lemmas.MainEquivalence.Exponential.TwistedFunctions
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# Connections on the functions of affine space

A module over the differential operators of `k[x₁, …, xₙ]` that one element generates over the
functions is zero or the functions with a connection `d + dF`, since closed forms are exact.  The
isomorphism class of such a module determines `dF`.

## Main results

* `DerivedGeometry.exists_twistedFunctions_iso`: modules with one generator.
* `DerivedGeometry.nonempty_twistedFunctions_iso_iff`: isomorphic connections.
-/

noncomputable section

universe u

open CategoryTheory MvPolynomial

namespace MvPolynomial

variable {k : Type*} [Field k] [CharZero k]

/-- A polynomial with the derivatives of a coordinate along a substitution. -/
theorem eval_sub_of_pderiv_eq {n : ℕ} {F : MvPolynomial (Fin n) k}
    {v : Fin n → MvPolynomial (Fin n) k} {i : Fin n}
    (h : ∀ j, pderiv j (aeval v F) = pderiv j (X i)) (x : Fin n → k) :
    eval (fun l => eval x (v l)) F = x i + coeff 0 (aeval v F - X i) := by
  have e := congrArg (aeval x) (WeylAction.eq_C_of_pderiv_eq_zero (p := aeval v F - X i)
    fun j => by rw [map_sub, h, sub_self])
  rw [map_sub, comp_aeval_apply, aeval_X, aeval_C] at e
  exact eq_add_of_sub_eq' e

/-- A polynomial in two variables that is the first coordinate plus a constant on each horizontal
line, and the second plus a constant on each vertical line, is their sum plus a constant. -/
theorem pderiv_eq_of_lines {F : MvPolynomial (Fin 2) k}
    (h₀ : ∀ a j, pderiv j (aeval ![X 0, C a] F : MvPolynomial (Fin 2) k) = pderiv j (X 0))
    (h₁ : ∀ a j, pderiv j (aeval ![C a, X 1] F : MvPolynomial (Fin 2) k) = pderiv j (X 1))
    (j : Fin 2) : pderiv j F = pderiv j (X 0 + X 1) := by
  have e (x : Fin 2 → k) : eval x F = x 0 + x 1 + eval 0 F := by
    have e₀ := eval_sub_of_pderiv_eq (h₀ (x 1))
    have e₁ := eval_sub_of_pderiv_eq (h₁ 0)
    have h (y z : Fin 2 → k) (v : Fin 2 → MvPolynomial (Fin 2) k) (h : eval y (v 0) = z 0)
        (h' : eval y (v 1) = z 1) : eval (fun l => eval y (v l)) F = eval z F :=
      congrArg (eval · F) (_root_.funext (Fin.forall_fin_two.2 ⟨h, h'⟩))
    linear_combination (h x x ![X 0, C (x 1)] (by simp) (by simp)).symm.trans (e₀ x) -
      (h 0 ![0, x 1] ![X 0, C (x 1)] (by simp) (by simp)).symm.trans ((e₀ 0).trans (zero_add _)) +
      (h x ![0, x 1] ![C 0, X 1] (by simp) (by simp)).symm.trans (e₁ x) -
      (h 0 0 ![C 0, X 1] (by simp) (by simp)).symm.trans ((e₁ 0).trans (zero_add _))
  rw [show F = X 0 + X 1 + C (eval 0 F) from funext fun x => by simp [e x], map_add, pderiv_C,
    add_zero]

end MvPolynomial

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- A module with a frame on which coordinate fields act as derivatives of `ψ`. -/
theorem nonempty_twistedFunctions_iso_of_coordinates {R : Type u} [CommRing R] [Algebra k R]
    [Algebra.Smooth k R] {n : ℕ} (c : CoordinateSystem k R (Fin n))
    {N : ModuleCat.{u} (differentialOperators k R)} {ψ : R} {m : N}
    (hm : Function.Bijective fun r : R => (mulOperator r : differentialOperators k R) • m)
    (h : ∀ j, c.derivOperator j • m = (mulOperator (c.deriv j ψ) : differentialOperators k R) • m) :
    Nonempty (twistedFunctions (k := k) ψ ≅ N) := by
  refine nonempty_twistedFunctions_iso hm fun D T hD => ?_
  have hD' (r : R) : D r = ∑ i, D (c.coord i) * c.deriv i r := by
    have e := congrArg (fun E : Derivation k R R => Derivation.coeFnAddMonoidHom E r)
      (c.derivation_eq_sum D)
    simpa using e
  have hT : T = ∑ i, mulOperator (D (c.coord i)) * c.derivOperator i :=
    Subtype.ext (LinearMap.ext fun r => by
      rw [hD, hD']
      simp
      rfl)
  rw [hT, Finset.sum_smul, hD', map_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_smul, h, map_mul, mul_smul]

variable {n : ℕ}

/-- **Modules with one generator** over the functions on affine space are zero or the functions with
a connection. -/
theorem exists_twistedFunctions_iso
    {N : ModuleCat.{u} (differentialOperators k (MvPolynomial (Fin n) k))} {m : N} (hm : m ≠ 0)
    (h : Function.Surjective fun r : MvPolynomial (Fin n) k =>
      (mulOperator r : differentialOperators k (MvPolynomial (Fin n) k)) • m) :
    ∃ F : MvPolynomial (Fin n) k, Nonempty (twistedFunctions (k := k) F ≅ N) := by
  let c := polynomialCoordinates k n
  have hc (i : Fin n) (r : MvPolynomial (Fin n) k) : c.derivOperator i * mulOperator r =
      mulOperator r * c.derivOperator i + mulOperator (pderiv i r) :=
    polynomialCoordinates_deriv k n i ▸ c.differentialFrame.op_coeff i r
  choose f hf using fun i => h (c.derivOperator i • m)
  let I : Ideal (MvPolynomial (Fin n) k) :=
    { carrier := {r | (mulOperator r : differentialOperators k (MvPolynomial (Fin n) k)) • m = 0}
      zero_mem' := by rw [Set.mem_ofPred_eq, map_zero, zero_smul]
      add_mem' := fun {r s} hr hs => by
        rw [Set.mem_ofPred_eq, map_add, add_smul, hr, hs, add_zero]
      smul_mem' := fun r s hs => by
        rw [Set.mem_ofPred_eq, smul_eq_mul, map_mul, mul_smul, hs, smul_zero] }
  have hI (i : Fin n) (s : MvPolynomial (Fin n) k) (hs : s ∈ I) : pderiv i s ∈ I := by
    have e := congrArg (· • m) (hc i s)
    rw [mul_smul, hs, smul_zero, add_smul, mul_smul, ← hf i, ← mul_smul, ← map_mul, mul_comm,
      map_mul, mul_smul, hs, smul_zero, zero_add] at e
    exact e.symm
  have h₁ : (1 : MvPolynomial (Fin n) k) ∉ I := fun e =>
    hm (((one_smul _ m).symm.trans (congrArg (· • m) (map_one _).symm)).trans e)
  have hI₀ : I.restrictScalars k = ⊥ := (ExponentialOperator.eq_bot_or_eq_top 0 _
    (fun i _ hs => I.mul_mem_left (X i) hs) fun i s hs => by
      rw [Pi.zero_apply, zero_smul, add_zero]
      exact hI i s hs).resolve_right fun e => h₁ (e ▸ Submodule.mem_top : _ ∈ I.restrictScalars k)
  have hinj : Function.Injective fun r : MvPolynomial (Fin n) k =>
      (mulOperator r : differentialOperators k (MvPolynomial (Fin n) k)) • m := fun r s e => by
    have hrs : r - s ∈ I.restrictScalars k := by
      show (mulOperator (r - s) : differentialOperators k (MvPolynomial (Fin n) k)) • m = 0
      rw [map_sub, sub_smul, sub_eq_zero]
      exact e
    rwa [hI₀, Submodule.mem_bot, sub_eq_zero] at hrs
  have hcf (i j : Fin n) : (c.derivOperator i * c.derivOperator j) • m =
      (mulOperator (f j * f i + pderiv i (f j)) :
        differentialOperators k (MvPolynomial (Fin n) k)) • m := by
    rw [mul_smul, ← hf j, ← mul_smul, hc, add_smul, mul_smul, ← hf i, ← mul_smul, ← map_mul,
      ← add_smul, ← map_add]
  obtain ⟨F, -, hF⟩ := CoordinateSystem.exists_pderiv_eq k f (fun i j => by
    have e := hinj ((hcf i j).symm.trans
      ((congrArg (· • m) (c.derivOperator_commute i j)).trans (hcf j i)))
    rwa [mul_comm, add_right_inj] at e)
      fun i => Finset.le_sup (f := fun i => (f i).totalDegree) (Finset.mem_univ i)
  have : Algebra.Smooth k (MvPolynomial (Fin n) k) := {}
  refine ⟨F, nonempty_twistedFunctions_iso_of_coordinates c ⟨hinj, h⟩ fun j => ?_⟩
  rw [polynomialCoordinates_deriv, hF]
  exact (hf j).symm

/-- Coordinate fields act on the functions by the connection `d + dψ`. -/
theorem derivOperator_smul_twistedFunctions {R : Type u} [CommRing R] [Algebra k R]
    (c : CoordinateSystem k R (Fin n)) (ψ r : R) (j : Fin n) :
    c.derivOperator j • (show twistedFunctions (k := k) ψ from r) =
      (show R from c.deriv j r + c.deriv j ψ * r) := by
  show ((expTwist ψ (c.derivOperator j) : differentialOperators k R) : Module.End k R) r = _
  rw [expTwist_derivation ψ (D := c.deriv j) fun _ => rfl]
  rfl

/-- Functions act on the functions by multiplication. -/
theorem mulOperator_smul_twistedFunctions {R : Type u} [CommRing R] [Algebra k R] (ψ r s : R) :
    (mulOperator r : differentialOperators k R) • (show twistedFunctions (k := k) ψ from s) =
      (show R from r * s) := by
  show ((expTwist ψ (mulOperator r) : differentialOperators k R) : Module.End k R) s = _
  rw [expTwist_mulOperator]
  rfl

/-- **The connection is determined** by the isomorphism class of the functions with it. -/
theorem nonempty_twistedFunctions_iso_iff {s t : MvPolynomial (Fin n) k} :
    Nonempty (twistedFunctions (k := k) s ≅ twistedFunctions (k := k) t) ↔
      ∀ j, pderiv j s = pderiv j t := by
  have : Algebra.Smooth k (MvPolynomial (Fin n) k) := {}
  let c := polynomialCoordinates k n
  refine ⟨fun ⟨i⟩ j => ?_, fun h => ?_⟩
  · let e : twistedFunctions (k := k) s := (1 : MvPolynomial (Fin n) k)
    let u : MvPolynomial (Fin n) k := i.hom e
    have hi (r : MvPolynomial (Fin n) k) :
        (show MvPolynomial (Fin n) k from i.hom (show twistedFunctions (k := k) s from r)) = r * u :=
      (congrArg i.hom ((mulOperator_smul_twistedFunctions s r 1).trans (mul_one r))).symm.trans
        ((i.hom.hom.map_smul (mulOperator r) e).trans (mulOperator_smul_twistedFunctions t r u))
    have hu : IsUnit u := IsUnit.of_mul_eq_one_right _
      ((hi (i.inv (1 : MvPolynomial (Fin n) k))).symm.trans
        (i.toLinearEquiv.apply_symm_apply (1 : MvPolynomial (Fin n) k)))
    obtain ⟨a, -, ha⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    have h₁ : c.derivOperator j • e = (show MvPolynomial (Fin n) k from c.deriv j s) :=
      (derivOperator_smul_twistedFunctions c s 1 j).trans (by
        rw [Derivation.map_one_eq_zero, zero_add, mul_one])
    have h₂ : c.deriv j u = 0 := by rw [ha]; exact (c.deriv j).map_algebraMap a
    have h : c.deriv j s * u = c.deriv j t * u :=
      (hi _).symm.trans ((congrArg i.hom h₁.symm).trans ((i.hom.hom.map_smul _ e).trans
        ((derivOperator_smul_twistedFunctions c t u j).trans (by rw [h₂, zero_add]))))
    rw [← polynomialCoordinates_deriv]
    exact hu.mul_right_cancel h
  · have hm (r : MvPolynomial (Fin n) k) :=
      (mulOperator_smul_twistedFunctions (k := k) t r 1).trans (mul_one r)
    refine nonempty_twistedFunctions_iso_of_coordinates c (m := (1 : MvPolynomial (Fin n) k))
      ⟨fun r s h => (hm r).symm.trans (h.trans (hm s)), fun r => ⟨r, hm r⟩⟩ fun j => ?_
    refine (derivOperator_smul_twistedFunctions c t 1 j).trans (Eq.trans ?_ (hm _).symm)
    rw [Derivation.map_one_eq_zero, zero_add, mul_one, polynomialCoordinates_deriv, h]

end DerivedGeometry

end
