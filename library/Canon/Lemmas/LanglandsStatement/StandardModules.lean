import Canon.Lemmas.LanglandsStatement.WeylSymbol
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Derivation.Lie

/-!
# Standard modules of a coordinate subspace and their pairing

For a set `S` of coordinates, given by a Boolean function, the standard module is the module of
delta functions along the subspace where the other coordinates vanish. On polynomials in one
variable for each coordinate, `X_i` acts by multiplication and `∂_i` by differentiation for `i` in
`S`, and by minus differentiation and by multiplication for `i` outside. Under the pairing
`⟨t^m, t^m⟩ = ∏ (-1)^{m_i} m_i!` multiplication and minus differentiation are adjoint, so this
module maps into the dual of the transposed standard module of the complementary subspace.

## Main results

* `Monodromic.Weyl.pairing_standardAction`: the adjunction.
* `Monodromic.Weyl.pairing_injective`: the pairing is non-degenerate in characteristic zero.
-/

noncomputable section

open MvPolynomial MulOpposite CategoryTheory

universe u v

namespace Monodromic.Weyl

variable {k : Type u} [Field k] {ι : Type v}

/-- The derivatives of polynomials commute. -/
theorem pderiv_comm (i j : ι) (f : MvPolynomial ι k) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) :=
  sub_eq_zero.1 <| by
    rw [← Derivation.commutator_apply, show ⁅pderiv i, pderiv j⁆ = 0 from derivation_ext fun c => by
      classical simp only [Derivation.commutator_apply, pderiv_X, Pi.single_apply, apply_ite,
        Derivation.map_one_eq_zero, map_zero, ite_self, sub_self, Derivation.coe_zero,
        Pi.zero_apply]]
    rfl

/-- The operator of a coordinate on the standard module. -/
def standardX (b : Bool) (i : ι) : Module.End k (MvPolynomial ι k) :=
  if b then LinearMap.mulLeft k (MvPolynomial.X i) else -(pderiv i).toLinearMap

/-- The operator of a derivation on the standard module. -/
def standardD (b : Bool) (i : ι) : Module.End k (MvPolynomial ι k) :=
  if b then (pderiv i).toLinearMap else LinearMap.mulLeft k (MvPolynomial.X i)

/-- The standard module of the subspace of the coordinates in `S`. -/
def standardAction (S : ι → Bool) :
    WeylAlgebra k ι →ₐ[k] Module.End k (MvPolynomial ι k) :=
  WeylAlgebra.lift (fun i => standardX (S i) i) (fun i => standardD (S i) i)
    (fun i j => LinearMap.ext fun f => by
      classical
      rcases eq_or_ne i j with rfl | h
      · rfl
      · cases S i <;> cases S j <;>
          simp [standardX, Derivation.leibniz, pderiv_X_of_ne h, pderiv_X_of_ne h.symm,
            pderiv_comm i j f, mul_left_comm])
    (fun i j => LinearMap.ext fun f => by
      classical
      rcases eq_or_ne i j with rfl | h
      · rfl
      · cases S i <;> cases S j <;>
          simp [standardD, Derivation.leibniz, pderiv_X_of_ne h, pderiv_X_of_ne h.symm,
            pderiv_comm i j f, mul_left_comm])
    (fun i j h => LinearMap.ext fun f => by
      classical
      cases S i <;> cases S j <;>
        simp [standardX, standardD, Derivation.leibniz, pderiv_X_of_ne h, pderiv_X_of_ne h.symm,
          pderiv_comm i j f, mul_left_comm])
    (fun i => LinearMap.ext fun f => by
      classical
      cases S i <;> simp [standardX, standardD, Derivation.leibniz, add_comm])

/-- The action of a coordinate on the standard module. -/
theorem standardAction_X (S : ι → Bool) (i : ι) :
    standardAction S (WeylAlgebra.X i : WeylAlgebra k ι) = standardX (S i) i := by
  simp [standardAction, WeylAlgebra.lift, WeylAlgebra.X]

/-- The action of a derivation on the standard module. -/
theorem standardAction_D (S : ι → Bool) (i : ι) :
    standardAction S (WeylAlgebra.D i : WeylAlgebra k ι) = standardD (S i) i := by
  simp [standardAction, WeylAlgebra.lift, WeylAlgebra.D]

/-- The norm of a monomial in the pairing. -/
def monomialNorm (m : ι →₀ ℕ) : k :=
  m.prod fun _ e => (-1) ^ e * (e.factorial : k)

/-- Raising one exponent multiplies the norm by minus the new exponent. -/
theorem monomialNorm_single_add (i : ι) (m : ι →₀ ℕ) :
    monomialNorm (k := k) (m + Finsupp.single i 1) = -((m i : k) + 1) * monomialNorm m := by
  classical
  have hne : ∀ e : ι →₀ ℕ, monomialNorm (k := k) e =
      ((-1) ^ e i * (e i).factorial) * (e.erase i).prod fun _ l => (-1) ^ l * (l.factorial : k) :=
    fun e => (Finsupp.mul_prod_erase' e i _ (fun _ => by simp)).symm
  have herase : (m + Finsupp.single i 1).erase i = m.erase i := by
    rw [Finsupp.erase_add, Finsupp.erase_single, add_zero]
  rw [hne, hne m, herase, Finsupp.add_apply, Finsupp.single_eq_same, pow_succ, Nat.factorial_succ]
  push_cast
  ring

/-- The pairing of polynomials. -/
def pairing : MvPolynomial ι k →ₗ[k] MvPolynomial ι k →ₗ[k] k :=
  (MvPolynomial.basisMonomials ι k).constr k fun m =>
    monomialNorm (k := k) m • MvPolynomial.lcoeff k m

/-- The pairing against a monomial. -/
theorem pairing_monomial (m : ι →₀ ℕ) (g : MvPolynomial ι k) :
    pairing (monomial m 1) g = monomialNorm m * coeff m g := by
  rw [pairing, ← show (MvPolynomial.basisMonomials ι k) m = monomial m 1 by simp,
    Module.Basis.constr_basis]
  rfl

/-- Multiplication is adjoint to minus differentiation. -/
theorem pairing_X_mul (i : ι) (f g : MvPolynomial ι k) :
    pairing (MvPolynomial.X i * f) g = -pairing f (pderiv i g) := by
  classical
  suffices h : (pairing.comp (LinearMap.mulLeft k (MvPolynomial.X i))).flip g =
      -pairing.flip (pderiv i g) from LinearMap.congr_fun h f
  refine linearMap_ext fun m => ?_
  have hm : MvPolynomial.X i * monomial m (1 : k) = monomial (m + Finsupp.single i 1) 1 := by
    rw [add_comm, monomial_single_add, pow_one]
  simp only [LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.neg_apply]
  rw [hm, pairing_monomial, pairing_monomial, coeff_pderiv, monomialNorm_single_add]
  ring

/-- Differentiation is adjoint to minus multiplication. -/
theorem pairing_pderiv (i : ι) (f g : MvPolynomial ι k) :
    pairing (pderiv i f) g = -pairing f (MvPolynomial.X i * g) := by
  classical
  suffices h : (pairing.comp (pderiv i).toLinearMap).flip g =
      -pairing.flip (MvPolynomial.X i * g) from LinearMap.congr_fun h f
  refine linearMap_ext fun m => ?_
  simp only [LinearMap.flip_apply, LinearMap.comp_apply, Derivation.coeFn_coe, LinearMap.neg_apply]
  rw [pderiv_monomial, one_mul, pairing_monomial, coeff_X_mul']
  have hsm : monomial (m - Finsupp.single i 1) (m i : k) =
      (m i : k) • monomial (m - Finsupp.single i 1) (1 : k) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hsm, map_smul, LinearMap.smul_apply, pairing_monomial, smul_eq_mul]
  rcases Nat.eq_zero_or_pos (m i) with h | h
  · simp [h]
  · rw [if_pos (Finsupp.mem_support_iff.2 h.ne')]
    obtain ⟨m', rfl⟩ : ∃ m', m' + Finsupp.single i 1 = m :=
      ⟨m - Finsupp.single i 1, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h)⟩
    rw [add_tsub_cancel_right, monomialNorm_single_add]
    simp
    ring

/-- The pairing is non-degenerate in characteristic zero. -/
theorem pairing_injective [CharZero k] : Function.Injective (pairing (k := k) (ι := ι)) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun f hf => MvPolynomial.ext _ _ fun m => ?_
  have hn : monomialNorm (k := k) m ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (Nat.cast_ne_zero.2 (m i).factorial_ne_zero)
  have hflip : (pairing (k := k)).flip (monomial m 1) =
      monomialNorm (k := k) m • MvPolynomial.lcoeff k m := by
    refine linearMap_ext fun m' => ?_
    rw [LinearMap.flip_apply, pairing_monomial]
    simp only [LinearMap.smul_apply, smul_eq_mul, lcoeff_apply, coeff_monomial]
    rcases eq_or_ne m m' with rfl | h
    · simp
    · simp [h, h.symm]
  have h := LinearMap.congr_fun hflip f
  rw [LinearMap.flip_apply, hf] at h
  simpa [hn] using h.symm

/-- The action on the dual of the transposed standard module. -/
def dualAction (T : ι → Bool) :
    WeylAlgebra k ι →ₐ[k] Module.End k (MvPolynomial ι k →ₗ[k] k) where
  toFun a := (standardAction T (unop (WeylAlgebra.transposeHom k ι a))).dualMap
  map_one' := by
    rw [map_one (WeylAlgebra.transposeHom k ι), unop_one, map_one (standardAction T)]
    rfl
  map_mul' a b := by
    rw [map_mul (WeylAlgebra.transposeHom k ι), unop_mul, map_mul (standardAction T)]
    rfl
  map_zero' := by
    rw [map_zero (WeylAlgebra.transposeHom k ι), unop_zero, map_zero (standardAction T)]
    ext; simp
  map_add' a b := by
    rw [map_add (WeylAlgebra.transposeHom k ι), unop_add, map_add (standardAction T)]
    ext; simp
  commutes' c := by
    rw [AlgHom.commutes, MulOpposite.algebraMap_apply, unop_op, AlgHom.commutes]
    refine LinearMap.ext fun φ => LinearMap.ext fun g => ?_
    simp [Module.algebraMap_end_apply, LinearMap.dualMap_apply, -MvPolynomial.algebraMap_eq]

/-- The transpose fixes the coordinates. -/
theorem transpose_X (i : ι) :
    unop (WeylAlgebra.transposeHom k ι (WeylAlgebra.X i)) = WeylAlgebra.X i := by
  simp [WeylAlgebra.transposeHom, WeylAlgebra.X]

/-- The transpose changes the sign of the derivations. -/
theorem transpose_D (i : ι) :
    unop (WeylAlgebra.transposeHom k ι (WeylAlgebra.D i)) = -WeylAlgebra.D i := by
  simp [WeylAlgebra.transposeHom, WeylAlgebra.D]

/-- The pairing intertwines the standard module with the dual of the complementary one. -/
theorem pairing_standardAction (S : ι → Bool) (a : WeylAlgebra k ι) (f : MvPolynomial ι k) :
    pairing (standardAction S a f) = dualAction (fun i => !S i) a (pairing f) := by
  induction a using induction_left generalizing f with
  | one => simp
  | add a b ha hb => simp [ha, hb]
  | smul c a ha => simp [ha]
  | X i a ha =>
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ← ha]
    refine LinearMap.ext fun g => ?_
    change _ = pairing _ (standardAction (fun i => !S i)
      (unop (WeylAlgebra.transposeHom k ι (WeylAlgebra.X i))) g)
    rw [transpose_X, standardAction_X, standardAction_X]
    cases S i <;> simp [standardX, pairing_X_mul, pairing_pderiv]
  | D i a ha =>
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ← ha]
    refine LinearMap.ext fun g => ?_
    change _ = pairing _ (standardAction (fun i => !S i)
      (unop (WeylAlgebra.transposeHom k ι (WeylAlgebra.D i))) g)
    rw [transpose_D, map_neg, standardAction_D, standardAction_D]
    cases S i <;> simp [standardD, pairing_X_mul, pairing_pderiv]

section Bundled

/-- The standard module as an object. -/
def standardModule (S : ι → Bool) : ModuleCat.{max u v} (WeylAlgebra k ι) :=
  (ModuleCat.restrictScalars (standardAction S).toRingHom).obj
    (ModuleCat.of (Module.End k (MvPolynomial ι k)) (MvPolynomial ι k))

/-- The transposed standard module, a right module. -/
def transposedModule (T : ι → Bool) : ModuleCat.{max u v} (WeylAlgebra k ι)ᵐᵒᵖ :=
  (ModuleCat.restrictScalars
    ((standardAction T).comp (WeylAlgebra.principalAntiautomorphism k ι).toAlgHom).toRingHom).obj
    (ModuleCat.of (Module.End k (MvPolynomial ι k)) (MvPolynomial ι k))

/-- The dual of the transposed standard module, a left module. -/
def dualModule (T : ι → Bool) : ModuleCat.{max u v} (WeylAlgebra k ι) :=
  (ModuleCat.restrictScalars (dualAction T).toRingHom).obj
    (ModuleCat.of (Module.End k (MvPolynomial ι k →ₗ[k] k)) (MvPolynomial ι k →ₗ[k] k))

/-- The pairing as a morphism from the standard module to the dual of the complementary one. -/
def pairingHom (S : ι → Bool) :
    standardModule (k := k) S ⟶ dualModule (k := k) fun i => !S i :=
  ModuleCat.ofHom (X := standardModule (k := k) S) (Y := dualModule (k := k) fun i => !S i)
    { toFun := fun f => pairing (k := k) (ι := ι) (show MvPolynomial ι k from f)
      map_add' := fun f g => map_add pairing (show MvPolynomial ι k from f) g
      map_smul' := fun a f => pairing_standardAction S a (show MvPolynomial ι k from f) }

end Bundled

end Monodromic.Weyl
