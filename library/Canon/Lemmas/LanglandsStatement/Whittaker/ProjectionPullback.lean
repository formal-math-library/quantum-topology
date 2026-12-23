import Canon.ClassicalLanglands.AffineDModule
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The Poincaré lemma along a projection of affine spaces

On the pullback of a D-module along the projection `𝔸^(n+1) → 𝔸^n` forgetting the coordinate `X_0`
the derivation `∂_0` is surjective and its kernel is the module that was pulled back, in
characteristic zero: integration in `X_0` from `0` is a section, and `x - ∫ ∂_0 x` is the value at
`X_0 = 0`. The other derivations act on that kernel as on the module. This is the one-variable
step of the homotopy invariance of de Rham cohomology.

## Main results

* `AffineDModule.pullbackDel_zero_surjective`: surjectivity.
* `AffineDModule.pullbackSectionHom_injective`, `AffineDModule.pullbackDel_zero_eq_zero_iff`: the
  kernel.
* `AffineDModule.pullbackDel_succ_pullbackSectionHom`: the other derivations on the kernel.
-/

noncomputable section

open MvPolynomial

universe u

namespace AffineDModule

variable {k : Type u} [Field k] {n : ℕ}

/-- The projection `𝔸^(n+1) → 𝔸^n` forgetting the first coordinate. -/
abbrev projection (j : Fin n) : MvPolynomial (Fin (n + 1)) k := MvPolynomial.X j.succ

/-- Integration in the first variable from `0`. -/
def integralZero : MvPolynomial (Fin (n + 1)) k →ₗ[k] MvPolynomial (Fin (n + 1)) k :=
  (basisMonomials (Fin (n + 1)) k).constr k fun s ↦
    monomial (s + Finsupp.single 0 1) ((s 0 : k) + 1)⁻¹

@[simp] theorem integralZero_monomial (s : Fin (n + 1) →₀ ℕ) (a : k) :
    integralZero (monomial s a) = monomial (s + Finsupp.single 0 1) (a * ((s 0 : k) + 1)⁻¹) := by
  have : monomial s a = a • basisMonomials (Fin (n + 1)) k s := by
    simp [smul_monomial]
  rw [this, map_smul, integralZero, Module.Basis.constr_basis, smul_monomial, smul_eq_mul]

theorem pderiv_zero_integralZero [CharZero k] (p : MvPolynomial (Fin (n + 1)) k) :
    pderiv 0 (integralZero p) = p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [integralZero_monomial, pderiv_monomial, Finsupp.add_apply, Finsupp.single_eq_same,
      add_tsub_cancel_right, Nat.cast_add, Nat.cast_one, mul_assoc,
      inv_mul_cancel₀ (Nat.cast_add_one_ne_zero _), mul_one]
  | add p q hp hq => rw [map_add, map_add, hp, hq]

/-- Polynomials in the other variables commute with integration in the first. -/
theorem integralZero_aeval_mul (q : MvPolynomial (Fin n) k) (p : MvPolynomial (Fin (n + 1)) k) :
    integralZero (aeval projection q * p) = aeval projection q * integralZero p := by
  induction q using MvPolynomial.induction_on generalizing p with
  | C a => rw [aeval_C, ← Algebra.smul_def, map_smul, ← Algebra.smul_def]
  | add q q' hq hq' => simp only [map_add, add_mul, hq, hq']
  | mul_X q j hq =>
    rw [map_mul (aeval projection), aeval_X, mul_assoc, hq, mul_assoc]
    congr 1
    induction p using MvPolynomial.induction_on' with
    | monomial s a =>
      rw [integralZero_monomial, show (projection j : MvPolynomial (Fin (n + 1)) k) =
        monomial (Finsupp.single j.succ 1) 1 from rfl, monomial_mul, monomial_mul,
        integralZero_monomial, Finsupp.add_apply,
        Finsupp.single_eq_of_ne (Fin.succ_ne_zero j).symm, zero_add, one_mul, one_mul, add_assoc]
    | add p p' hp hp' => simp only [map_add, mul_add, hp, hp']

/-- The value at `X_0 = 0`. -/
abbrev restrictZero : MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin n) k :=
  aeval (Fin.cases 0 X)

theorem integralZero_pderiv_zero_add [CharZero k] (p : MvPolynomial (Fin (n + 1)) k) :
    integralZero (pderiv 0 p) + aeval projection (restrictZero p) = p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [pderiv_monomial, integralZero_monomial, aeval_monomial]
    rcases Nat.eq_zero_or_pos (s 0) with hs | hs
    · rw [hs, Nat.cast_zero, mul_zero, zero_mul, monomial_zero, zero_add, map_mul, AlgHom.commutes,
        map_finsuppProd, monomial_eq]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      induction i using Fin.cases with
      | zero => exact absurd hs (Finsupp.mem_support_iff.1 hi)
      | succ i => simp [projection]
    · have hprod : (s.prod fun i m ↦ (Fin.cases 0 X i : MvPolynomial (Fin n) k) ^ m) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hs.ne') (by simp [hs.ne'])
      rw [hprod, mul_zero, map_zero (aeval projection), add_zero,
        tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.succ_le_of_lt hs)), Finsupp.tsub_apply,
        Finsupp.single_eq_same, Nat.cast_sub (Nat.succ_le_of_lt hs), Nat.cast_one, sub_add_cancel,
        mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hs.ne'), mul_one]
  | add p q hp hq =>
    simp only [map_add]
    rw [add_add_add_comm, hp, hq]

variable (M : ModuleCat.{u} (WeylAlgebra k (Fin n)))

/-- The inverse image of sections along the projection. -/
def pullbackSectionHom : functions M →+ pullbackFunctions (projection (k := k)) M where
  toFun m := pullbackTmul projection M 1 m
  map_zero' := pullbackTmul_zero _ _ _
  map_add' := pullbackTmul_add _ _ _

/-- The value at `X_0 = 0` of a section of the pullback. -/
def pullbackRestrictZero : pullbackFunctions (projection (k := k)) M →+ functions M :=
  letI := (MvPolynomial.aeval (R := k) (projection (k := k) (n := n))).toRingHom.toAlgebra
  TensorProduct.liftAddHom
    { toFun := fun p ↦ (AddMonoidHom.mk' (fun m ↦ restrictZero p • m) fun _ _ ↦ smul_add _ _ _)
      map_zero' := by ext m; simp
      map_add' := fun p q ↦ AddMonoidHom.ext fun m ↦ by
        show restrictZero (p + q) • m = restrictZero p • m + restrictZero q • m
        rw [map_add, add_smul] }
    fun q p m ↦ by
      show restrictZero (aeval projection q * p) • m = restrictZero p • q • m
      rw [map_mul, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, ← mul_smul,
        mul_comm (restrictZero p)]
      simp [projection, aeval_X_left_apply]
      rfl

@[simp] theorem pullbackRestrictZero_tmul (p : MvPolynomial (Fin (n + 1)) k) (m : functions M) :
    pullbackRestrictZero M (pullbackTmul projection M p m) = restrictZero p • m :=
  rfl

/-- The inverse image of sections is injective. -/
theorem pullbackSectionHom_injective : Function.Injective (pullbackSectionHom M) :=
  Function.LeftInverse.injective (g := pullbackRestrictZero M) fun m ↦ by
    show pullbackRestrictZero M (pullbackTmul projection M 1 m) = m
    simp

/-- Integration of sections in the first variable. -/
def pullbackIntegralZero :
    pullbackFunctions (projection (k := k)) M →+ pullbackFunctions (projection (k := k)) M :=
  letI := (MvPolynomial.aeval (R := k) (projection (k := k) (n := n))).toRingHom.toAlgebra
  TensorProduct.liftAddHom
    { toFun := fun p ↦ (AddMonoidHom.mk' (fun m ↦ pullbackTmul projection M (integralZero p) m)
        fun _ _ ↦ pullbackTmul_add _ _ _ _ _)
      map_zero' := by ext m; simp
      map_add' := fun p q ↦ by ext m; simp }
    fun q p m ↦ by
      show pullbackTmul projection M (integralZero (aeval projection q * p)) m =
        pullbackTmul projection M (integralZero p) (q • m)
      rw [pullbackTmul_smul, integralZero_aeval_mul]

@[simp] theorem pullbackIntegralZero_tmul (p : MvPolynomial (Fin (n + 1)) k) (m : functions M) :
    pullbackIntegralZero M (pullbackTmul projection M p m) =
      pullbackTmul projection M (integralZero p) m :=
  rfl

theorem pullbackDel_zero_tmul (p : MvPolynomial (Fin (n + 1)) k) (m : functions M) :
    pullbackDel projection M 0 (pullbackTmul projection M p m) =
      pullbackTmul projection M (pderiv 0 p) m := by
  simp [projection, pderiv_X_of_ne (Fin.succ_ne_zero _)]

theorem pullbackDel_zero_pullbackIntegralZero [CharZero k] (x : pullbackFunctions (projection (k := k)) M) :
    pullbackDel projection M 0 (pullbackIntegralZero M x) = x := by
  induction x using pullback_induction with
  | zero => simp
  | tmul p m => rw [pullbackIntegralZero_tmul, pullbackDel_zero_tmul, pderiv_zero_integralZero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The derivation along the forgotten coordinate is surjective on a pullback. -/
theorem pullbackDel_zero_surjective [CharZero k] :
    Function.Surjective (pullbackDel (projection (k := k)) M 0) :=
  fun x ↦ ⟨_, pullbackDel_zero_pullbackIntegralZero M x⟩

theorem pullbackIntegralZero_pullbackDel_zero_add [CharZero k]
    (x : pullbackFunctions (projection (k := k)) M) :
    pullbackIntegralZero M (pullbackDel projection M 0 x) +
      pullbackSectionHom M (pullbackRestrictZero M x) = x := by
  induction x using pullback_induction with
  | zero => simp
  | tmul p m =>
    rw [pullbackDel_zero_tmul, pullbackIntegralZero_tmul, pullbackRestrictZero_tmul]
    show _ + pullbackTmul projection M 1 _ = _
    rw [pullbackTmul_smul, mul_one, ← add_pullbackTmul, integralZero_pderiv_zero_add]
  | add x y hx hy => simp only [map_add]; rw [add_add_add_comm, hx, hy]

/-- The horizontal sections along the forgotten coordinate are the inverse images of sections. -/
theorem pullbackDel_zero_eq_zero_iff [CharZero k] (x : pullbackFunctions (projection (k := k)) M) :
    pullbackDel projection M 0 x = 0 ↔ x ∈ (pullbackSectionHom M).range := by
  refine ⟨fun h ↦ ⟨pullbackRestrictZero M x, ?_⟩, fun ⟨m, hm⟩ ↦ ?_⟩
  · simpa [h] using pullbackIntegralZero_pullbackDel_zero_add M x
  · rw [← hm]
    show pullbackDel projection M 0 (pullbackTmul projection M 1 m) = 0
    rw [pullbackDel_zero_tmul, pderiv_one, zero_pullbackTmul]

/-- The other derivations act on inverse images as on the sections. -/
theorem pullbackDel_succ_pullbackSectionHom (i : Fin n) (m : functions M) :
    pullbackDel projection M i.succ (pullbackSectionHom M m) =
      pullbackSectionHom M (del M i m) := by
  show pullbackDel projection M i.succ (pullbackTmul projection M 1 m) =
    pullbackTmul projection M 1 (del M i m)
  classical
  rw [pullbackDel_tmul, pderiv_one, zero_pullbackTmul, zero_add, Finset.sum_eq_single i]
  · simp [projection]
  · intro j _ hj
    simp [projection, pderiv_X_of_ne fun e => hj (Fin.succ_injective _ e)]
  · simp

end AffineDModule

end
