/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.WeightedCech

/-!
# Values of the sections of a module with weights

The elements of a module over the polynomials in the indices of a cover may have values at points at
which the indices are numbers.  Where these numbers are not zero the sections over an intersection
have values too.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LocalizedCech.WeightedModule.exists_localValue`: the values of the sections.
* `LocalizedCech.nonempty_subquotient_equiv`: subquotients with the same image.
-/

noncomputable section

open MvPolynomial

namespace LocalizedCech

/-- Two subquotients that injective maps to a third space carry to the same subspaces agree. -/
theorem nonempty_subquotient_equiv {A B C : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] [AddCommGroup C] [Module ℂ C] {f : A →ₗ[ℂ] C} {g : B →ₗ[ℂ] C}
    (hf : Function.Injective f) (hg : Function.Injective g) {Z N : Submodule ℂ A}
    {Z' N' : Submodule ℂ B} (hZ : Z.map f = Z'.map g) (hN : N.map f = N'.map g) :
    Nonempty ((Z ⧸ N.submoduleOf Z) ≃ₗ[ℂ] (Z' ⧸ N'.submoduleOf Z')) := by
  let e : Z ≃ₗ[ℂ] Z' := (Submodule.equivMapOfInjective f hf Z).trans
    ((LinearEquiv.ofEq _ _ hZ).trans (Submodule.equivMapOfInjective g hg Z').symm)
  have he : ∀ x : Z, g (e x) = f x := fun x => by
    have h := (Submodule.equivMapOfInjective g hg Z').apply_symm_apply
      (LinearEquiv.ofEq _ _ hZ (Submodule.equivMapOfInjective f hf Z x))
    exact congrArg Subtype.val h
  refine ⟨Submodule.Quotient.equiv _ _ e (Submodule.ext fun y => ?_)⟩
  simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y', hy', h⟩ := (hN ▸ Submodule.mem_map_of_mem hx : f x ∈ N'.map g)
    exact hg (h.trans (he x).symm) ▸ hy'
  · intro hy
    obtain ⟨x, hx, h⟩ := (hN.symm ▸ Submodule.mem_map_of_mem hy : g y ∈ N.map f)
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    have h' := he (e.symm y)
    rw [e.apply_symm_apply, ← h] at h'
    rwa [← hf h']

namespace WeightedModule

variable {ι : Type} {Γ : Type*} [CommMonoid Γ] {χ : ι → Γ →* ℂˣ} {δ : Γ →* ℂˣ}
  (M : WeightedModule χ δ) {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- **The values of sections.**  Values of the elements of a module at a point at which the indices
are numbers extend to the sections over an intersection that contains the point. -/
theorem exists_localValue {a : ι → ℂ} {v : M.carrier →ₗ[ℂ] E}
    (hv : ∀ i m, v ((X i : MvPolynomial ι ℂ) • m) = a i • v m) {J : Finset ι}
    (ha : ∏ i ∈ J, a i ≠ 0) :
    ∃ L : M.Local J →ₗ[ℂ] E, ∀ (k : ℕ) (m : M.carrier) (x : M.Local J),
      indexProd J ^ k • x = M.toLocal J m → (∏ i ∈ J, a i) ^ k • L x = v m := by
  let : Module (MvPolynomial ι ℂ) E := Module.compHom E (aeval a).toRingHom
  have hsmul : ∀ (p : MvPolynomial ι ℂ) (e : E), p • e = (aeval a p : ℂ) • e := fun _ _ => rfl
  have : IsScalarTower ℂ (MvPolynomial ι ℂ) E :=
    ⟨fun c p e => by simp only [hsmul, map_smul, smul_eq_mul, mul_smul]⟩
  have hprod : (aeval a (indexProd J) : ℂ) = ∏ i ∈ J, a i := by simp [indexProd]
  let v' : M.carrier →ₗ[MvPolynomial ι ℂ] E :=
    { toFun := v
      map_add' := map_add v
      map_smul' := fun p m => by
        simp only [RingHom.id_apply, hsmul]
        induction p using MvPolynomial.induction_on generalizing m with
        | C c =>
          rw [show (C c : MvPolynomial ι ℂ) = algebraMap ℂ _ c from rfl, algebraMap_smul, map_smul]
          simp
        | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, add_smul]
        | mul_X p i hp => rw [mul_smul, hp, hv, map_mul, aeval_X, mul_smul] }
  have hunit : ∀ x : Submonoid.powers (indexProd J),
      IsUnit (algebraMap (MvPolynomial ι ℂ) (Module.End (MvPolynomial ι ℂ) E) x) := by
    rintro ⟨_, k, rfl⟩
    refine (Module.End.isUnit_iff _).2 ⟨fun x y h => ?_, fun y => ?_⟩
    · have h' : indexProd J ^ k • x = indexProd J ^ k • y := h
      rw [hsmul, hsmul, map_pow, hprod] at h'
      exact smul_right_injective E (pow_ne_zero k ha) h'
    · refine ⟨((∏ i ∈ J, a i) ^ k)⁻¹ • y, ?_⟩
      show (indexProd J ^ k) • (((∏ i ∈ J, a i) ^ k)⁻¹ • y) = y
      rw [hsmul, map_pow, hprod, smul_smul, mul_inv_cancel₀ (pow_ne_zero k ha), one_smul]
  refine ⟨(IsLocalizedModule.lift (Submonoid.powers (indexProd J)) (M.toLocal J) v'
    hunit).restrictScalars ℂ, fun k m x hx => ?_⟩
  have h := congrArg
    (IsLocalizedModule.lift (Submonoid.powers (indexProd J)) (M.toLocal J) v' hunit) hx
  rw [map_smul, IsLocalizedModule.lift_apply, hsmul, map_pow, hprod] at h
  exact h

end WeightedModule

end LocalizedCech
