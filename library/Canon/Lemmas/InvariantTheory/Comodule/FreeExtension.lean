import Canon.Lemmas.InvariantTheory.Comodule.Basic

/-!
# Comodules from maps to free extensions

An action of an affine monoid on a module is a map to the functions on the monoid with values in the
module.  If these functions are only given as a free extension `M₂` of the module, and those on the
square of the monoid as an extension `M₃`, then such a map still gives a comodule.

## Main definitions and results

* `HopfAlgebra.multiples`: the multiples of the values of a map.
* `HopfAlgebra.exists_rightComodule`: comodules from maps to free extensions.
-/

noncomputable section

open TensorProduct Coalgebra

namespace HopfAlgebra

/-- The multiples of the values of a map. -/
def multiples {k A N N' : Type*} [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup N]
    [Module k N] [AddCommGroup N'] [Module k N'] [Module A N'] [IsScalarTower k A N']
    (c : N →ₗ[k] N') : N ⊗[k] A →ₗ[k] N' :=
  TensorProduct.lift ((Algebra.lsmul k k N' : A →ₐ[k] _).toLinearMap.flip ∘ₗ c)

@[simp]
theorem multiples_tmul {k A N N' : Type*} [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup N]
    [Module k N] [AddCommGroup N'] [Module k N'] [Module A N'] [IsScalarTower k A N']
    (c : N →ₗ[k] N') (x : N) (a : A) : multiples c (x ⊗ₜ[k] a) = a • c x := rfl

variable {k H M M₂ M₃ : Type*} [CommRing k] [CommRing H] [Bialgebra k H] [AddCommGroup M]
  [Module k M] [AddCommGroup M₂] [Module k M₂] [Module H M₂] [IsScalarTower k H M₂]
  [AddCommGroup M₃] [Module k M₃] [Module (H ⊗[k] H) M₃] [IsScalarTower k (H ⊗[k] H) M₃]

/-- **A comodule from maps to free extensions**: `M₂` and `M₃` are the functions on the monoid and
its square with values in `M`, and `e` is an action. -/
theorem exists_rightComodule {c e : M →ₗ[k] M₂} {c₂ a d : M₂ →ₗ[k] M₃} {r : M₂ →ₗ[k] M}
    (hc : Function.Bijective (multiples (A := H) c))
    (hc₂ : Function.Injective (multiples (A := H ⊗[k] H) (c₂ ∘ₗ c)))
    (hc₂' : ∀ (h : H) x, c₂ (h • x) = (h ⊗ₜ[k] (1 : H)) • c₂ x)
    (ha : ∀ (h : H) x, a (h • x) = ((1 : H) ⊗ₜ[k] h) • a x) (hac : a ∘ₗ c = c₂ ∘ₗ e)
    (hd : ∀ (h : H) x, d (h • x) = comul (R := k) h • d x) (hdc : d ∘ₗ c = c₂ ∘ₗ c)
    (had : a ∘ₗ e = d ∘ₗ e) (hr : ∀ (h : H) x, r (h • x) = counit (R := k) h • r x)
    (hrc : r ∘ₗ c = LinearMap.id) (hre : r ∘ₗ e = LinearMap.id) :
    ∃ ρ : RightComodule k H M, ∀ x, multiples c (ρ.coact x) = e x := by
  let m := LinearEquiv.ofBijective (multiples (A := H) c) hc
  let ρ : M →ₗ[k] M ⊗[k] H := m.symm.toLinearMap ∘ₗ e
  have hρ (x : M) : multiples c (ρ x) = e x := m.apply_symm_apply (e x)
  have h₁ (x : M) (h : H) (y : M ⊗[k] H) : multiples (A := H ⊗[k] H) (c₂ ∘ₗ c)
      (TensorProduct.assoc k M H H (y ⊗ₜ h)) = ((1 : H) ⊗ₜ[k] h) • c₂ (multiples c y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul x g => simp [hc₂', smul_smul]
    | add y z hy hz => simp only [add_tmul, map_add, hy, hz, smul_add]
  refine ⟨⟨ρ, LinearMap.ext fun x => hc₂ ?_, LinearMap.ext fun x => ?_⟩, hρ⟩
  · have h₂ (y : M ⊗[k] H) : multiples (A := H ⊗[k] H) (c₂ ∘ₗ c)
        (TensorProduct.assoc k M H H (ρ.rTensor H y)) = a (multiples c y) := by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul x h =>
        rw [LinearMap.rTensor_tmul, h₁ x, hρ, multiples_tmul, ha]
        exact congrArg _ (LinearMap.congr_fun hac x).symm
      | add y z hy hz => simp only [map_add, hy, hz]
    have h₃ (y : M ⊗[k] H) : multiples (A := H ⊗[k] H) (c₂ ∘ₗ c)
        ((comul (R := k) (A := H)).lTensor M y) = d (multiples c y) := by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul x h =>
        rw [LinearMap.lTensor_tmul, multiples_tmul, multiples_tmul, hd]
        exact congrArg _ (LinearMap.congr_fun hdc x).symm
      | add y z hy hz => simp only [map_add, hy, hz]
    refine (h₂ (ρ x)).trans (Eq.trans ?_ (h₃ (ρ x)).symm)
    rw [hρ]
    exact LinearMap.congr_fun had x
  · have h₂ (y : M ⊗[k] H) : TensorProduct.rid k M ((counit (R := k) (A := H)).lTensor M y) =
        r (multiples c y) := by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul x h =>
        rw [LinearMap.lTensor_tmul, multiples_tmul, hr, TensorProduct.rid_tmul]
        exact congrArg _ (LinearMap.congr_fun hrc x).symm
      | add y z hy hz => simp only [map_add, hy, hz]
    refine (h₂ (ρ x)).trans ?_
    rw [hρ]
    exact LinearMap.congr_fun hre x

end HopfAlgebra

end
