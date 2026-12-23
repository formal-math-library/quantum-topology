import Canon.Hopf.DualHopfAlgebra
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.GeneralLinear.Monomials
import Mathlib.RingTheory.Bialgebra.Hom

/-!
# The group algebras of the Frobenius kernels of the general linear group

The dual of the coordinate algebra of a Frobenius kernel is a finite-dimensional Hopf algebra.
A homomorphism of finite-dimensional bialgebras has a transpose between the duals, which is
surjective when the homomorphism is injective and the other way round.

## Main definitions

* `GarsideBaxter.FiniteGeneration.dualMap`: the transpose of a homomorphism of bialgebras.
* `GarsideBaxter.FiniteGeneration.GeneralLinear.Distribution k ι p r`: the dual of the
  coordinate algebra.
-/

noncomputable section

open Coalgebra
open scoped TensorProduct

namespace GarsideBaxter.FiniteGeneration

section DualMap

variable {k A B : Type*} [Field k] [Ring A] [Bialgebra k A] [FiniteDimensional k A]
  [Ring B] [Bialgebra k B] [FiniteDimensional k B]

/-- The transpose of a homomorphism of bialgebras as a linear map. -/
def dualLinearMap (f : A →ₐc[k] B) : Hopf.Dual k B →ₗ[k] Hopf.Dual k A :=
  (Hopf.Dual.linearEquiv k A).symm.toLinearMap ∘ₗ (f : A →ₗ[k] B).dualMap ∘ₗ
    (Hopf.Dual.linearEquiv k B).toLinearMap

omit [FiniteDimensional k A] [FiniteDimensional k B] in
/-- The values of the transpose. -/
theorem dualLinearMap_apply (f : A →ₐc[k] B) (φ : Hopf.Dual k B) (a : A) :
    dualLinearMap f φ a = φ (f a) := rfl

omit [FiniteDimensional k A] [FiniteDimensional k B] in
/-- The transpose of a homomorphism of bialgebras is multiplicative. -/
theorem dualLinearMap_mul (f : A →ₐc[k] B) (φ ψ : Hopf.Dual k B) :
    dualLinearMap f (φ * ψ) = dualLinearMap f φ * dualLinearMap f ψ := by
  refine Hopf.Dual.ext fun a => ?_
  have h := ((ℛ k a).induced f).eq
  rw [dualLinearMap_apply, Hopf.Dual.mul_apply φ ψ _ _ _ h.symm,
    Hopf.Dual.mul_apply _ _ _ _ _ (ℛ k a).eq.symm]
  rfl

/-- **The transpose of a homomorphism of bialgebras.** -/
def dualMap (f : A →ₐc[k] B) : Hopf.Dual k B →ₐc[k] Hopf.Dual k A :=
  BialgHom.ofAlgHom
    (AlgHom.ofLinearMap (dualLinearMap f)
      (Hopf.Dual.ext fun a => by
        rw [dualLinearMap_apply, Hopf.Dual.one_apply, Hopf.Dual.one_apply,
          CoalgHomClass.counit_comp_apply])
      (dualLinearMap_mul f))
    (AlgHom.ext fun φ => congrArg φ (map_one f))
    (AlgHom.ext fun φ => Hopf.Dual.tensor_ext fun x y => by
      have h : ∀ t : Hopf.Dual k B ⊗[k] Hopf.Dual k B,
          Hopf.Dual.dualDistrib k A (TensorProduct.map (dualLinearMap f) (dualLinearMap f) t)
            (x ⊗ₜ y) = Hopf.Dual.dualDistrib k B t (f x ⊗ₜ f y) := fun t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp [dualLinearMap_apply]
        | add s t hs ht => simp [map_add, hs, ht]
      refine (h (comul φ)).trans ?_
      refine (Hopf.Dual.dualDistrib_comul_tmul k B φ _ _).trans ?_
      rw [← map_mul]
      exact (Hopf.Dual.dualDistrib_comul_tmul k A (dualLinearMap f φ) x y).symm)

/-- The values of the transpose homomorphism. -/
@[simp]
theorem dualMap_apply (f : A →ₐc[k] B) (φ : Hopf.Dual k B) (a : A) :
    dualMap f φ a = φ (f a) := rfl

/-- The transpose of a surjection is injective. -/
theorem dualMap_injective {f : A →ₐc[k] B} (hf : Function.Surjective f) :
    Function.Injective (dualMap f) := fun φ ψ h => Hopf.Dual.ext fun b => by
  obtain ⟨a, rfl⟩ := hf b
  exact DFunLike.congr_fun h a

/-- The transpose of an injection is surjective. -/
theorem dualMap_surjective {f : A →ₐc[k] B} (hf : Function.Injective f) :
    Function.Surjective (dualMap f) := fun φ => by
  obtain ⟨ψ, hψ⟩ := LinearMap.dualMap_surjective_of_injective (f := (f : A →ₗ[k] B)) hf
    (Hopf.Dual.linearEquiv k A φ)
  exact ⟨(Hopf.Dual.linearEquiv k B).symm ψ, Hopf.Dual.ext fun a => LinearMap.congr_fun hψ a⟩

/-- The dual has the dimension of the algebra. -/
theorem finrank_dual (A : Type*) [AddCommGroup A] [Module k A] :
    Module.finrank k (Hopf.Dual k A) = Module.finrank k A :=
  (Hopf.Dual.linearEquiv k A).finrank_eq.trans Subspace.dual_finrank_eq

end DualMap

namespace GeneralLinear

universe u

variable (k : Type u) [Field k] (ι : Type) [Fintype ι] [DecidableEq ι] (p r : ℕ) [Fact p.Prime]
  [CharP k p]

/-- The group algebra of the `r`th Frobenius kernel of the general linear group: the dual of its
coordinate algebra. -/
abbrev Distribution : Type u :=
  Hopf.Dual k (Coordinate k ι p r)

omit [DecidableEq ι] [Fact p.Prime] [CharP k p] in
/-- The dimension of the group algebra. -/
theorem finrank_distribution :
    Module.finrank k (Distribution k ι p r) = (p ^ r) ^ Fintype.card (ι × ι) :=
  (finrank_dual _).trans Coordinate.finrank_eq

end GeneralLinear

end GarsideBaxter.FiniteGeneration
