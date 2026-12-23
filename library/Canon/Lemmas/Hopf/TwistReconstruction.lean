/-
A natural endomorphism of the identity functor on the finite-dimensional representations of a
finite-dimensional algebra is the action of a central element; for a Hopf algebra the ribbon
laws on the regular representation make that element a ribbon element.
-/
import Canon.Lemmas.Hopf.FDRepSemisimple
import Canon.Lemmas.Hopf.RepBraiding
import Canon.Lemmas.Hopf.Ribbon

/-!
# From a ribbon structure on the representations back to a ribbon element

Let `A` be a finite-dimensional algebra over a field `k`.  A natural endomorphism `η` of the
identity functor of `Hopf.FDRep k A` is determined by its component at the regular
representation, which is the multiplication by a central element `Hopf.FDRep.natElem η`; the
component at every representation is the action of that element.

For a Hopf algebra with a universal R-matrix `R` the two laws of a ribbon structure, read on the
regular representation, are the two identities `Δ(z) = (z ⊗ z) R₂₁ R` and `S(z) = z`; for an
invertible central `z` they say that `z⁻¹` is a ribbon element.

## Main results

* `Hopf.FDRep.app_val`: a natural endomorphism of the identity acts as `natElem η`.
* `Hopf.FDRep.natElem_central`, `Hopf.FDRep.natElem_comp`, `Hopf.FDRep.isUnit_natElem_hom`.
* `Hopf.FDRep.comul_eq_of_tensorRep_regular`, `Hopf.FDRep.antipode_eq_of_dualRep_regular`.
* `Hopf.IsUniversalRMatrix.isRibbonElement_inverse_of_regular`: the ribbon element.
-/

namespace Hopf

universe u v

open CategoryTheory TensorProduct HopfAlgebra

namespace FDRep

section Algebra

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A] [Module.Finite k A]

/-- The element of a finite-dimensional algebra through which a natural endomorphism of the
identity functor of its finite-dimensional representations acts: the image of `1` under the
component at the regular representation. -/
noncomputable def natElem (η : 𝟭 (FDRep k A) ⟶ 𝟭 (FDRep k A)) : A :=
  (regularEquiv k A).symm ((η.app (regular k A)).1 (regularEquiv k A 1))

/-- A natural endomorphism of the identity functor acts on every vector of every
representation as the element `natElem η`. -/
theorem app_val_apply (η : 𝟭 (FDRep k A) ⟶ 𝟭 (FDRep k A)) (M : FDRep k A) (m : M.V) :
    (η.app M).1 m = M.ρ (natElem η) m := by
  have hf : ((homRegularEquiv M).symm m).1 (regularEquiv k A 1) = m :=
    (homRegularEquiv M).apply_symm_apply m
  have h := congrArg (fun f : regular k A ⟶ M => f.1 (regularEquiv k A 1))
    (η.naturality ((homRegularEquiv M).symm m))
  change (η.app M).1 (((homRegularEquiv M).symm m).1 (regularEquiv k A 1)) =
    M.ρ (natElem η) m at h
  rwa [hf] at h

/-- A natural endomorphism of the identity functor is, on every representation, the action of
the element `natElem η`. -/
theorem app_val (η : 𝟭 (FDRep k A) ⟶ 𝟭 (FDRep k A)) (M : FDRep k A) :
    (η.app M).1 = M.ρ (natElem η) :=
  LinearMap.ext (app_val_apply η M)

/-- In coordinates, the component at the regular representation sends `1` to `natElem η`. -/
theorem regularEquiv_natElem (η : 𝟭 (FDRep k A) ⟶ 𝟭 (FDRep k A)) :
    regularEquiv k A (natElem η) = (η.app (regular k A)).1 (regularEquiv k A 1) :=
  (regularEquiv k A).apply_symm_apply _

/-- The element of a natural endomorphism of the identity functor is central. -/
theorem natElem_central (η : 𝟭 (FDRep k A) ⟶ 𝟭 (FDRep k A)) (a : A) :
    natElem η * a = a * natElem η := by
  have h1 := app_val_apply η (regular k A) (regularEquiv k A a)
  rw [regular_ρ_apply] at h1
  have h2 : (η.app (regular k A)).1 ((regular k A).ρ a (regularEquiv k A 1)) =
      (regular k A).ρ a ((η.app (regular k A)).1 (regularEquiv k A 1)) :=
    (η.app (regular k A)).2.apply a (regularEquiv k A 1)
  rw [regular_ρ_apply, mul_one, ← regularEquiv_natElem, regular_ρ_apply] at h2
  exact (regularEquiv k A).injective (h1.symm.trans h2)

/-- The element of a composite is the product of the elements. -/
theorem natElem_comp (η η' : 𝟭 (FDRep k A) ⟶ 𝟭 (FDRep k A)) :
    natElem (η ≫ η') = natElem η' * natElem η := by
  apply (regularEquiv k A).injective
  rw [regularEquiv_natElem]
  change (η'.app (regular k A)).1 ((η.app (regular k A)).1 (regularEquiv k A 1)) = _
  rw [← regularEquiv_natElem, app_val_apply, regular_ρ_apply]

/-- The element of the identity transformation is `1`. -/
theorem natElem_id : natElem (𝟙 (𝟭 (FDRep k A))) = 1 :=
  (regularEquiv k A).symm_apply_apply 1

/-- The element of an automorphism of the identity functor is invertible, its inverse being
the element of the inverse automorphism. -/
theorem natElem_hom_mul_natElem_inv (θ : 𝟭 (FDRep k A) ≅ 𝟭 (FDRep k A)) :
    natElem θ.hom * natElem θ.inv = 1 := by
  rw [← natElem_comp, θ.inv_hom_id, natElem_id]

/-- The element of the inverse of an automorphism of the identity functor is a left inverse of
the element of the automorphism. -/
theorem natElem_inv_mul_natElem_hom (θ : 𝟭 (FDRep k A) ≅ 𝟭 (FDRep k A)) :
    natElem θ.inv * natElem θ.hom = 1 := by
  rw [← natElem_comp, θ.hom_inv_id, natElem_id]

/-- The element of an automorphism of the identity functor is invertible. -/
theorem isUnit_natElem_hom (θ : 𝟭 (FDRep k A) ≅ 𝟭 (FDRep k A)) : IsUnit (natElem θ.hom) :=
  ⟨⟨natElem θ.hom, natElem θ.inv, natElem_hom_mul_natElem_inv θ,
    natElem_inv_mul_natElem_hom θ⟩, rfl⟩

end Algebra

section HopfAlgebra

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A]
  {R : A ⊗[k] A} {z : A}

/-- The balancing identity on the tensor square of the regular representation gives the
coproduct: if `z` acts on it as the double braiding of the two-tensor `R` followed by the action
of `z` on the two factors, then `Δ(z) = (z ⊗ z) R₂₁ R`. -/
theorem comul_eq_of_tensorRep_regular
    (h : tensorRep (regular k A).ρ (regular k A).ρ z =
      TensorProduct.map ((regular k A).ρ z) ((regular k A).ρ z) ∘ₗ
        braidMap R (regular k A).ρ (regular k A).ρ ∘ₗ
          braidMap R (regular k A).ρ (regular k A).ρ) :
    Coalgebra.comul (R := k) z = (z ⊗ₜ[k] z) * (TensorProduct.comm k A A R * R) := by
  apply extTensorRep_regular_injective
  rw [← tensorRep_eq_extTensorRep, h, braidMap_comp_braidMap,
    map_mul (extTensorRep (regular k A).ρ (regular k A).ρ) (z ⊗ₜ[k] z), extTensorRep_tmul]
  rfl

/-- The compatibility with duals on the regular representation gives the antipode: if `z`
acts on the dual of the regular representation as the transpose of its action, then
`S(z) = z`. -/
theorem antipode_eq_of_dualRep_regular
    (h : dualRep (regular k A).ρ z = Module.Dual.transpose (R := k) ((regular k A).ρ z)) :
    antipode k z = z := by
  have h1 : (regular k A).ρ (antipode k z) (regularEquiv k A 1) -
      (regular k A).ρ z (regularEquiv k A 1) = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff k _).mp fun φ => ?_
    have h2 := congrArg (fun f : Module.End k (Module.Dual k (regular k A).V) =>
      f φ (regularEquiv k A 1)) h
    rw [map_sub, sub_eq_zero]
    exact h2
  rw [sub_eq_zero, regular_ρ_apply, regular_ρ_apply, mul_one, mul_one] at h1
  exact (regularEquiv k A).injective h1

end HopfAlgebra

end FDRep

section Reconstruction

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A]
  {R : A ⊗[k] A} {z : A}

/-- The ribbon element of a ribbon structure: if an invertible central element `z` of a
finite-dimensional Hopf algebra with universal R-matrix `R` satisfies the balancing identity
on the tensor square of the regular representation and acts on the dual of the regular
representation as the transpose of its action, then `z⁻¹` is a ribbon element for `R`. -/
theorem IsUniversalRMatrix.isRibbonElement_inverse_of_regular (hR : IsUniversalRMatrix k R)
    (hz : IsUnit z) (hc : ∀ x : A, z * x = x * z)
    (h1 : tensorRep (FDRep.regular k A).ρ (FDRep.regular k A).ρ z =
      TensorProduct.map ((FDRep.regular k A).ρ z) ((FDRep.regular k A).ρ z) ∘ₗ
        braidMap R (FDRep.regular k A).ρ (FDRep.regular k A).ρ ∘ₗ
          braidMap R (FDRep.regular k A).ρ (FDRep.regular k A).ρ)
    (h2 : dualRep (FDRep.regular k A).ρ z =
      Module.Dual.transpose (R := k) ((FDRep.regular k A).ρ z)) :
    IsRibbonElement k R (Ring.inverse z) := by
  have hΔ := FDRep.comul_eq_of_tensorRep_regular h1
  have hS := FDRep.antipode_eq_of_dualRep_regular h2
  have hzz : (z ⊗ₜ[k] z) * (Ring.inverse z ⊗ₜ[k] Ring.inverse z) = (1 : A ⊗[k] A) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Ring.mul_inverse_cancel z hz,
      Algebra.TensorProduct.one_def]
  refine hR.isRibbonElement_of_antipode_eq (IsUnit.ringInverse hz) (ringInverse_central hz hc)
    ?_ ?_
  · calc Coalgebra.comul (R := k) (Ring.inverse z) * (TensorProduct.comm k A A R * R)
        = Coalgebra.comul (R := k) (Ring.inverse z) * ((TensorProduct.comm k A A R * R) *
            ((z ⊗ₜ[k] z) * (Ring.inverse z ⊗ₜ[k] Ring.inverse z))) := by
          rw [hzz, mul_one]
      _ = Coalgebra.comul (R := k) (Ring.inverse z) * (((z ⊗ₜ[k] z) *
            (TensorProduct.comm k A A R * R)) * (Ring.inverse z ⊗ₜ[k] Ring.inverse z)) := by
          rw [tmul_self_central hc (TensorProduct.comm k A A R * R)]
          simp only [mul_assoc]
      _ = Ring.inverse z ⊗ₜ[k] Ring.inverse z := by
          rw [← hΔ, ← mul_assoc, ← Bialgebra.comul_mul, Ring.inverse_mul_cancel z hz,
            Bialgebra.comul_one, one_mul]
  · rw [antipode_ringInverse hz, hS]

end Reconstruction

end Hopf
