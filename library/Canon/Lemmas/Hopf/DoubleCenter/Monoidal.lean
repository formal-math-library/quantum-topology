/-
The tensor product and the braiding of representations of the Drinfeld double in terms of
half-braidings.
-/
import Canon.Hopf.FDRep.RMatrixBraiding
import Canon.Lemmas.Hopf.DoubleCenter.Functor

/-!
# Tensor products and the braiding

For representations `M`, `N` of the Drinfeld double of `H`, the half-braiding map of `M ⊗ N` is
the composite of those of `M` and of `N`, the one of the trivial representation is the flip, and
the braiding of the canonical R-matrix from `M ⊗ N` to `N ⊗ M` is the half-braiding map
`x ⊗ v ↦ ∑ eⁱ v ⊗ eᵢ x` of `N` at the restriction of `M`.

## Main results

* `Hopf.DoubleCenter.halfIso_tensorObj`, `Hopf.DoubleCenter.halfMap_trivial_tmul`.
* `Hopf.DoubleCenter.braidMap_rMatrix`.
-/

open TensorProduct
open scoped Coalgebra

noncomputable section

namespace Hopf

namespace DoubleCenter

universe u v

open CategoryTheory MonoidalCategory DrinfeldDouble FDRep

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The coproduct of a form in the coordinate forms: `Δ f = ∑ f (eᵢ eⱼ) eⁱ ⊗ eʲ`. -/
theorem dual_comul_eq_sum (f : Dual k H) :
    Dual.comul k H f = ∑ i, ∑ j, f (basisVec k H i * basisVec k H j) •
      (basisForm k H i ⊗ₜ[k] basisForm k H j) := by
  apply (Dual.dualDistribEquiv k H).injective
  refine TensorProduct.ext' fun a b => ?_
  change Dual.dualDistrib k H _ (a ⊗ₜ[k] b) = Dual.dualDistrib k H _ (a ⊗ₜ[k] b)
  rw [Dual.dualDistrib_comul_tmul]
  conv_lhs => rw [← sum_basisForm_smul_basisVec (k := k) a,
    ← sum_basisForm_smul_basisVec (k := k) b]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, Dual.dualDistrib_tmul, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The canonical element turns the coproduct of forms into the product of `H`:
`∑ Δ eᵢ* ⊗ eᵢ = ∑ (eⁱ ⊗ eʲ) ⊗ eᵢ eⱼ`, after any pair of linear maps. -/
theorem sum_comul_basisForm_tmul {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (ψ : Dual k H ⊗[k] Dual k H →ₗ[k] M) (χ : H →ₗ[k] N) :
    ∑ l, ψ (Dual.comul k H (basisForm k H l)) ⊗ₜ[k] χ (basisVec k H l) =
      ∑ i, ∑ j, ψ (basisForm k H i ⊗ₜ[k] basisForm k H j) ⊗ₜ[k]
        χ (basisVec k H i * basisVec k H j) := by
  have h : ∀ i j, ψ (basisForm k H i ⊗ₜ[k] basisForm k H j) ⊗ₜ[k]
        χ (basisVec k H i * basisVec k H j) =
      ∑ l, basisForm k H l (basisVec k H i * basisVec k H j) •
        (ψ (basisForm k H i ⊗ₜ[k] basisForm k H j) ⊗ₜ[k] χ (basisVec k H l)) := fun i j => by
    conv_lhs => rw [← sum_basisForm_smul_basisVec (k := k) (basisVec k H i * basisVec k H j)]
    simp only [map_sum, map_smul, tmul_sum, tmul_smul]
  simp only [h, dual_comul_eq_sum, map_sum, map_smul, sum_tmul, ← smul_tmul']
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- A linear form acts on a tensor product of representations of the double through the opposite
coproduct. -/
theorem tensorRep_inl {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (σ : DrinfeldDouble k H →ₐ[k] Module.End k V) (τ : DrinfeldDouble k H →ₐ[k] Module.End k W)
    (f : Dual k H) (v : V) (w : W) :
    tensorRep σ τ (inl k H f) (v ⊗ₜ[k] w) =
      TensorProduct.map (σ.toLinearMap.flip v ∘ₗ inl k H) (τ.toLinearMap.flip w ∘ₗ inl k H)
        (TensorProduct.comm k _ _ (Dual.comul k H f)) := by
  have h : ∀ z : DrinfeldDouble k H ⊗[k] DrinfeldDouble k H,
      extTensorRep σ τ z (v ⊗ₜ[k] w) =
        TensorProduct.map (σ.toLinearMap.flip v) (τ.toLinearMap.flip w) z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul a b =>
      rw [extTensorRep_tmul]
      rfl
  rw [tensorRep_eq_extTensorRep, comul_def, comul_inl, h,
    TensorProduct.map_comp, LinearMap.comp_apply]

/-- The half-braiding map of a tensor product of representations of the double on a pure
tensor. -/
theorem halfMap_tensor_tmul (M N : FDRep k (DrinfeldDouble k H)) (X : FDRep k H) (x : X.V)
    (m : M.V) (n : N.V) :
    halfMap (formRep (M ⊗ N)) X.ρ (x ⊗ₜ[k] (m ⊗ₜ[k] n)) =
      (TensorProduct.assoc k M.V N.V X.V).symm
        ((halfMap (formRep N) X.ρ).lTensor M.V (TensorProduct.assoc k M.V X.V N.V
          (halfMap (formRep M) X.ρ (x ⊗ₜ[k] m) ⊗ₜ[k] n))) := by
  rw [halfMap_tmul, halfMap_tmul, sum_tmul, map_sum, map_sum, map_sum]
  have hl : ∀ i, formRep (M ⊗ N) (basisForm k H i) (m ⊗ₜ[k] n) =
      ((TensorProduct.map (M.ρ.toLinearMap.flip m ∘ₗ inl k H)
        (N.ρ.toLinearMap.flip n ∘ₗ inl k H)) ∘ₗ (TensorProduct.comm k _ _).toLinearMap)
        (Dual.comul k H (basisForm k H i)) := fun i => tensorRep_inl M.ρ N.ρ _ m n
  refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg (· ⊗ₜ[k] _) (hl i)) ?_
  refine (sum_comul_basisForm_tmul _ (X.ρ.toLinearMap.flip x)).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, halfMap_tmul, tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.assoc_symm_tmul]
  simp only [LinearMap.flip_apply, AlgHom.toLinearMap_apply, map_mul, Module.End.mul_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul, TensorProduct.map_tmul]
  rfl

/-- The half-braiding map of the trivial representation of the double is the flip. -/
theorem halfMap_trivial_tmul (X : FDRep k H) (x : X.V) (r : k) :
    halfMap (formRep (𝟙_ (FDRep k (DrinfeldDouble k H)))) X.ρ (x ⊗ₜ[k] r) = r ⊗ₜ[k] x := by
  rw [halfMap_tmul]
  have h : ∀ i, formRep (𝟙_ (FDRep k (DrinfeldDouble k H))) (basisForm k H i) r =
      (basisForm k H i 1) • r := fun i => by
    change trivialRep k _ (inl k H (basisForm k H i)) r = _
    rw [trivialRep_apply]
    change (basisForm k H i 1 * Coalgebra.counit (R := k) (1 : H)) * r = _
    rw [Bialgebra.counit_one, mul_one, smul_eq_mul]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg (· ⊗ₜ[k] _) (h i)) ?_
  simp only [smul_tmul]
  refine (tmul_sum _ _ _).symm.trans (congrArg (r ⊗ₜ[k] ·) ?_)
  have e := congr(X.ρ $(sum_basisForm_smul_basisVec (k := k) (1 : H)) x)
  simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, map_one,
    Module.End.one_apply] using e

/-- The braiding of the canonical R-matrix is the half-braiding map. -/
theorem braidMap_rMatrix (M N : FDRep k (DrinfeldDouble k H)) :
    braidMap (rMatrix k H) M.ρ N.ρ = halfMap (formRep N) (restrictObj M).ρ := by
  refine TensorProduct.ext' fun m n => ?_
  rw [rMatrix_eq_sum k H (Module.finBasis k H), halfMap_tmul, braidMap, LinearMap.comp_apply,
    map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [extTensorRep_tmul]
  rfl

variable (M N : FDRep k (DrinfeldDouble k H))

/-- The restriction of a tensor product is the tensor product of the restrictions. -/
theorem restrictObj_tensor_ρ (h : H) :
    (restrictObj (M ⊗ N)).ρ h = (restrictObj M ⊗ restrictObj N).ρ h := by
  change tensorRep M.ρ N.ρ (inr k H h) =
    tensorRep (M.ρ.comp (inrAlgHom k H)) (N.ρ.comp (inrAlgHom k H)) h
  rw [tensorRep_eq_extTensorRep, tensorRep_eq_extTensorRep, comul_def, comul_inr,
    ← (ℛ k h).eq]
  simp only [map_sum, TensorProduct.map_tmul, extTensorRep_tmul]
  rfl

/-- The identification of the restriction of a tensor product with the tensor product of the
restrictions. -/
def restrictTensorIso : restrictObj M ⊗ restrictObj N ≅ restrictObj (M ⊗ N) :=
  FDRep.isoOfLinearEquiv (LinearEquiv.refl k _) fun h =>
    LinearMap.ext fun x => congr($((restrictObj_tensor_ρ M N h).symm) x)

/-- The half-braiding of a tensor product is the composite of the half-braidings. -/
theorem halfIso_tensorObj (X : FDRep k H) :
    X ◁ (restrictTensorIso M N).hom ≫ (halfIso (M ⊗ N) X).hom =
      (α_ X (restrictObj M) (restrictObj N)).inv ≫ (halfIso M X).hom ▷ restrictObj N ≫
        (α_ (restrictObj M) X (restrictObj N)).hom ≫ restrictObj M ◁ (halfIso N X).hom ≫
          (α_ (restrictObj M) (restrictObj N) X).inv ≫ (restrictTensorIso M N).hom ▷ X := by
  refine FDRep.hom_ext (TensorProduct.ext' fun x t => ?_)
  induction t using TensorProduct.induction_on with
  | zero => simp only [tmul_zero, map_zero]
  | add s t hs ht => simp only [tmul_add, map_add, hs, ht]
  | tmul m n =>
    refine (halfMap_tensor_tmul M N X x m n).trans ?_
    exact (congr($(TensorProduct.map_id) _)).symm

end DoubleCenter

end Hopf
