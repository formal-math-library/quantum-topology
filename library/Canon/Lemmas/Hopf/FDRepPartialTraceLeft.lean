/-
The two partial traces of an endomorphism of a tensor product of representations, in bases.
-/
import Canon.TensorCat.PartialTrace
import Canon.Lemmas.Hopf.FDRepPartialTrace

/-!
# Both partial traces of finite-dimensional representations in bases

Let `ψ` be an isomorphism from the identity to the double dual functor of the category of
finite-dimensional representations of a Hopf algebra.  The partial trace that closes the right
factor `W` uses the linear map `S` of `W` with `ψ_W = eval ∘ S`, the one that closes the left
factor `M` uses the linear map `T` of `M` with `ψ_M⁻¹ ∘ eval = T`.

* `Hopf.FDRep.partialTracePlus_val_apply`: `m ↦ ∑ i, (id ⊗ bᵢ* ∘ S) (f (m ⊗ bᵢ))`.
* `Hopf.FDRep.partialTraceMinus_val_apply`: `w ↦ ∑ i, (bᵢ* ⊗ id) (f (T bᵢ ⊗ w))`.
-/

open scoped TensorProduct

namespace Hopf

universe u v

open CategoryTheory MonoidalCategory

namespace FDRep

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]
  (ψ : 𝟭 (FDRep k A) ≅ doubleDualFunctor (FDRep k A))

/-- The partial trace over the right factor `W` in a basis `b` of `W`. -/
theorem partialTracePlus_val_apply {M W : FDRep k A} (S : Module.End k W.V)
    (hS : (ψ.hom.app W).1 = Module.Dual.eval k W.V ∘ₗ S) (f : M ⊗ W ⟶ M ⊗ W)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k W.V) (m : M.V) :
    (TensorCat.partialTracePlus ψ f).1 m =
      ∑ i, TensorProduct.rid k M.V
        (LinearMap.lTensor M.V (b.coord i ∘ₗ S) (f.1 (m ⊗ₜ[k] b i))) := by
  let R : (M ⊗ W) ⊗ (Wᘁ : FDRep k A) ⟶ M :=
    (α_ M W (Wᘁ : FDRep k A)).hom ≫ M ◁ ψ.hom.app W ▷ (Wᘁ : FDRep k A) ≫
      M ◁ ε_ (Wᘁ : FDRep k A) ((Wᘁ : FDRep k A)ᘁ : FDRep k A) ≫ (ρ_ M).hom
  have key : ∀ (t : M.V ⊗[k] W.V) (φ : Module.Dual k W.V),
      R.1 (t ⊗ₜ[k] φ) = TensorProduct.rid k M.V (LinearMap.lTensor M.V (φ ∘ₗ S) t) := by
    intro t φ
    induction t using TensorProduct.induction_on with
    | zero => rw [TensorProduct.zero_tmul]; exact (map_zero R.1).trans (by simp)
    | tmul x w =>
      change TensorProduct.rid k M.V
        (x ⊗ₜ[k] (show Module.Dual k (Module.Dual k W.V) from (ψ.hom.app W).1 w) φ) = _
      rw [hS]
      rfl
    | add t₁ t₂ h₁ h₂ =>
      rw [TensorProduct.add_tmul]
      refine (map_add R.1 _ _).trans ?_
      rw [h₁, h₂, map_add, map_add]
  have h1 : (α_ M W (Wᘁ : FDRep k A)).inv.1
      ((M ◁ η_ W (Wᘁ : FDRep k A)).1 ((ρ_ M).inv.1 m)) =
      ∑ i, (m ⊗ₜ[k] b i) ⊗ₜ[k] b.coord i := by
    change (TensorProduct.assoc k M.V W.V (Module.Dual k W.V)).symm
      (m ⊗ₜ[k] coevaluation k W.V 1) = _
    rw [coevaluation_apply_one_eq_sum b, TensorProduct.tmul_sum, map_sum]
    rfl
  change R.1 ((f ▷ (Wᘁ : FDRep k A)).1 ((α_ M W (Wᘁ : FDRep k A)).inv.1
    ((M ◁ η_ W (Wᘁ : FDRep k A)).1 ((ρ_ M).inv.1 m)))) = _
  rw [h1, map_sum (f ▷ (Wᘁ : FDRep k A)).1, map_sum R.1]
  exact Finset.sum_congr rfl fun i _ => key (f.1 (m ⊗ₜ[k] b i)) (b.coord i)

/-- The partial trace over the left factor `M` in a basis `b` of `M`. -/
theorem partialTraceMinus_val_apply {M W : FDRep k A} (T : Module.End k M.V)
    (hT : (ψ.inv.app M).1 ∘ₗ Module.Dual.eval k M.V = T) (f : M ⊗ W ⟶ M ⊗ W)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k M.V) (w : W.V) :
    (TensorCat.partialTraceMinus ψ f).1 w =
      ∑ i, TensorProduct.lid k W.V
        (TensorProduct.map (b.coord i) LinearMap.id (f.1 (T (b i) ⊗ₜ[k] w))) := by
  let L : (Mᘁ : FDRep k A) ⊗ (M ⊗ W) ⟶ W :=
    (α_ (Mᘁ : FDRep k A) M W).inv ≫ ε_ M (Mᘁ : FDRep k A) ▷ W ≫ (λ_ W).hom
  let N : ((Mᘁ : FDRep k A) ⊗ ((Mᘁ : FDRep k A)ᘁ : FDRep k A)) ⊗ W ⟶
      (Mᘁ : FDRep k A) ⊗ (M ⊗ W) :=
    (α_ (Mᘁ : FDRep k A) ((Mᘁ : FDRep k A)ᘁ : FDRep k A) W).hom ≫
      (Mᘁ : FDRep k A) ◁ ψ.inv.app M ▷ W ≫ (Mᘁ : FDRep k A) ◁ f
  have key : ∀ (φ : Module.Dual k M.V) (t : M.V ⊗[k] W.V),
      L.1 (φ ⊗ₜ[k] t) = TensorProduct.lid k W.V (TensorProduct.map φ LinearMap.id t) := by
    intro φ t
    induction t using TensorProduct.induction_on with
    | zero => rw [TensorProduct.tmul_zero]; exact (map_zero L.1).trans (by simp)
    | tmul x y => rfl
    | add t₁ t₂ h₁ h₂ =>
      rw [TensorProduct.tmul_add]
      refine (map_add L.1 _ _).trans ?_
      rw [h₁, h₂, map_add, map_add]
  have h1 : (η_ (Mᘁ : FDRep k A) ((Mᘁ : FDRep k A)ᘁ : FDRep k A) ▷ W).1 ((λ_ W).inv.1 w) =
      ∑ i, (b.coord i ⊗ₜ[k] Module.Dual.eval k M.V (b i)) ⊗ₜ[k] w := by
    change coevaluation k (Module.Dual k M.V) 1 ⊗ₜ[k] w = _
    rw [coevaluation_apply_one_eq_sum b.dualBasis, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    · rw [Module.Basis.coe_dualBasis]
    · refine b.dualBasis.ext fun j => ?_
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Module.Dual.eval_apply,
        Module.Basis.coe_dualBasis, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, Finsupp.single_apply]
      simp [eq_comm]
  change L.1 (N.1 ((η_ (Mᘁ : FDRep k A) ((Mᘁ : FDRep k A)ᘁ : FDRep k A) ▷ W).1
    ((λ_ W).inv.1 w))) = _
  rw [h1, map_sum N.1, map_sum L.1]
  subst hT
  exact Finset.sum_congr rfl fun i _ =>
    key (b.coord i) (f.1 ((ψ.inv.app M).1 (Module.Dual.eval k M.V (b i)) ⊗ₜ[k] w))

end FDRep

end Hopf
