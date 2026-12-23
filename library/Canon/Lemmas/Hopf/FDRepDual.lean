/-
Computations with duals in the category of finite-dimensional representations of a Hopf algebra.
-/
import Canon.Hopf.FDRep.Dual
import Canon.Lemmas.TensorCat.PivotalOfDuals

/-!
# Duals in `Hopf.FDRep`: underlying linear maps

The linear maps under the structure morphisms of the monoidal category `Hopf.FDRep k A` and of
its duals:

* tensor products of morphisms, associators and unitors are those of vector spaces;
* the mate `fᘁ` of a morphism is the transpose of its linear map
  (`Hopf.FDRep.rightAdjointMate_val`);
* the canonical isomorphism `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` is, from right to left,
  `ψ ⊗ φ ↦ (x ⊗ y ↦ φ x * ψ y)` (`Hopf.FDRep.rightDualTensorIso_inv_val`);
* the quantum trace of a morphism `a : M ⟶ Mᘁᘁ` is the trace of the endomorphism `c` with
  `a = eval ∘ c` (`Hopf.FDRep.quantumTrace_val`), and the loop on the other side of a morphism
  `b : Mᘁᘁ ⟶ M` is the trace of `b ∘ eval` (`Hopf.FDRep.coevaluation_whiskerLeft_evaluation_val`).
-/

namespace Hopf

universe u v

open CategoryTheory TensorProduct MonoidalCategory

namespace FDRep

variable {k : Type u} {A : Type v} [Field k] [Ring A]

section Bialgebra

variable [Bialgebra k A]

/-- The linear map under a tensor product of morphisms. -/
theorem tensorHom_val {M N M' N' : FDRep k A} (f : M ⟶ M') (g : N ⟶ N') :
    (f ⊗ₘ g).1 = TensorProduct.map f.1 g.1 := rfl

/-- The linear map under a morphism tensored with an object on the right. -/
theorem whiskerRight_val {M M' : FDRep k A} (f : M ⟶ M') (N : FDRep k A) :
    (f ▷ N).1 = TensorProduct.map f.1 LinearMap.id := rfl

/-- The linear map under a morphism tensored with an object on the left. -/
theorem whiskerLeft_val (M : FDRep k A) {N N' : FDRep k A} (g : N ⟶ N') :
    (M ◁ g).1 = TensorProduct.map LinearMap.id g.1 := rfl

/-- The linear map under the associator. -/
theorem associator_hom_val (M N P : FDRep k A) :
    (α_ M N P).hom.1 = (TensorProduct.assoc k M.V N.V P.V).toLinearMap := rfl

/-- The linear map under the inverse associator. -/
theorem associator_inv_val (M N P : FDRep k A) :
    (α_ M N P).inv.1 = (TensorProduct.assoc k M.V N.V P.V).symm.toLinearMap := rfl

/-- The linear map under the left unitor. -/
theorem leftUnitor_hom_val (M : FDRep k A) :
    (λ_ M).hom.1 = (TensorProduct.lid k M.V).toLinearMap := rfl

/-- The linear map under the inverse left unitor. -/
theorem leftUnitor_inv_val (M : FDRep k A) :
    (λ_ M).inv.1 = (TensorProduct.lid k M.V).symm.toLinearMap := rfl

/-- The linear map under the right unitor. -/
theorem rightUnitor_hom_val (M : FDRep k A) :
    (ρ_ M).hom.1 = (TensorProduct.rid k M.V).toLinearMap := rfl

/-- The linear map under the inverse right unitor. -/
theorem rightUnitor_inv_val (M : FDRep k A) :
    (ρ_ M).inv.1 = (TensorProduct.rid k M.V).symm.toLinearMap := rfl

/-- An endomorphism of the unit object is multiplication by its value at `1`. -/
theorem unit_end_val (f : 𝟙_ (FDRep k A) ⟶ 𝟙_ (FDRep k A)) :
    f = (f.1 (1 : k)) • 𝟙 (𝟙_ (FDRep k A)) :=
  hom_ext (LinearMap.ext_ring (by
    rw [smul_val, id_val, LinearMap.smul_apply, LinearMap.id_apply]
    exact (mul_one _).symm))

end Bialgebra

section HopfAlgebra

variable [HopfAlgebra k A]

/-- The mate of a morphism is the transpose of its linear map. -/
theorem rightAdjointMate_val {M N : FDRep k A} (f : M ⟶ N) :
    (fᘁ).1 = Module.Dual.transpose (R := k) f.1 := by
  refine LinearMap.ext fun φ => LinearMap.ext fun x => ?_
  exact congrArg (fun t : (Nᘁ : FDRep k A) ⊗ M ⟶ 𝟙_ (FDRep k A) => t.1 (φ ⊗ₜ[k] x))
    (rightAdjointMate_comp_evaluation f)

/-- The canonical isomorphism between the dual of a tensor product and the tensor product of the
duals in the opposite order is, from right to left, `ψ ⊗ φ ↦ (x ⊗ y ↦ φ x * ψ y)`. -/
theorem rightDualTensorIso_inv_val (X Y : FDRep k A) :
    (rightDualTensorIso X Y).inv.1 =
      TensorProduct.dualDistrib k X.V Y.V ∘ₗ
        (TensorProduct.comm k (Module.Dual k Y.V) (Module.Dual k X.V)).toLinearMap := by
  refine TensorProduct.ext' fun ψ φ => TensorProduct.ext' fun x y => ?_
  have h := congrArg
    (fun t : ((Yᘁ : FDRep k A) ⊗ (Xᘁ : FDRep k A)) ⊗ (X ⊗ Y) ⟶ 𝟙_ (FDRep k A) =>
      t.1 ((ψ ⊗ₜ[k] φ) ⊗ₜ[k] (x ⊗ₜ[k] y)))
    (PivotalCategoryB.rightDualIso_hom_whiskerRight_evaluation
      (ExactPairing.tensor (X₁ := X) (X₂ := Y) (Y₁ := (Xᘁ : FDRep k A)) (Y₂ := (Yᘁ : FDRep k A)))
      (HasRightDual.exact (X := X ⊗ Y)))
  refine h.trans ?_
  rw [ExactPairing.tensor_evaluation]
  dsimp only [monoidalComp, MonoidalCoherence.iso]
  exact map_smul (show Module.Dual k Y.V from ψ) ((show Module.Dual k X.V from φ) x) y

/-- The loop `𝟙 ⟶ M ⊗ Mᘁ ⟶ Mᘁᘁ ⊗ Mᘁ ⟶ 𝟙` of a morphism `a : M ⟶ Mᘁᘁ` whose linear map is
`eval ∘ c` is the trace of `c`. -/
theorem quantumTrace_val {M : FDRep k A} (a : M ⟶ ((Mᘁ : FDRep k A)ᘁ : FDRep k A))
    (c : Module.End k M.V) (h : a.1 = Module.Dual.eval k M.V ∘ₗ c) :
    CategoryTheory.quantumTraceB a = LinearMap.trace k M.V c • 𝟙 (𝟙_ (FDRep k A)) := by
  rw [unit_end_val (CategoryTheory.quantumTraceB a)]
  congr 1
  change contractLeft k (Module.Dual k M.V)
    (TensorProduct.map a.1 LinearMap.id (_root_.coevaluation k M.V 1)) = _
  rw [h]
  exact LinearMap.contractLeft_map_eval_coevaluation c

/-- The loop `𝟙 ⟶ Mᘁ ⊗ Mᘁᘁ ⟶ Mᘁ ⊗ M ⟶ 𝟙` of a morphism `b : Mᘁᘁ ⟶ M` is the trace of
`b ∘ eval`. -/
theorem coevaluation_whiskerLeft_evaluation_val {M : FDRep k A}
    (b : ((Mᘁ : FDRep k A)ᘁ : FDRep k A) ⟶ M) :
    η_ (Mᘁ : FDRep k A) ((Mᘁ : FDRep k A)ᘁ : FDRep k A) ≫ (Mᘁ : FDRep k A) ◁ b ≫
        ε_ M (Mᘁ : FDRep k A) =
      LinearMap.trace k M.V (b.1 ∘ₗ Module.Dual.eval k M.V) • 𝟙 (𝟙_ (FDRep k A)) := by
  rw [unit_end_val (η_ (Mᘁ : FDRep k A) ((Mᘁ : FDRep k A)ᘁ : FDRep k A) ≫
    (Mᘁ : FDRep k A) ◁ b ≫ ε_ M (Mᘁ : FDRep k A))]
  congr 1
  exact LinearMap.contractLeft_map_coevaluation_dual b.1

end HopfAlgebra

end FDRep

end Hopf
