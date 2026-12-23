import Canon.Lemmas.Links.Proofs.TensorCat.FullyDualizable.DeligneProduct
import Canon.Lemmas.Links.Proofs.TensorCat.FullyDualizable.FirstFactor
import Canon.Lemmas.Links.Proofs.TensorCat.FullyDualizable.Flip
import Canon.Lemmas.Links.Proofs.TensorCat.FullyDualizable.RegularCenter
import Canon.Lemmas.Links.Proofs.TensorCat.FullyDualizable.Retract
import Canon.Lemmas.TensorCat.TCSep.ActCenterFullyFaithful
import Canon.Lemmas.TensorCat.TCSep.ModuleRetractRegular

/-!
# Fully dualizable tensor categories are separable

Over a perfect field, a finite tensor category with a duality whose evaluation has a left adjoint,
the unit of which has a chain of adjoints, is separable: the evaluation is a retract of the product
that acts on it, so the morphisms of the Drinfeld centre act on it by von Neumann regular morphisms,
and by one of the zigzags they are themselves regular.

## Main results

* `Published.Links.IsFullyDualizable.isSeparable_of_isFullyDualizable`
-/

namespace Published.Links.IsFullyDualizable

open CategoryTheory MonoidalCategory TensorCat

universe w

variable {k : Type w} [Field k]

/-- A monoidal functor that is a Deligne product in the sense of `Canon.IsDeligneProduct` presents
its target as a product in the sense of `TensorCat.FinTensorCat.Product`. -/
noncomputable def productOfOther {C D P : Canon.FiniteTensorCat.{w, w, w + 1} k}
    (box : C.carrier × D.carrierᴹᵒᵖ ⥤ P.carrier) (hbox : box.Monoidal)
    (h : Canon.IsDeligneProduct k
      (Functor.curry.obj ((𝟭 C.carrier).prod (mopFunctor D.carrier) ⋙ box))) :
    FinTensorCat.Product (FinTensorCat.ofOther C) (FinTensorCat.ofOther D).mop
      (FinTensorCat.ofOther P) where
  functor := box
  monoidal := hbox
  isDeligneTensorProduct := by
    have h' := isDeligneProduct_iff.1 h
    have : (unmopFunctor D.carrier).IsEquivalence :=
      (MonoidalOpposite.unmopEquiv D.carrier).isEquivalence_functor
    let _ := mopPreadditiveStructure D.carrier
    let _ := mopLinearStructure D.carrier k
    exact h'.precomp_of_isEquivalence (𝟭 C.carrier) ⟨inferInstance, inferInstance, inferInstance⟩
      (unmopFunctor D.carrier) (isRightExactLinear_unmopFunctor D.carrier)

/-- **Fully dualizable tensor categories are separable.** Over a perfect field, a finite tensor
category that satisfies `Canon.IsFullyDualizable` is separable. -/
theorem isSeparable_of_isFullyDualizable [PerfectField k]
    {C : Canon.FiniteTensorCat.{w, w, w + 1} k} (h : Canon.IsFullyDualizable C) :
    IsSeparable k C.carrier := by
  obtain ⟨X, ⟨R, L, a, b, h₀, hR⟩, -⟩ := h
  have h₁ : R (-1 + 1) = X.ev := h₀
  obtain ⟨⟨T⟩, hT⟩ : Nonempty (LeftModuleRetract X.P.carrier X.ev.carrier) ∧
      ∀ m : X.ev.carrier, Projective m := by
    have h₂ : Projective (𝟙_ (Canon.FiniteTensorCat.vect.{w} k).carrier) :=
      fgModuleCat_projective _
    rw [← h₁]
    exact nonempty_leftModuleRetract_of_adjunction (b (-1))
      (projective_of_hasAdjointChain (A := Canon.FiniteTensorCat.vect k)
        (E := Canon.FiniteTensorCat.vect k) (N := (Canon.FiniteTensorCat.vect k).regularBimodule)
        (N' := (b (-1)).unitTarget) (hR (-1)).2.2.1 _ (hp := h₂))
  let C' := FinTensorCat.ofOther C
  let Q := productOfOther X.box X.boxMonoidal X.isDeligneProduct
  let E : FinBimodCat k C' (FinTensorCat.ofOther X.D) := FinBimodCat.ofOther X.evFactors
  let E' : FinBimodCat k (FinTensorCat.ofOther X.P) (FinTensorCat.vect k) :=
    FinBimodCat.ofOther X.ev
  have := E'.isFiniteAbelian
  have : IsSemisimple E'.carrier := IsFiniteAbelian.isSemisimple_of_forall_projective k _ hT
  obtain ⟨B, hB⟩ := X.zigzag
  let c : FinBimodCat.Composite E (FinBimodCat.ofOther X.coevFactors) (FinBimodCat.regular C') :=
    FinBimodCat.Composite.ofOther B hB
  obtain ⟨e, iso, hflip⟩ := X.evFlip
  refine isSeparable_of_regular_center C' fun φ => ?_
  have h₃ := FinBimodCat.exists_comp_comp_eq_of_leftModuleRetract T
    (E'.actCenter.map (Q.centerLift.map φ))
  have h₄ := exists_comp_comp_eq_of_flip Q (E := E) (E' := E') e iso hflip φ h₃
  obtain ⟨ξ, hξ⟩ := exists_comp_comp_eq_actCenter_first c φ h₄
  have := FinBimodCat.full_actCenter_of_equivalence
    (Bicategory.Equivalence.id (FinBimodCat.regular C'))
  have := FinBimodCat.faithful_actCenter_of_equivalence
    (Bicategory.Equivalence.id (FinBimodCat.regular C'))
  exact ⟨(FinBimodCat.regular C').actCenter.preimage ξ,
    (FinBimodCat.regular C').actCenter.map_injective (by
      rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, hξ])⟩

end Published.Links.IsFullyDualizable
