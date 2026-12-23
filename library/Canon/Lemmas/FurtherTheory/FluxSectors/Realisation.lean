/-
Realisations of a lift as flux sectors with identifications of their products.
-/
import Canon.Lemmas.FurtherTheory.FourthInvariant.SectorData
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.Transport

/-!
# Flux sectors and realisations

* `FurtherTheory.SectorFamily.ofRealisation R`: the flux sectors of a realisation of a lift.
* `FurtherTheory.SectorFamily.exists_realisation`: over a non-degenerate braided fusion category
  the products of any flux sectors of a lift have identifications.
-/

noncomputable section

namespace FurtherTheory.SectorFamily

open TensorCat CategoryTheory MonoidalCategory

open SemisimpleModuleCat (TransportData)

universe w v u t

/-- The flux sectors of a realisation of a lift, without the identifications of their products. -/
abbrev ofRealisation {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k}
    [BraidedCategory C.carrier] [IsSemisimple C.carrier] {G : Type t} [Group G]
    {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)} (R : LiftRealisation L) :
    SectorFamily L.toFunctor where
  isNondegenerate := R.isNondegenerate
  module := R.module
  alpha g := InducedAut.ofTwist R.isNondegenerate (R.isInvertible g) (R.twist g)
    (R.twist_naturality g) (R.twist_action g) (R.twist_tensor g)

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] {G : Type t} [Group G]
  {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}

/-- **Any flux sectors of a lift have identifications of their products.** -/
theorem exists_realisation (S : SectorFamily L.toFunctor) :
    ∃ R : LiftRealisation L, ofRealisation R = S := by
  obtain ⟨D⟩ := S.nonempty_revData
  have hC' := hasTrivialMugerCenter_reverseBraiding S.isNondegenerate.2
  have hS := S.isInvertible
  choose c hc using fun (g h m : G) (e : g * h = m) =>
    @TransportData.exists_product_tensors k _ C (reverseBraiding C.carrier) _ _ _ (D.data g)
      (D.data h) (D.data m) _ _ _ hC' (hS g) (hS h) (hS m)
      ((D.hom g ⊗ₘ D.hom h) ≫ revTensor L e ≫ inv (D.hom m))
  refine ⟨{ S with
    isInvertible := hS
    twist := S.twist
    twist_naturality := fun g => (S.alpha g).twist_naturality
    twist_action := fun g => (S.alpha g).twist_action
    twist_tensor := fun g => (S.alpha g).twist_tensor
    product := fun e => (c _ _ _ e).1
    product_isModuleComposite := fun e => (c _ _ _ e).2
    twist_product := fun {g h m} e b x y => ?_ }, rfl⟩
  have H := (@TransportData.component_product_iff k _ C (reverseBraiding C.carrier) _ _ _ _ _ _ _ _
    _ _ (D.hom g) (D.hom h) (D.hom m) _ (hc g h m e) (revTensor L e)).2 (by simp)
  simp only [D.component_eq] at H
  refine (H b x y).trans ?_
  rw [autTensorator_eq]
  rfl

end FurtherTheory.SectorFamily

end
