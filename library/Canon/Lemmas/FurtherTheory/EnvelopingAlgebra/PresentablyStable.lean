import Canon.InfinityCat.PresentablyStableMonoidal
import Canon.Lemmas.FurtherTheory.ModuleAlong.ActionColimits
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.Binary
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.Operators.TensorFunctorial
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.InfinityCat.UnderlyingEquivalence

/-!
# Equivalences of presentably stable symmetric monoidal infinity-categories

## Main results

* `FurtherTheory.exists_isPresentablyStableSymmetricMonoidal_of_isEquivalence`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace FurtherTheory

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {q' : W ⟶ NFin.{u}}

/-- A symmetric monoidal infinity-category that is equivalent to a presentably stable one is
presentably stable. -/
theorem exists_isPresentablyStableSymmetricMonoidal_of_isEquivalence
    (h : ∃ h : IsSymmetricMonoidal q',
      SymmetricMonoidalInfinityCategory.IsPresentablyStableSymmetricMonoidal.{w} ⟨W, q', h⟩)
    (hq : IsSymmetricMonoidal q) {e : V ⟶ W} (he : InfinityCat.IsEquivalence e) (hp : e ≫ q' = q) :
    ∃ h : IsSymmetricMonoidal q,
      SymmetricMonoidalInfinityCategory.IsPresentablyStableSymmetricMonoidal.{w} ⟨V, q, h⟩ := by
  obtain ⟨hq', ⟨⟨hW, hP⟩, hT⟩, hS⟩ := h
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  let C : SymmetricMonoidalInfinityCategory.{u} := ⟨V, q, hq⟩
  let D : SymmetricMonoidalInfinityCategory.{u} := ⟨W, q', hq'⟩
  have hC := hq.isCoCartesianFibration
  have hD := hq'.isCoCartesianFibration
  have := hC.1
  have := hD.1
  have hov : IsEquivalenceOver q q' e := he.isEquivalenceOver hC hD hp
  have hsm : IsSymMonFunctor q q' e :=
    ⟨hp, (CatTransfer.exists_inverse_preserving hC hD hov).2.1⟩
  have hu := hov.isEquivalence_underlyingMap
  obtain ⟨hV, -, R, h₁, h₂⟩ := id hu
  refine ⟨hq, ⟨⟨hV, hu.isPresentable_iff.2 hP⟩, fun T hT' => ?_⟩,
    isStableCategory_of_isEquivalence (F := R) ⟨hW, hV, _, h₂.symm, h₁.symm⟩ hS⟩
  obtain ⟨T₀, hT₀⟩ := FoundationalLemmas.exists_isTensorProduct D
  have k := Operators.areNaturallyEquivalent_lift_comp_tensor (C := C) (D := D) hsm hT' hT₀
    (fst _ _) (snd _ _)
  rw [lift_fst_snd, Category.id_comp, show ∀ f : (underlying q : SSet.{u}) ⟶ underlying q',
    lift (fst _ _ ≫ f) (snd _ _ ≫ f) = (f ⊗ₘ f) from fun f => by ext1 <;> simp] at k
  exact ModuleAlong.preservesColimitsInEachVariable_of_comp hu hu.preservesSmallColimits
    hu.preservesSmallColimits (hT T₀ hT₀) k.symm

end FurtherTheory
