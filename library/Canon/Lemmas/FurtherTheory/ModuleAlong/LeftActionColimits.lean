import Canon.Lemmas.FurtherTheory.ModuleAlong.ActionFormula
import Canon.Lemmas.FoundationalLemmas.PrL.Components
import Canon.Lemmas.InfinityCat.MonoidalTensorExists
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.TensorExchange

/-!
# Colimits in the left action through a monoidal functor

Let `f : A ⟶ B` be a monoidal functor that preserves small colimits on underlying
infinity-categories, and let the tensor product of `B` preserve them in each variable.  Then so does
the action `(a, b) ↦ f a ⊗ b` of `A` on `B`.  Conversely a monoidal infinity-category that is
presentably tensored over itself has a tensor product that preserves them.

## Main results

* `FurtherTheory.ModuleAlong.preservesColimitsInEachVariable_action`
* `InfinityCat.preservesColimitsInEachVariable_of_toAlgebra`
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open FoundationalLemmas.PrL

namespace FurtherTheory.ModuleAlong

/-- A functor preserves small colimits when it does so after an equivalence. -/
theorem preservesSmallColimits_of_comp {X Y Z : SSet.{u}} {F : X ⟶ Y} {S : Y ⟶ Z}
    (hS : InfinityCat.IsEquivalence S) (h : SSet.PreservesSmallColimits.{w} (F ≫ S)) :
    SSet.PreservesSmallColimits.{w} F := by
  obtain ⟨_, _, G, hG, hG'⟩ := id hS
  have hGe : InfinityCat.IsEquivalence G := ⟨‹_›, ‹_›, S, hG'.symm, hG.symm⟩
  have e := hG.comp_left F
  rw [Category.comp_id] at e
  refine (preservesSmallColimits_iff_of_areNaturallyEquivalent e).2 ?_
  rw [← Category.assoc]
  exact PresentableObj.preservesSmallColimits_comp h hGe.preservesSmallColimits

/-- A functor of two variables preserves small colimits in each of them when, read through an
equivalence of its target, it is one that preserves them after functors of the variables that
preserve them. -/
theorem preservesColimitsInEachVariable_of_comp {X Y Z X' Y' Z' : SSet.{u}} {T : X ⊗ Y ⟶ Z}
    {S : Z ⟶ Z'} (hS : InfinityCat.IsEquivalence S) {F : X ⟶ X'} {G : Y ⟶ Y'}
    (hF : SSet.PreservesSmallColimits.{w} F) (hG : SSet.PreservesSmallColimits.{w} G)
    {T' : X' ⊗ Y' ⟶ Z'} (hT' : PreservesColimitsInEachVariable.{w} T')
    (h : AreNaturallyEquivalent (T ≫ S) ((F ⊗ₘ G) ≫ T')) :
    PreservesColimitsInEachVariable.{w} T := by
  obtain ⟨_, _, -⟩ := id hS
  refine ⟨fun y => preservesSmallColimits_of_comp hS ?_,
    fun x => preservesSmallColimits_of_comp hS ?_⟩
  · have e := h.comp_left (lift (𝟙 _) (SSet.const y))
    rw [lift_map_assoc, Category.id_comp, const_comp, ← Category.assoc] at e
    refine (preservesSmallColimits_iff_of_areNaturallyEquivalent e).2 ?_
    have := PresentableObj.preservesSmallColimits_comp hF (hT'.1 (G.app _ y))
    rwa [← Category.assoc, comp_lift, Category.comp_id, comp_const] at this
  · have e := h.comp_left (lift (SSet.const x) (𝟙 _))
    rw [lift_map_assoc, Category.id_comp, const_comp, ← Category.assoc] at e
    refine (preservesSmallColimits_iff_of_areNaturallyEquivalent e).2 ?_
    have := PresentableObj.preservesSmallColimits_comp hG (hT'.2 (F.app _ x))
    rwa [← Category.assoc, comp_lift, Category.comp_id, comp_const] at this

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}

/-- **The action `(a, b) ↦ f a ⊗ b` preserves small colimits in each variable** when `f` and the
tensor product of `B` preserve them. -/
theorem preservesColimitsInEachVariable_action (hp : IsDeltaMonoidal 1 p)
    (hq : IsDeltaMonoidal 1 q) (hf : IsMonoidalFunctor p q f)
    (hfc : SSet.PreservesSmallColimits.{w} (fibreMap f hf.1 (NDelta.corolla 1)))
    (hqc : ∀ T', IsMonoidalProduct q T' → PreservesColimitsInEachVariable.{w} T')
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗
        (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra q f) : SSet.{u}) ⟶
      tensoredUnderlying p (leftModuleOfFunctor.toAlgebra q f)}
    (hT : IsActionFunctor p (leftModuleOfFunctor.toAlgebra q f) T) :
    PreservesColimitsInEachVariable.{w} T := by
  obtain ⟨T', hT'⟩ := hq.exists_isMonoidalProduct
  obtain ⟨F, S, hF, hS, h⟩ := exists_action hp hq hf
  obtain ⟨_, _, -⟩ := id hS
  obtain rfl : F = fibreMap f hf.1 (NDelta.corolla 1) :=
    (cancel_mono (deltaUnderlying 1 q).ι).1 (hF.trans (Subcomplex.lift_ι _ _).symm)
  exact preservesColimitsInEachVariable_of_comp hS hfc hS.preservesSmallColimits (hqc T' hT')
    (h T T' hT hT')

end FurtherTheory.ModuleAlong

namespace InfinityCat

open FurtherTheory.ModuleAlong leftModuleOfFunctor

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1}

/-- If the action of a monoidal infinity-category on itself preserves colimits, so does its tensor
product. -/
theorem preservesColimitsInEachVariable_of_toAlgebra (hp : IsDeltaMonoidal 1 p)
    (h : IsPresentablyLeftTensored.{w} p (toAlgebra p (𝟙 C))) {T} (hT : IsMonoidalProduct p T) :
    PreservesColimitsInEachVariable.{w} T := by
  have hid : IsMonoidalFunctor p p (𝟙 C) := ⟨Category.id_comp p, fun _ he => he⟩
  obtain ⟨T', hT'⟩ := exists_isActionFunctor h.1
  obtain ⟨F, S, hF, hS, hTS⟩ := exists_action hp hp hid
  obtain rfl : F = 𝟙 _ := (cancel_mono (deltaUnderlying 1 p).ι).1 (by simpa using hF)
  obtain ⟨_, _, R, hSR, hRS⟩ := id hS
  have hR : IsEquivalence R := ⟨‹_›, ‹_›, S, hRS.symm, hSR.symm⟩
  refine preservesColimitsInEachVariable_of_comp hR
    (PresentableObj.preservesSmallColimits_id _) hR.preservesSmallColimits (h.2.2 _ hT') ?_
  have h₁ := ((hTS T' T hT' hT).comp_left (𝟙 _ ⊗ₘ R)).comp_right R
  have h₂ : AreNaturallyEquivalent ((𝟙 _ ⊗ₘ R) ≫ T') (((𝟙 _ ⊗ₘ R) ≫ T' ≫ S) ≫ R) := by
    simpa using hSR.comp_left ((𝟙 _ ⊗ₘ R) ≫ T')
  have h₃ : AreNaturallyEquivalent T ((𝟙 _ ⊗ₘ R) ≫ (𝟙 _ ⊗ₘ S) ≫ T) := by
    have e := ((areNaturallyEquivalent_refl (𝟙 (deltaUnderlying 1 p : SSet.{u}))).tensorHom
      hRS.symm).comp_right T
    rw [id_tensorHom_id, Category.id_comp] at e
    rwa [tensorHom_comp_tensorHom_assoc, Category.id_comp]
  exact (h₃.comp_right R).trans (h₁.symm.trans h₂.symm)

end InfinityCat
