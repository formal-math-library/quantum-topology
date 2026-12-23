import Canon.Lemmas.FurtherTheory.ModuleAlong.LeftActionColimits
import Canon.Lemmas.FurtherTheory.ModuleAlong.RightAction
import Canon.Lemmas.FurtherTheory.RelativeTensor.RightTensored

/-!
# Colimits in the right action through a monoidal functor

Let `f : A ⟶ B` be a monoidal functor that preserves small colimits on underlying
infinity-categories, and let the tensor product of `B` preserve them in each variable.  Then so does
the action `(a, b) ↦ b ⊗ f a` of `A` on `B`.

## Main results

* `FurtherTheory.ModuleAlong.preservesColimitsInEachVariable_right_action`
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat FoundationalLemmas.PrL

namespace FurtherTheory.ModuleAlong

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}

/-- **The action `(a, b) ↦ b ⊗ f a` preserves small colimits in each variable** when `f` and the
tensor product of `B` preserve them. -/
theorem preservesColimitsInEachVariable_right_action (hp : IsDeltaMonoidal 1 p)
    (hq : IsDeltaMonoidal 1 q) (hf : IsMonoidalFunctor p q f)
    (hfc : SSet.PreservesSmallColimits.{w} (fibreMap f hf.1 (NDelta.corolla 1)))
    (hqc : ∀ T', IsMonoidalProduct q T' → PreservesColimitsInEachVariable.{w} T')
    {T : (deltaUnderlying 1 (reversedMonoidal p) : SSet.{u}) ⊗
        (tensoredUnderlying (reversedMonoidal p)
          (leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f) : SSet.{u}) ⟶
      tensoredUnderlying (reversedMonoidal p)
        (leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f)}
    (hT : IsActionFunctor (reversedMonoidal p)
      (leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f) T) :
    PreservesColimitsInEachVariable.{w} T := by
  obtain ⟨T', hT'⟩ := hq.exists_isMonoidalProduct
  obtain ⟨F, S, hF, hS, h⟩ := exists_right_action hp hq hf
  obtain ⟨_, _, -⟩ := id hS
  obtain ⟨e, he⟩ : ∃ e : (deltaUnderlying 1 (reversedMonoidal p) : SSet.{u}) ≅
      (deltaUnderlying 1 p : SSet.{u}), e.hom ≫ (deltaUnderlying 1 p).ι =
        (deltaUnderlying 1 (reversedMonoidal p)).ι ≫ 𝟙 A :=
    exists_fibre_iso_of_isPullback (isPullback_reversedMonoidal p)
      (NDelta.reverse_app_pt fun _ => ⦋1⦌)
  rw [Category.comp_id] at he
  obtain rfl : F = e.hom ≫ fibreMap f hf.1 (NDelta.corolla 1) :=
    (cancel_mono (deltaUnderlying 1 q).ι).1 (hF.trans (by
      rw [Category.assoc, fibreMap, Subcomplex.lift_ι, ← Category.assoc, he]))
  have := quasicategory_nDelta_one.{u}
  have := hp.isCoCartesianFibration.1
  have := hp.reversedMonoidal.isCoCartesianFibration.1
  have := quasicategory_fibre p (NDelta.corolla.{u} 1)
  have := quasicategory_fibre (reversedMonoidal p) (NDelta.corolla.{u} 1)
  refine preservesColimitsInEachVariable_of_comp hS
    (PresentableObj.preservesSmallColimits_comp
      (isEquivalence_of_isIso e.hom).preservesSmallColimits hfc) hS.preservesSmallColimits
    (RightTensored.preservesColimitsInEachVariable_braiding (hqc T' hT')) ?_
  have k : lift (snd _ _ ≫ S) (fst _ _ ≫ e.hom ≫ fibreMap f hf.1 (NDelta.corolla 1)) =
      ((e.hom ≫ fibreMap f hf.1 (NDelta.corolla 1)) ⊗ₘ S) ≫ (β_ _ _).hom := by
    ext1 <;> simp
  have h' := h T T' hT hT'
  rwa [k, Category.assoc] at h'

end FurtherTheory.ModuleAlong
