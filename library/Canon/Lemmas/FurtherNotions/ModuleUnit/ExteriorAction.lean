import Canon.Lemmas.InfinityCat.FunctorModule.CoCartesianEdges
import Canon.Lemmas.InfinityCat.ModuleExteriorProduct.Ends
import Canon.Lemmas.InfinityCat.ModuleExteriorProduct.SelfAction
import Canon.Lemmas.FurtherNotions.SelfModule.FunctorModule

/-!
# The exterior product with the base is its action

Let `f : V ⟶ T` be a symmetric monoidal functor.  The exterior product of `V` and `T`, as modules
over `V`, is the action `(v, t) ↦ f v ⊗ t` of `V` on `T`.

See more: Lurie, *Higher algebra*, Section 4.4.1.

## Main results

* `FurtherNotions.isSelfAction_of_isExternalTensorProduct`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Limits InfinityCat

namespace FurtherNotions

variable {V T : SSet.{u}} {q : V ⟶ NFin.{u}} {qT : T ⟶ NFin.{u}} {f : V ⟶ T}

/-- **An exterior product with the base is an action of it**, read on the pairs of an object of
`V`, as a module over itself, and of an object of `T`. -/
theorem isSelfAction_of_isExternalTensorProduct (hV : IsSymmetricMonoidal q)
    (hT : IsSymmetricMonoidal qT) (hf : IsSymMonFunctor q qT f)
    {P : functorPairs q qT (𝟙 V) f ⟶ functorModule qT f}
    (hP : IsExternalTensorProduct q qT qT (𝟙 V) f f f (𝟙 T) P)
    {j : selfDomain q (functorModule.toBase qT f) (functorModule.toAlgebra qT f) ⟶
      functorPairs q qT (𝟙 V) f}
    (hj₁ : j ≫ bilinearDomain.fstVar _ _ _ _ ≫ pullback.fst _ _ = selfDomain.fstVar _ _ _)
    (hj₂ : j ≫ bilinearDomain.sndVar _ _ _ _ = selfDomain.sndVar _ _ _)
    (hj : j ≫ bilinearDomain.toBase _ _ _ _ = selfDomain.toBase _ _ _) :
    IsSelfAction (isCommutativeModule_functorModule hV hT hf) (j ≫ P) := by
  have hTm := isCommutativeModule_selfModule hT
  have hM := isCommutativeModule_functorModule hV hT hf
  obtain ⟨σ, hσ⟩ := promotedLifts.exists_section hM
  have hS := IsSelfAction.hasCoCartesianEdges_section hM hσ
  obtain ⟨hS', hc, h₀, -⟩ := (hasCoCartesianEdges_restrictAlong_iff hTm hV hf).1 hS
  have he : j ≫ functorPairs.fstEdge q qT (𝟙 V) f f =
      (selfDomain.fstVar _ _ _ ≫ selfModule.arrow q) ≫ (ihom (Δ[1] : SSet.{u})).map f := by
    rw [← hj₁]
    simp only [Category.assoc]
    rfl
  have key := hP.hasCoCartesianEdges j (by rwa [he, reassoc_of% hj]) (by
    rw [← hj₂]
    simp only [functorModule.arrow, Category.assoc, (ihom (Δ[1] : SSet.{u})).map_id,
      Category.comp_id])
  rw [he, reassoc_of% hj, ← Category.assoc] at key
  refine (isSelfAction_iff hM).2 ⟨_, hS, (hasCoCartesianEdges_restrictAlong_iff hTm hV hf).2
    ⟨key, hc, h₀, ?_⟩⟩
  have hPr : (j ≫ P) ≫ pullback.snd _ _ =
      j ≫ bilinearDomain.fstVar _ _ _ _ ≫ pullback.snd (selfModule.toAlgebra q) (𝟙 V) :=
    (Category.assoc _ _ _).trans (congrArg (j ≫ ·) hP.2.2.1.2.1)
  have hc' := pullback.condition (f := selfModule.toAlgebra q) (g := 𝟙 V)
  rw [hPr, ← Category.comp_id (pullback.snd _ _), ← hc', reassoc_of% hj₁, Category.assoc]
  rfl

end FurtherNotions
