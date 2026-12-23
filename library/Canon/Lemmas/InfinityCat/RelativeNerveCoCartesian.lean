import Canon.Lemmas.FurtherNotions.RanFactorisation.DiagramOverBase

/-!
# CoCartesian edges of relative nerves over a base

An edge of the relative nerve of a diagram of simplicial sets over a base is coCartesian over the
nerve of the index category and the base as soon as its last value and the images of that are
coCartesian over the base (Lurie, *Higher topos theory*, §3.2.5).

## Main result

* `InfinityCat.RelativeNerve.isCoCartesianEdge_of_lastValue`
-/

universe w

open CategoryTheory SSet Simplicial Opposite CartesianMonoidalCategory InfinityCat.Monadicity

open Export (RelativeNerveSimplex relativeNerve)

namespace InfinityCat.RelativeNerve

variable {I : Type w} [SmallCategory I] {F : I ⥤ SSet.{w}} {B : SSet.{w}}
  (ε : F ⟶ (Functor.const I).obj B)

/-- **An edge of a relative nerve is coCartesian** over the nerve of the index category and the
base if its last value stays coCartesian over the base in all later values of the diagram. -/
theorem isCoCartesianEdge_of_lastValue (e : RelativeNerveSimplex F ⦋1⦌)
    (he : ∀ {j : I} (f : e.chain.obj (Fin.last 1) ⟶ j),
      IsCoCartesianEdge (ε.app j) ((F.map f).app (op ⦋1⦌) (lastValue e rfl))) :
    IsCoCartesianEdge (X := relativeNerve F)
      (lift (Export.relativeNerve.proj F) (FurtherNotions.relativeNerveDesc ε)) e := by
  intro m σ τ w hσe
  have h₁ : σ ≫ Export.relativeNerve.proj F = Λ[_, 0].ι ≫ τ ≫ fst _ _ := by
    rw [← lift_fst (Export.relativeNerve.proj F) (FurtherNotions.relativeNerveDesc ε), ← Category.assoc,
      w, Category.assoc]
  have h₂ : σ ≫ FurtherNotions.relativeNerveDesc ε = Λ[_, 0].ι ≫ τ ≫ snd _ _ := by
    rw [← lift_snd (Export.relativeNerve.proj F) (FurtherNotions.relativeNerveDesc ε), ← Category.assoc,
      w, Category.assoc]
  obtain ⟨f, -, hf⟩ := pushLast_app_eq_lastValue (τ ≫ fst _ _) σ h₁ (hornInitialEdge m) hσe
  obtain ⟨l, hl, hl'⟩ := he f m _ (τ ≫ snd _ _)
    ((FurtherNotions.pushLast_desc ε _ _ σ h₁).trans h₂) hf
  obtain ⟨L, hL, hLA, hLl⟩ := exists_extension_of_last _
    (last_mem_of_notMem_horn (by simp [Fin.ext_iff])) σ h₁ l hl
  refine ⟨L, hLA, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · rw [Category.assoc, lift_fst, hL, Category.id_comp]
  · rw [Category.assoc, lift_snd, ← FurtherNotions.pushLast_desc ε _ _ L hL, hLl]
    exact hl'

end InfinityCat.RelativeNerve
