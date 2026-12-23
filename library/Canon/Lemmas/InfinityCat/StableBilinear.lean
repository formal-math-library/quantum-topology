import Canon.InfinityCat.BiCocontinuousFunctors
import Canon.InfinityCat.PrL
import Canon.Lemmas.InfinityCat.CocontinuousFunctors
import Canon.Lemmas.InfinityCat.InitialValuedFunctors
import Canon.Lemmas.InfinityCat.InitialValues
import Canon.Lemmas.InfinityCat.PreorderToStable

/-!
# Functors of two variables from preorders to stable infinity-categories

A functor from two preorders to a stable infinity-category that preserves colimits in each
variable is zero, so composition with any such functor of two variables is an equivalence on
colimit-preserving functors as soon as these are zero as well.

## Main results

* `InfinityCat.exists_restriction_of_forall_isHomInitial`,
  `InfinityCat.exists_restriction_of_preorder`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {T E : SSet.{u}}

/-- Composition with a functor of two variables that preserves colimits in each of them carries
colimit-preserving functors to such functors. -/
theorem exists_restriction {C D : SSet.{u}} {f : C ⊗ D ⟶ T}
    (hf : PreservesColimitsInEachVariable.{w} f) (E : SSet.{u}) :
    ∃ R : (cocontinuousFunctors.{w} T E : SSet.{u}) ⟶ biCocontinuousFunctors.{w} C D E,
      R ≫ (biCocontinuousFunctors.{w} C D E).ι =
        (cocontinuousFunctors.{w} T E).ι ≫ (MonoidalClosed.pre f).app E := by
  refine ⟨Subcomplex.lift _ (range_le_fullSubcomplex _ fun x => ?_), Subcomplex.lift_ι _ _⟩
  obtain ⟨g, hg⟩ := (homVertexEquiv _ E).surjective x.1
  have hx : PreservesSmallColimits.{w} g := by
    have := (mem_cocontinuousFunctors_iff x.1).1 x.2
    rwa [← hg, Equiv.symm_apply_apply] at this
  change PreservesColimitsInEachVariable.{w} ((homVertexEquiv _ E).symm
    (((MonoidalClosed.pre f).app E).app _ x.1))
  rw [← hg, show ((MonoidalClosed.pre f).app E).app _ (homVertexEquiv T E g) =
    homVertexEquiv _ E (f ≫ g) from rfl, Equiv.symm_apply_apply]
  refine ⟨fun y => ?_, fun y => ?_⟩ <;> rw [← Category.assoc]
  · exact PresentableObj.preservesSmallColimits_comp (hf.1 y) hx
  · exact PresentableObj.preservesSmallColimits_comp (hf.2 y) hx

/-- If all colimit-preserving functors out of `C` have initial values, so have all functors out of
`C × D` that preserve colimits in each variable. -/
theorem PreservesColimitsInEachVariable.isHomInitial_app {C D : SSet.{u}} {g : C ⊗ D ⟶ E}
    (hg : PreservesColimitsInEachVariable.{w} g)
    (hC : ∀ g : C ⟶ E, PreservesSmallColimits.{w} g → ∀ x, IsHomInitial E (g.app _ x))
    (v : (C ⊗ D : SSet.{u}) _⦋0⦌) : IsHomInitial E (g.app _ v) := by
  have e : (lift (𝟙 C) (SSet.const v.2) : C ⟶ C ⊗ D).app _ v.1 = v :=
    Prod.ext rfl
      (SSet.const_app_vertex v.2 v.1 : (SSet.const v.2 : C ⟶ D).app _ v.1 = v.2)
  exact e ▸ hC _ (hg.1 v.2) v.1

/-- If all colimit-preserving functors to a stable infinity-category out of `C` and out of `T`
are zero, then composition with a functor of two variables `C × D ⟶ T` that preserves colimits
in each of them is an equivalence. -/
theorem exists_restriction_of_forall_isHomInitial {C D : SSet.{u}} {f : C ⊗ D ⟶ T}
    (hf : PreservesColimitsInEachVariable.{w} f) [Quasicategory E] (hE : IsStableCategory E)
    (hC : ∀ g : C ⟶ E, PreservesSmallColimits.{w} g → ∀ x, IsHomInitial E (g.app _ x))
    (hT : ∀ g : T ⟶ E, PreservesSmallColimits.{w} g → ∀ x, IsHomInitial E (g.app _ x)) :
    ∃ R : (cocontinuousFunctors.{w} T E : SSet.{u}) ⟶ biCocontinuousFunctors.{w} C D E,
      R ≫ (biCocontinuousFunctors.{w} C D E).ι =
          (cocontinuousFunctors.{w} T E).ι ≫ (MonoidalClosed.pre f).app E ∧
        IsEquivalence R := by
  obtain ⟨z, hz⟩ := hE.exists_zero
  have hc : ∀ {A : SSet.{u}}, PreservesSmallColimits.{w} (SSet.const z : A ⟶ E) :=
    preservesSmallColimits_const_of_isHomInitial hz.1
  have hb : PreservesColimitsInEachVariable.{w} (SSet.const z : C ⊗ D ⟶ E) :=
    ⟨fun y => by rw [comp_const]; exact hc, fun x => by rw [comp_const]; exact hc⟩
  obtain ⟨R, hR⟩ := exists_restriction hf E
  refine ⟨R, hR, isEquivalence_of_initialValued ⟨homVertexEquiv T E (SSet.const z), ?_⟩
    ⟨homVertexEquiv _ E (SSet.const z), ?_⟩ (fun g hg => hT _ hg)
    (fun g hg => hg.isHomInitial_app hC) _⟩
  · change PreservesSmallColimits.{w} ((homVertexEquiv T E).symm _)
    rw [Equiv.symm_apply_apply]
    exact hc
  · change PreservesColimitsInEachVariable.{w} ((homVertexEquiv _ E).symm _)
    rw [Equiv.symm_apply_apply]
    exact hb

/-- Out of two preorders every functor to a stable infinity-category that preserves colimits in
each variable is zero, so the universal property holds for every target out of which all
colimit-preserving functors to stable infinity-categories are zero. -/
theorem exists_restriction_of_preorder {P Q : Type u} [Preorder P] [Preorder Q]
    {f : nerve P ⊗ nerve Q ⟶ T} (hf : PreservesColimitsInEachVariable.{w} f) [Quasicategory E]
    (hE : IsStableCategory E)
    (hT : ∀ g : T ⟶ E, PreservesSmallColimits.{w} g → ∀ x, IsHomInitial E (g.app _ x)) :
    ∃ R : (cocontinuousFunctors.{w} T E : SSet.{u}) ⟶
        biCocontinuousFunctors.{w} (nerve P) (nerve Q) E,
      R ≫ (biCocontinuousFunctors.{w} (nerve P) (nerve Q) E).ι =
          (cocontinuousFunctors.{w} T E).ι ≫ (MonoidalClosed.pre f).app E ∧
        IsEquivalence R :=
  exists_restriction_of_forall_isHomInitial hf hE
    (fun _ hg => by
      obtain ⟨z, hz⟩ := hE.exists_zero
      exact isHomInitial_app_of_preservesSmallColimits_preorder hz hg) hT

end InfinityCat
