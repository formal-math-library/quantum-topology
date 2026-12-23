import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.LeftModuleFamily.StepArrows
import Canon.Lemmas.InfinityCat.LeftModuleFamilyLift
import Canon.Lemmas.InfinityCat.LeftModuleFamilyZeroSteps
import Canon.Lemmas.InfinityCat.NervePairArrow

/-!
# Adding steps along the map that forgets a set

The sets with added steps over a constant set are the functors of the steps over it, and over
the edge that forgets `{1, …, n}` they are the transformation that forgets it.

## Main results

* `InfinityCat.addSteps_const`, `InfinityCat.nervePairArrow_const`
* `InfinityCat.addSteps_forgetEdge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (curry uncurry)

namespace InfinityCat

/-- A constant simplex paired with another is paired with the constant functor. -/
theorem nervePair_const {C D : Type u} [Category.{0} C] [Category.{0} D] (c : C)
    {d : SimplexCategoryᵒᵖ} (x : (nerve D).obj d) :
    (nervePair C D).app d (((nerve C).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
      (nerveEquiv.symm c), x) : (nerve C ⊗ nerve D).obj d) =
      (nerveMap (((Functor.const D).obj c).prod' (𝟭 D))).app d x :=
  (congrArg (fun φ : nerve D ⟶ nerve (C × D) => φ.app d x) (lift_const_nervePair c) :)

variable {K : SSet.{u}}

/-- The sets with added steps over a constant set. -/
theorem addSteps_const (m : ℕ) :
    (NDelta.{u} 1 ◁ (SSet.const (NMarked.pt m) : K ⟶ NMarked.{u} Unit)) ≫
        uncurry (NMarked.addSteps.{u} (() : Unit)) =
      fst _ _ ≫ nerveMap (MarkedFin.stepsOver.{u} m) := by
  rw [leftModuleFamily.uncurry_addSteps]
  ext d ⟨x, k⟩
  exact congrArg ((nerveMap (MarkedFin.addSteps.{u} (() : Unit))).app d)
    (nervePair_const (MarkedFin.of.{u} (ι := Unit) m) x)

/-- The arrows of a transformation over a constant set. -/
theorem nervePairArrow_const {E : Type u} [Category.{0} E]
    {F G : MarkedFin.{u} Unit × (DeltaN.{u} 1)ᵒᵖ ⥤ E} (α : F ⟶ G) (m : ℕ) :
    (NDelta.{u} 1 ◁ (SSet.const (NMarked.pt m) : K ⟶ NMarked.{u} Unit)) ≫ nervePairArrow α =
      fst _ _ ≫ transformationArrow (Functor.whiskerLeft (MarkedFin.withSteps.{u} m) α) := by
  change nerve (DeltaN.{u} 1)ᵒᵖ ◁ (SSet.const (nerveEquiv.symm (MarkedFin.of.{u} (ι := Unit) m)) :
    K ⟶ nerve (MarkedFin.{u} Unit)) ≫ nervePairArrow α = _
  refine MonoidalClosed.uncurry_injective ?_
  rw [nervePairArrow, transformationArrow, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_natural_left]
  erw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  rw [← whiskerRight_nerveMap_comp_nerveHomotopy]
  ext d ⟨t, x, k⟩
  exact congrArg (fun z => (nerveHomotopy α).app d (z, t))
    (nervePair_const (MarkedFin.of.{u} (ι := Unit) m) x)

/-- The sets with added steps over the edge that forgets `{1, …, n}`. -/
theorem addSteps_forgetEdge (n : ℕ) :
    (NDelta.{u} 1 ◁ SSet.yonedaEquiv.symm (NMarked.forgetEdge.{u} Unit n).edge) ≫
        uncurry (NMarked.addSteps.{u} (() : Unit)) =
      nerveHomotopy (MarkedFin.forgetSet.{u} n) := by
  rw [leftModuleFamily.uncurry_addSteps]
  change nerve (DeltaN.{u} 1)ᵒᵖ ◁ (SSet.yonedaEquiv.symm (nerve.edgeMk
      (fun _ => MarkedPos.base : MarkedFin.of.{u} (ι := Unit) n ⟶ MarkedFin.of 0)).edge :
        Δ[1] ⟶ nerve (MarkedFin.{u} Unit)) ≫ lift (snd _ _) (fst _ _) ≫ nervePair _ _ ≫
      nerveMap (MarkedFin.addSteps.{u} (() : Unit)) = _
  have hend : ∀ (m : ℕ) (φ : nerve (DeltaN.{u} 1)ᵒᵖ ⟶ nerve (MarkedFin.{u} Unit)),
      φ = SSet.const (nerveEquiv.symm (MarkedFin.of.{u} (ι := Unit) m)) →
      lift (𝟙 _) φ ≫ lift (snd _ _) (fst _ _) ≫ nervePair _ _ ≫
          nerveMap (MarkedFin.addSteps.{u} (() : Unit)) =
        nerveMap (MarkedFin.stepsOver.{u} m) := by
    rintro m φ rfl
    ext d x
    exact congrArg ((nerveMap (MarkedFin.addSteps.{u} (() : Unit))).app d)
      (nervePair_const (MarkedFin.of.{u} (ι := Unit) m) x)
  refine cylinder_hom_ext ?_ ?_ fun x => ?_
  · refine Eq.trans ?_ (ι₀_nerveHomotopy (MarkedFin.forgetSet.{u} n)).symm
    change lift (𝟙 _) (SSet.const _) ≫ _ = _
    rw [lift_whiskerLeft_assoc, const_comp]
    refine hend n _ (congrArg SSet.const ?_)
    exact (yonedaEquiv_symm_app_zero _).trans (Edge.src_eq _)
  · refine Eq.trans ?_ (ι₁_nerveHomotopy (MarkedFin.forgetSet.{u} n)).symm
    change lift (𝟙 _) (SSet.const _) ≫ _ = _
    rw [lift_whiskerLeft_assoc, const_comp]
    refine hend 0 _ (congrArg SSet.const ?_)
    exact (yonedaEquiv_symm_app_one _).trans (Edge.tgt_eq _)
  · obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
    refine Eq.trans ?_ (component_nerveHomotopy (MarkedFin.forgetSet.{u} n) X).symm
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    rfl

end InfinityCat
