import Canon.Lemmas.FurtherTheory.LinearFunctors.Tensors
import Canon.Lemmas.FurtherTheory.ModuleAlong.ActionColimits
import Canon.Lemmas.InfinityCat.EquivalencePrecomp
import Canon.Lemmas.InfinityCat.LinearTransform.Restriction
import Canon.Lemmas.Quasicategory.CurryEvaluation

/-!
# A monoidal infinity-category as a module over itself

A monoidal infinity-category `A` acts on itself.  The objects of this module are those of `A`, their
tensor products are the tensor products of `A`, and tensoring with the unit is an equivalence.

## Main definitions

* `FurtherTheory.UnitValue.source₀`: the objects of the module, as objects of `A`.
* `FurtherTheory.UnitValue.Tensors.value₀`: the tensor products.

## Main results

* `FurtherTheory.UnitValue.exists_unit`
* `FurtherTheory.UnitValue.areNaturallyEquivalent_value₀`
* `FurtherTheory.UnitValue.isEquivalence_unit_right`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat leftModuleOfFunctor
open MonoidalClosed (uncurry)

namespace FurtherTheory.UnitValue

variable {A M K : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- The objects of `A` as a module over itself, as objects of `A`. -/
noncomputable def source₀ (p : A ⟶ NDelta.{u} 1) :
    (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) ⟶ (deltaUnderlying 1 p : SSet.{u}) :=
  ModuleAlong.fibreSource (isMonoidalFunctor_id p).1 0

/-- The objects of `A` as a module over itself are its marked sources. -/
theorem source₀_ι : source₀ p ≫ (deltaUnderlying 1 p).ι =
    (tensoredUnderlying p (toAlgebra p (𝟙 A))).ι ≫ source p (𝟙 A) :=
  ModuleAlong.fibreSource_ι _ 0

/-- The objects of `A` as a module over itself are the objects of `A`. -/
theorem isEquivalence_source₀ (hp : IsDeltaMonoidal 1 p) :
    InfinityCat.IsEquivalence (source₀ p) :=
  ModuleAlong.isEquivalence_fibreSource_zero hp hp (isMonoidalFunctor_id p).1

/-- A monoidal infinity-category has a unit among its objects as a module over itself. -/
theorem exists_unit (hp : IsDeltaMonoidal 1 p) :
    ∃ u₀, IsMonoidalUnit p ((source₀ p).app _ u₀) := by
  obtain ⟨F, -, -, -, G, -⟩ := hp.segal fun _ => ⦋0⦌
  have : IsEmpty (DeltaN.Cell fun _ : Fin 1 => ⦋0⦌) := ⟨fun c => (c 0).elim0⟩
  obtain ⟨U, hU⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp.isCoCartesianFibration
    (NDelta.edgeOf.{u} (SimplexCategory.σ (0 : Fin 1)))
  have hx : IsMonoidalUnit p (U.app _ (SSet.yonedaEquiv (Pi.lift isEmptyElim ≫ G))) :=
    ⟨hp, U, _, Edge.id _, hU, isInvertibleEdge_id _⟩
  obtain ⟨_, _, s, -, h⟩ := isEquivalence_source₀ hp
  obtain ⟨e, he⟩ := h.symm.exists_edge _
  exact ⟨_, FoundationalLemmas.MonoidalTensor.isMonoidalUnit_of_isInvertibleEdge hx he⟩

section Value

variable (E : Tensors p (toAlgebra p (𝟙 A)))

/-- The tensor products of the objects of `A`, as a module over itself, with those of `M`. -/
noncomputable def Tensors.value₀ (E : Tensors p r) :
    (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) ⊗ (tensoredUnderlying p r : SSet.{u}) ⟶
      (tensoredUnderlying p r : SSet.{u}) :=
  Subcomplex.lift ((tensoredUnderlying p (toAlgebra p (𝟙 A))).ι ▷ _ ≫ E.value)
    (range_le_fibre (r ≫ p) _ _ (by
      rw [Category.assoc, reassoc_of% E.value_comp, whiskerRight_fst_assoc, fibre_ι_comp,
        comp_const]))

/-- They are values of the tensor products. -/
theorem Tensors.value₀_ι (E : Tensors p r) : E.value₀ ≫ (tensoredUnderlying p r).ι =
    (tensoredUnderlying p (toAlgebra p (𝟙 A))).ι ▷ _ ≫ E.value :=
  Subcomplex.lift_ι _ _

/-- The functor of underlying infinity-categories of the tensor products with an object. -/
theorem Tensors.underlying_eq (E : Tensors p r) {m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌}
    (h : IsLinearFunctor p (toAlgebra p (𝟙 A)) r (lift (𝟙 _) (SSet.const m) ≫ E.value)) :
    h.underlying = lift (𝟙 _) (SSet.const m) ≫ E.value₀ := by
  have e : h.underlying ≫ (tensoredUnderlying p r).ι =
      (tensoredUnderlying p (toAlgebra p (𝟙 A))).ι ≫ lift (𝟙 _) (SSet.const m) ≫ E.value := rfl
  rw [← cancel_mono (tensoredUnderlying p r).ι, Category.assoc, E.value₀_ι, e]
  simp only [← Category.assoc]
  rfl

/-- In `A` as a module over itself they are the tensor products of `A`. -/
theorem areNaturallyEquivalent_value₀ (hp : IsDeltaMonoidal 1 p)
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶
      deltaUnderlying 1 p} (hT : IsMonoidalProduct p T) :
    AreNaturallyEquivalent (E.value₀ ≫ source₀ p) ((source₀ p ⊗ₘ source₀ p) ≫ T) := by
  have hid := isMonoidalFunctor_id p
  have hM := LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp hp hid
  have := hp.isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 p : SSet.{u}) := quasicategory_fibre p _
  obtain ⟨T', hT'⟩ := ModuleAlong.exists_isActionFunctor hM
  have h₁ : AreNaturallyEquivalent (E.value₀ ≫ source₀ p) ((source₀ p ▷ _ ≫ T') ≫ source₀ p) :=
    (E.areNaturallyEquivalent_value hM hT' E.value₀_ι).comp_right (source₀ p)
  have h₂ : AreNaturallyEquivalent (source₀ p ▷ _ ≫ T' ≫ source₀ p)
      (source₀ p ▷ _ ≫ (fibreMap (𝟙 A) hid.1 (NDelta.corolla 1) ⊗ₘ source₀ p) ≫ T) :=
    (ModuleAlong.areNaturallyEquivalent_action hp hid hT' hT).comp_left (source₀ p ▷ _)
  have e : fibreMap (𝟙 A) hid.1 (NDelta.corolla 1) = 𝟙 _ :=
    (cancel_mono (deltaUnderlying 1 p).ι).1 ((Subcomplex.lift_ι _ _).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  rw [Category.assoc] at h₁
  refine h₁.trans (Eq.mp (congrArg (AreNaturallyEquivalent _) ?_) h₂)
  rw [e, ← Category.assoc]
  rfl

variable {u₀ : (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) _⦋0⦌}

/-- Tensoring with the unit from the right is an equivalence. -/
theorem isEquivalence_unit_right (hp : IsDeltaMonoidal 1 p)
    (hu : IsMonoidalUnit p ((source₀ p).app _ u₀)) :
    InfinityCat.IsEquivalence (lift (𝟙 _) (SSet.const u₀) ≫ E.value₀) := by
  obtain ⟨T, hT⟩ := hp.exists_isMonoidalProduct
  have hS := isEquivalence_source₀ hp
  obtain ⟨_, _, -⟩ := id hS
  refine hS.of_comp_right (hS.of_areNaturallyEquivalent (AreNaturallyEquivalent.symm ?_))
  have h₁ := (areNaturallyEquivalent_value₀ E hp hT).comp_left (lift (𝟙 _) (SSet.const u₀))
  have h₂ := (FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_unit_right hT hu).comp_left
    (source₀ p)
  have e : lift (𝟙 _) (SSet.const u₀) ≫ (source₀ p ⊗ₘ source₀ p) ≫ T =
      source₀ p ≫ lift (𝟙 _) (SSet.const ((source₀ p).app _ u₀)) ≫ T := by
    rw [lift_map_assoc, comp_lift_assoc, const_comp, comp_const, Category.comp_id,
      Category.id_comp]
  rw [e] at h₁
  rw [Category.comp_id] at h₂
  rw [Category.assoc]
  exact h₁.trans h₂

end Value

/-- The value at an object `x` of the functors underlying linear functors. -/
theorem linearFunctorsForget_comp_evalAt {N : SSet.{u}} {r' : N ⟶ A}
    (x : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌) :
    linearFunctorsForget p r r' ≫ SSet.evalAt _ x ≫ (tensoredUnderlying p r').ι =
      lift (SSet.const x.1) (𝟙 _) ≫ uncurry (linearFunctors p r r').ι := by
  rw [linearFunctorsForget, reassoc_of% curry_comp_evalAt, Subcomplex.lift_ι,
    lift_whiskerRight_assoc, const_comp]
  rfl

end FurtherTheory.UnitValue
