import Canon.Lemmas.FurtherTheory.InfinityCat.InfiniteCopower
import Canon.Lemmas.InfinityCat.CompactTriangulated
import Canon.Lemmas.InfinityCat.Stable.CompactGeneratorDetects
import Canon.Lemmas.InfinityCat.Stable.PretriangulatedStructure
import Canon.Lemmas.InfinityCat.Stable.SuspensionShift
import Canon.Lemmas.FurtherNotions.StableExample.FreeModule

/-!
# Compact complexes and complexes that are not compact

In a cocomplete stable infinity-category the fibre of a map of compact objects is compact.  Over a
nonzero ring not every complex of modules is compact: the sum of countably many copies of the free
module is not.

## Main results

* `FurtherNotions.StableExample.isCardinalCompact_of_isPullbackSquare`: fibres of compact objects.
* `FurtherNotions.StableExample.exists_not_isCardinalCompact`: a complex that is not compact.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
  InfinityCat InfinityFoundations InfinityCat.DerivedHo FurtherTheory.DerivedInfinityCategory
open scoped Cardinal

namespace FurtherNotions.StableExample

/-- In a stable infinity-category with small colimits the fibre of a map of compact objects is
compact. -/
theorem isCardinalCompact_of_isPullbackSquare {C : SSet.{u}} (hC : IsStableCategory C)
    (hco : SSet.IsCocomplete.{w} C) {f x z y : C _⦋0⦌} {a : Edge f z} {b : Edge z y} {i : Edge f x}
    {g : Edge x y} {h : Edge f y} (τ₁ : Edge.CompStruct a b h) (τ₂ : Edge.CompStruct i g h)
    (hz : IsZeroVertex C z) (hp : IsPullbackSquare τ₁ τ₂)
    (hx : SSet.IsCardinalCompact.{w} ℵ₀ x) (hy : SSet.IsCardinalCompact.{w} ℵ₀ y) :
    SSet.IsCardinalCompact.{w} ℵ₀ f := by
  have := hC.quasicategory
  let _ : Preadditive (hoFunctor.obj C) := hoPreadditive hC
  let _ : HasShift (hoFunctor.obj C) ℤ := suspensionHasShift hC
  have : HasZeroObject (hoFunctor.obj C) := hasZeroObject_hoFunctor hC.exists_zero
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive :=
    additive_shiftFunctor_hoFunctor hC
  let _ : Pretriangulated (hoFunctor.obj C) := cofiberPretriangulated hC (suspensionShiftIso hC)
  let K : ObjectProperty (hoFunctor.obj C) := fun X => SSet.IsCardinalCompact.{w} ℵ₀ X.as.as
  obtain ⟨_, _⟩ := isTriangulated_of_iff_isCardinalCompact (suspensionShiftIso hC)
    (fun _ => Iff.rfl) hC (hasColimitsOfShape_of_isCocomplete hco fun _ => inferInstance)
    ⟨x, hx⟩ K fun _ => Iff.rfl
  obtain ⟨p, q, r, hT⟩ := exists_distTriang_of_isPullbackSquare (φ := suspensionShiftIso hC) hC
    (fun _ => Iff.rfl) τ₁ τ₂ hz hp
  have hx' : K (hoObj x) := hx
  have hy' : K (hoObj y) := hy
  have hf : K (hoObj f) := K.ext_of_isTriangulatedClosed₁ (Triangle.mk p q r) hT hx' hy'
  exact hf

attribute [local instance] HasDerivedCategory.standard in
/-- Over a nonzero ring some complex of modules is `ℵ₁`-compact and not compact: a sum of countably
many copies of the free module. -/
theorem exists_not_isCardinalCompact (R : Type u) [Ring R] [Nontrivial R] :
    ∃ x : (derivedInfinityCategory (ModuleCat.{u} R)) _⦋0⦌,
      SSet.IsCardinalCompact.{u} (Cardinal.aleph 1) x ∧ ¬ SSet.IsCardinalCompact.{u} ℵ₀ x := by
  let C := derivedInfinityCategory (ModuleCat.{u} R)
  have hC : IsStableCategory C := isStableCategory_derivedInfinityCategory (ModuleCat.{u} R)
  have := hC.quasicategory
  have := locallySmall_hoFunctor_derived R
  let _ : Preadditive (hoFunctor.obj C) := hoPreadditive hC
  let _ : HasShift (hoFunctor.obj C) ℤ := suspensionHasShift hC
  have : HasZeroObject (hoFunctor.obj C) := hasZeroObject_hoFunctor hC.exists_zero
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive :=
    additive_shiftFunctor_hoFunctor hC
  let _ : Pretriangulated (hoFunctor.obj C) := cofiberPretriangulated hC (suspensionShiftIso hC)
  obtain ⟨x, i, hi⟩ := exists_vertex_replacement.{u}
    ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))
  refine FurtherTheory.exists_copower_not_isCardinalCompact hC
    (isCocomplete_derivedInfinityCategory.{u} (ModuleCat.{u} R)) (factorsFiniteSums_free i)
    (fun X hX => ?_) fun h₀ => ?_
  · refine isZero_of_isCompactGenerator (φ := suspensionShiftIso hC) hC (fun _ => Iff.rfl)
      (isCompactGenerator_free i) fun n g => ?_
    have := hX n ((hoObj x : hoFunctor.obj C)⟦n⟧).as.as
      ((isShift_iff (suspensionShiftIso hC) hC n x _).2 ⟨Iso.refl _⟩)
    exact @Subsingleton.elim _ this g 0
  · let F : hoFunctor.obj C ⥤ DerivedCategory (ModuleCat.{u} R) := toDerived _
    have : F.IsEquivalence := isEquivalence_toDerived.{_, u}
    obtain ⟨e⟩ := nonempty_toDerived_iso i
    have h₁ := IsZero.of_full_of_faithful_of_isZero (shiftFunctor _ (-(0 : ℤ))) _
      ((F.map_isZero h₀).of_iso e.symm)
    exact not_subsingleton R (ModuleCat.isZero_iff_subsingleton.1
      (IsZero.of_full_of_faithful_of_isZero (DerivedCategory.singleFunctor _ 0) _ h₁))

end FurtherNotions.StableExample
