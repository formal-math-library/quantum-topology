import Canon.InfinityCat.AccessibleTStructure
import Canon.Lemmas.FurtherTheory.TStructure.Degrees
import Canon.Lemmas.InfinityCat.DerivedCategory.LocallySmall
import Canon.Lemmas.InfinityCat.Generation.FullColimitClosed
import Canon.Lemmas.InfinityCat.PresentableGenerators.Filtered
import Canon.Lemmas.FurtherNotions.StableExample.FreeModule

/-!
# The t-structure of the derived infinity-category of a ring is accessible

The free modules in all degrees are compact and detect invertible edges, so the derived
infinity-category of modules over a ring is presentable.  The objects without homology in negative
degrees are closed under colimits, and the free modules in nonnegative degrees detect invertible
edges between them, so they form a presentable infinity-category too.

See more: Lurie, *Higher algebra*, Proposition 1.3.5.21.

## Main results

* `FurtherNotions.StableExample.isClosedUnderSmallColimits_connective`: connective objects are closed
  under colimits, for every t-structure.
* `FurtherNotions.StableExample.isPresentable_derived`
* `FurtherNotions.StableExample.isPresentableClass_derivedGE`
* `FurtherNotions.StableExample.isAccessibleTStructure_derived`
-/

universe w u

open CategoryTheory Limits Simplicial SSet InfinityCat InfinityCat.DerivedHo
  FurtherTheory.DerivedInfinityCategory
open scoped Cardinal

noncomputable section

namespace FurtherNotions.StableExample

/-- The connective objects of a t-structure are closed under colimits. -/
theorem isClosedUnderSmallColimits_connective {C : SSet.{u}} {P Q : Set (C _⦋0⦌)}
    (h : IsTStructure C P Q) : IsClosedUnderSmallColimits.{w} C P := fun _ _ _ _ hp hc =>
  have hP : connectiveFrom C P 0 = P :=
    Set.ext fun x => ⟨fun ⟨_, hy, e⟩ => h.connective_of_iso e hy, fun hx => ⟨x, hx, ⟨Iso.refl _⟩⟩⟩
  hP.subset (FurtherTheory.coconeApex_mem_connectiveFrom h 0 hc fun k => hP.superset (hp k))

variable (R : Type u) [Ring R]

/-- Homology gives the derived infinity-category of modules a t-structure. -/
theorem isTStructure_derived :
    IsTStructure (derivedInfinityCategory (ModuleCat.{u} R)) (derivedGE (ModuleCat.{u} R) 0)
      (derivedLE (ModuleCat.{u} R) 0) :=
  InfinityCat.isTStructure_derived.{u} _ (isStableCategory_derivedInfinityCategory _)
    (hasConeCofibres_derived _)

/-- The mapping spaces of the derived infinity-category of modules have small models. -/
theorem exists_small_homSpace (a b : (derivedInfinityCategory (ModuleCat.{u} R)) _⦋0⦌) :
    ∃ (Y : SSet.{u + 1}) (_ : ∀ n, Small.{u} (Y.obj n))
      (f : Y ⟶ homSpace (derivedInfinityCategory (ModuleCat.{u} R)) a b),
        SSet.IsWeakEquivalence f :=
  ⟨_, small_homSpace_derived a b, 𝟙 _, isWeakEquivalence_of_isIso _⟩

/-- The free module has a replacement in the derived infinity-category in every degree. -/
theorem exists_free_vertices :
    ∃ (s : ℤ → (derivedInfinityCategory (ModuleCat.{u} R)) _⦋0⦌)
      (i : ∀ n, (CochainComplex.singleFunctor (ModuleCat.{u} R) n).obj
        (ModuleCat.of R (Shrink.{u} R)) ⟶ complexOf (s n)),
      (∀ n, QuasiIso (i n)) ∧ ∀ n, IsCompactGenerator.{u} (s n) := by
  choose s i hi using fun n : ℤ => exists_vertex_replacement.{u}
    ((CochainComplex.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R (Shrink.{u} R)))
  let e : ModuleCat.of R R ≅ ModuleCat.of R (Shrink.{u} R) :=
    (Shrink.linearEquiv R R).symm.toModuleIso
  exact ⟨s, i, hi, fun n => isCompactGenerator_free
    ((CochainComplex.singleFunctor (ModuleCat.{u} R) n).map e.hom ≫ i n)⟩

/-- **The derived infinity-category of modules over a ring is presentable.** -/
theorem isPresentable_derived [Quasicategory (derivedInfinityCategory (ModuleCat.{u} R))] :
    InfinityCat.IsPresentable.{u} (derivedInfinityCategory (ModuleCat.{u} R)) := by
  obtain ⟨s, i, hi, hs⟩ := exists_free_vertices R
  exact isPresentable_of_detectsInvertible (isCocomplete_derivedInfinityCategory _)
    (exists_small_homSpace R) Cardinal.isRegular_aleph0 (Set.range s)
    (Set.forall_mem_range.2 fun n => (hs n).1)
    (detectsInvertible_derived (ModuleCat.isSeparator.{u} R) s i)

/-- **The complexes without homology in negative degrees form a presentable infinity-category.** -/
theorem isPresentableClass_derivedGE :
    IsPresentableClass.{u} (derivedInfinityCategory (ModuleCat.{u} R))
      (derivedGE (ModuleCat.{u} R) 0) := by
  have := quasicategory_derivedInfinityCategory (ModuleCat.{u} R)
  obtain ⟨s, i, hi, hs⟩ := exists_free_vertices R
  have hcl := isClosedUnderSmallColimits_connective.{u} (isTStructure_derived R)
  have hco := isCocomplete_derivedInfinityCategory.{u} (ModuleCat.{u} R)
  have hmem : ∀ n : {n : ℤ // n ≤ -0}, s n.1 ∈ derivedGE (ModuleCat.{u} R) 0 := fun n j hj =>
    (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) n.1 _ (-j)
      (by have := n.2; omega)).of_iso ((homologyReindexIso _ (-j) j (neg_neg j)).symm ≪≫
        (asIso (HomologicalComplex.homologyMap (i n.1) (-j))).symm)
  let t : {n : ℤ // n ≤ -0} → (InfinityCat.fullSubcomplex
      (derivedInfinityCategory (ModuleCat.{u} R)) (derivedGE (ModuleCat.{u} R) 0) :
        SSet.{u + 1}) _⦋0⦌ :=
    fun n => ⟨s n.1, (vertex_mem_fullSubcomplex_iff _).2 (hmem n)⟩
  exact ⟨inferInstance, isPresentable_of_detectsInvertible
    (fun K hK p => (hcl.exists_isColimitCocone hco K hK p).imp fun _ h => h.1)
    (exists_small_homSpace_fullSubcomplex (exists_small_homSpace R)) Cardinal.isRegular_aleph0
    (Set.range t) (Set.forall_mem_range.2 fun n => hcl.isCardinalCompact hco (t n) (hs n.1).1)
    (detectsInvertible_derivedGE (ModuleCat.isSeparator.{u} R) 0 t fun n => i n.1)⟩

/-- **The t-structure of the derived infinity-category of modules is accessible.** -/
theorem isAccessibleTStructure_derived :
    IsAccessibleTStructure.{u} (derivedInfinityCategory (ModuleCat.{u} R))
      (derivedGE (ModuleCat.{u} R) 0) (derivedLE (ModuleCat.{u} R) 0) :=
  have := quasicategory_derivedInfinityCategory (ModuleCat.{u} R)
  ⟨⟨this, isPresentable_derived R⟩, isTStructure_derived R, isPresentableClass_derivedGE R⟩

end FurtherNotions.StableExample
