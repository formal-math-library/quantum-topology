import Canon.Lemmas.CategoryTheory.Triangulated.LocalizingSubcategoryCompact
import Canon.Lemmas.InfinityCat.EquivalenceOnCompactGenerators

/-!
# Equivalences recognised on morphisms between compact generators

A colimit preserving functor of cocomplete quasicategories with triangulated homotopy categories
is an equivalence once it is bijective on the shifted morphisms between compact generators and
their images are compact generators: bijectivity spreads in the target variable to the localizing
subcategory of the generators, which is everything.

## Main results

* `InfinityCat.isEquivalence_of_bijective_on_generator_pairs`: the criterion.
-/

universe w u

open CategoryTheory Limits Pretriangulated Simplicial
open SSet (truncation)
open SSet.Truncated (mapHomotopyCategory)
open CategoryTheory.Triangulated (CompactThick.factorsFiniteSums CompactThick.sigmaRestrict
  localizing localizing_mem)

namespace InfinityCat

variable {C D : SSet.{u}} [SSet.Quasicategory C] [SSet.Quasicategory D] [UnivLE.{w, u}]
  [HasShift ((truncation 2).obj C).HomotopyCategory ℤ]
  [Preadditive ((truncation 2).obj C).HomotopyCategory]
  [HasZeroObject ((truncation 2).obj C).HomotopyCategory]
  [∀ n : ℤ, (shiftFunctor ((truncation 2).obj C).HomotopyCategory n).Additive]
  [Pretriangulated ((truncation 2).obj C).HomotopyCategory]
  [CategoryTheory.IsTriangulated ((truncation 2).obj C).HomotopyCategory]
  [LocallySmall.{w} ((truncation 2).obj C).HomotopyCategory]
  [HasShift ((truncation 2).obj D).HomotopyCategory ℤ]
  [Preadditive ((truncation 2).obj D).HomotopyCategory]
  [HasZeroObject ((truncation 2).obj D).HomotopyCategory]
  [∀ n : ℤ, (shiftFunctor ((truncation 2).obj D).HomotopyCategory n).Additive]
  [Pretriangulated ((truncation 2).obj D).HomotopyCategory]
  [CategoryTheory.IsTriangulated ((truncation 2).obj D).HomotopyCategory]
  [LocallySmall.{w} ((truncation 2).obj D).HomotopyCategory]

/-- **Recognition of an equivalence on pairs of generators.**  A colimit preserving functor with
triangulated functor on homotopy categories that is bijective on shifted maps between compact
generators, their images being compact generators, is an equivalence. -/
theorem isEquivalence_of_bijective_on_generator_pairs (F : C ⟶ D)
    [(mapHomotopyCategory ((truncation 2).map F)).CommShift ℤ]
    [(mapHomotopyCategory ((truncation 2).map F)).IsTriangulated]
    (hC : SSet.IsCocomplete.{w} C) (hD : SSet.IsCocomplete.{w} D)
    (hF : ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) → PreservesColimitsOfShape K F)
    {ι : Type w} (S : ι → ((truncation 2).obj C).HomotopyCategory)
    (hSc : ∀ i, CompactThick.factorsFiniteSums.{w} _ (S i))
    (hSgen : ∀ X, (∀ (i : ι) (n : ℤ) (f : (S i)⟦n⟧ ⟶ X), f = 0) → IsZero X)
    (hbij : ∀ (i j : ι) (n : ℤ), Function.Bijective
      ((mapHomotopyCategory ((truncation 2).map F)).map : (S i ⟶ (S j)⟦n⟧) → _))
    (hTc : ∀ i, CompactThick.factorsFiniteSums.{w} _
      ((mapHomotopyCategory ((truncation 2).map F)).obj (S i)))
    (hTgen : ∀ X, (∀ (i : ι) (n : ℤ)
      (f : ((mapHomotopyCategory ((truncation 2).map F)).obj (S i))⟦n⟧ ⟶ X), f = 0) → IsZero X) :
    IsEquivalence F := by
  let L := mapHomotopyCategory ((truncation 2).map F)
  have := DiscreteDiagram.hasCoproducts hC
  have := DiscreteDiagram.hasCoproducts hD
  have : ∀ J : Type w, Limits.PreservesColimitsOfShape (Discrete J) L :=
    DiscreteDiagram.preservesCoproducts F hC fun _ hS => hF _ fun _ => hS
  have hall : ∀ X, localizing S X := fun X Q _ _ _ hQ =>
    CategoryTheory.Triangulated.CompactLocalizing.prop_of_compact_generators Q S
      (fun i n J Y f => by
        obtain ⟨s, hs⟩ := (CompactThick.factorsFiniteSums.{w} _).le_shift n _ (hSc i) Y f
        exact ⟨s, hs.symm.trans ((Preadditive.comp_sum _ f _).trans
          (Finset.sum_congr rfl fun _ _ => (Category.assoc _ _ _).symm))⟩) hQ hSgen X
  exact isEquivalence_of_compact_generators F hC hD hF S
    (fun i n => (CompactThick.factorsFiniteSums.{w} _).le_shift n _ (hSc i)) hSgen
    (fun i Y => CategoryTheory.Triangulated.map_bijective_from_of_localizing S (hSc i) (hTc i)
      (hbij i) (hall Y))
    (fun i n => (CompactThick.factorsFiniteSums.{w} _).le_shift n _ (hTc i)) hTgen

end InfinityCat
