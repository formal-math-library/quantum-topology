import Canon.Lemmas.CategoryTheory.Triangulated.EssSurjGenerators
import Canon.Lemmas.CategoryTheory.Triangulated.ImageHomBijective
import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Canon.Lemmas.InfinityCat.EquivalenceOfHomotopyCategory
import Canon.Lemmas.InfinityCat.Generation.PreservesCoproducts
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial

/-!
# Equivalences of stable infinity-categories recognised on compact generators

Let `F` be a colimit preserving functor of cocomplete quasicategories whose homotopy categories
are triangulated, `F` inducing a triangulated functor.  If `F` is bijective on the homotopy
classes of maps from compact generators to all objects and their images are compact generators,
then it is an equivalence.  The properties pass from the generators to all objects in the
homotopy categories, and a functor that preserves finite colimits is an equivalence as soon as it
is one on homotopy categories.

See more: Lurie, *Higher Algebra*, proof of Theorem 7.1.2.1.

## Main results

* `InfinityCat.isEquivalence_of_compact_generators`: the criterion.
-/

universe w u

open CategoryTheory Limits Pretriangulated Simplicial
open SSet (truncation)
open SSet.Truncated (mapHomotopyCategory)
open CategoryTheory.Triangulated (CompactThick.factorsFiniteSums CompactThick.sigmaRestrict
  CompactLocalizing.finitelySupported)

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

/-- **Recognition of an equivalence on compact generators.**  A colimit preserving functor with
triangulated functor on homotopy categories, bijective on maps out of compact generators whose
images are compact generators, is an equivalence. -/
theorem isEquivalence_of_compact_generators (F : C ⟶ D)
    [(mapHomotopyCategory ((truncation 2).map F)).CommShift ℤ]
    [(mapHomotopyCategory ((truncation 2).map F)).IsTriangulated]
    (hC : SSet.IsCocomplete.{w} C) (hD : SSet.IsCocomplete.{w} D)
    (hF : ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) → PreservesColimitsOfShape K F)
    {ι : Type w} (S : ι → ((truncation 2).obj C).HomotopyCategory)
    (hSc : ∀ (i : ι) (n : ℤ), CompactThick.factorsFiniteSums.{w} _ ((S i)⟦n⟧))
    (hSgen : ∀ X, (∀ (i : ι) (n : ℤ) (f : (S i)⟦n⟧ ⟶ X), f = 0) → IsZero X)
    (hbij : ∀ (i : ι) (Y : ((truncation 2).obj C).HomotopyCategory),
      Function.Bijective ((mapHomotopyCategory ((truncation 2).map F)).map : (S i ⟶ Y) → _))
    (hTc : ∀ (i : ι) (n : ℤ), CompactThick.factorsFiniteSums.{w} _
      (((mapHomotopyCategory ((truncation 2).map F)).obj (S i))⟦n⟧))
    (hTgen : ∀ X, (∀ (i : ι) (n : ℤ)
      (f : ((mapHomotopyCategory ((truncation 2).map F)).obj (S i))⟦n⟧ ⟶ X), f = 0) → IsZero X) :
    IsEquivalence F := by
  let L := mapHomotopyCategory ((truncation 2).map F)
  have := DiscreteDiagram.hasCoproducts hC
  have := DiscreteDiagram.hasCoproducts hD
  have : ∀ J : Type w, Limits.PreservesColimitsOfShape (Discrete J) L :=
    DiscreteDiagram.preservesCoproducts F hC fun _ hS => hF _ fun _ => hS
  have hall : ∀ X Y, Function.Bijective (L.map : (X ⟶ Y) → _) :=
    (𝟭 _).imageHomBijective_of_compact_generators L S
      (fun i n J Y f => by
        obtain ⟨s, hs⟩ := hSc i n Y f
        exact ⟨s, hs.symm.trans ((Preadditive.comp_sum _ f _).trans
          (Finset.sum_congr rfl fun _ _ => (Category.assoc _ _ _).symm))⟩) hSgen hbij
  have : L.Full := ⟨fun {X Y} => (hall X Y).2⟩
  have : L.Faithful := ⟨fun {X Y} => @(hall X Y).1⟩
  have := L.essSurj_of_compact_generators (fun i => L.obj (S i))
    (fun i n J Y f => by
      obtain ⟨s, hs⟩ := hTc i n Y f
      exact ⟨s, hs.symm.trans ((Preadditive.comp_sum _ f _).trans
        (Finset.sum_congr rfl fun _ _ => (Category.assoc _ _ _).symm))⟩)
    hTgen fun i => ⟨S i, ⟨Iso.refl _⟩⟩
  have hsmall : ∀ (n : ℕ) d, Small.{w} ((∂Δ[n + 1] : SSet.{u}).obj d) := fun n d => inferInstance
  have hL : L.IsEquivalence := { }
  exact isEquivalence_of_homotopyCategory (C := ⟨C, inferInstance⟩) (D := ⟨D, inferInstance⟩)
    (ObjectProperty.homMk F)
    (fun n p => by
      obtain ⟨c, hc⟩ := hC _ (hsmall n) p
      exact ⟨SSet.coconeCylinder c, SSet.coconeApex c, SSet.ι₀_coconeCylinder c,
        isColimitCocone_of_sset hc⟩)
    (fun n => hF _ (hsmall n)) hL

end InfinityCat
