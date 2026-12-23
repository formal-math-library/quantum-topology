/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.HQFT.Extended.Elbows
import Canon.Lemmas.HQFT.WeightedGCobordism.Proofs.Relations
import Canon.Lemmas.TensorCat.RankFiniteness.Transport
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Weighted `G`-cobordisms between surfaces with maps

Every extended `G`-surface is isomorphic to one with a given map to `X`.  So the extended X-surfaces
and the weighted `G`-cobordisms between them form a category that is equivalent, as a braided
category, to that of the extended `G`-surfaces.

## Main definitions and results

* `HQFT.WeightedXCob E`: the category of extended X-surfaces and weighted `G`-cobordisms, which is
  braided for the disjoint union.
* `HQFT.WeightedXCob.isEquivalence`: it is equivalent to the category of extended `G`-surfaces.
-/

open CategoryTheory MonoidalCategory ComplementaryLemmas AlgebraicTopology DefectTQFT
  ShortProofs.SurgeryHQFT

universe v w

noncomputable section

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {G : Type w} [Group G]
  {E : PointedEilenbergMacLaneOne G X x}

open WeightedGCob

variable (E) in
/-- The category of extended X-surfaces and weighted `G`-cobordisms. -/
abbrev WeightedXCob :=
  InducedCategory (WeightedGCob E) of

namespace WeightedXCob

/-- The disjoint union of two extended X-surfaces. -/
def sum (M N : ExtendedXSurface X x) : ExtendedXSurface X x :=
  unionSurface M N (DisjointSum.union M.toXManifold N.toXManifold)

/-- The disjoint union of two extended X-surfaces is one. -/
def isSum (M N : ExtendedXSurface X x) : M.DisjointUnion N (sum M N) :=
  unionData M N _

variable (X x) in
/-- The empty surface has no points. -/
instance isEmpty_emptySurface : IsEmpty (emptySurface X x).toXManifold.M :=
  inferInstanceAs (IsEmpty (Model.emptyX X x 2).M)

/-- The empty surface is the unit. -/
def emptyIso : 𝟙_ (WeightedGCob E) ≅ of (emptySurface X x) :=
  WeightedGCob.unitIso _ (isEmpty_emptySurface X x)

/-- The product is the disjoint union and the unit is the empty surface. -/
instance : MonoidalCategoryStruct (WeightedXCob E) where
  tensorObj := sum
  whiskerLeft M _ _ f :=
    InducedCategory.homMk ((join (isSum M _)).inv ≫ of M ◁ f.hom ≫ (join (isSum M _)).hom)
  whiskerRight f N :=
    InducedCategory.homMk ((join (isSum _ N)).inv ≫ f.hom ▷ of N ≫ (join (isSum _ N)).hom)
  tensorHom f g :=
    InducedCategory.homMk ((join (isSum _ _)).inv ≫ (f.hom ⊗ₘ g.hom) ≫ (join (isSum _ _)).hom)
  tensorUnit := emptySurface X x
  associator M N L := InducedCategory.isoMk
    (((join (isSum _ L)).symm ≪≫ ((join (isSum M N)).symm ⊗ᵢ .refl _)) ≪≫ α_ _ _ _ ≪≫
      ((.refl _ ⊗ᵢ join (isSum N L)) ≪≫ join (isSum M _)))
  leftUnitor M := InducedCategory.isoMk
    (((join (isSum _ M)).symm ≪≫ (emptyIso.symm ⊗ᵢ .refl _)) ≪≫ λ_ _)
  rightUnitor M := InducedCategory.isoMk
    (((join (isSum M _)).symm ≪≫ (.refl _ ⊗ᵢ emptyIso.symm)) ≪≫ ρ_ _)

/-- The disjoint union of extended X-surfaces is that of the extended `G`-surfaces. -/
def inducingData : Monoidal.InducingFunctorData (inducedFunctor (of (E := E))) where
  μIso M N := join (isSum M N)
  whiskerLeft_eq _ _ _ _ := rfl
  whiskerRight_eq _ _ := rfl
  tensorHom_eq _ _ := rfl
  εIso := emptyIso
  associator_eq _ _ _ := rfl
  leftUnitor_eq _ := rfl
  rightUnitor_eq _ := rfl

/-- The disjoint union makes the category monoidal. -/
instance : MonoidalCategory (WeightedXCob E) :=
  Monoidal.induced (inducedFunctor of) inducingData

instance : (inducedFunctor (of (E := E))).Monoidal :=
  Monoidal.fromInducedMonoidal (inducedFunctor of) inducingData

/-- The exchange of the pieces of a disjoint union makes the category braided. -/
instance : BraidedCategory (WeightedXCob E) :=
  .ofFullyFaithful (inducedFunctor of)

instance : (inducedFunctor (of (E := E))).Braided :=
  TensorCat.braidedOfFullyFaithful (inducedFunctor of)

/-- Every extended `G`-surface is isomorphic to an extended X-surface. -/
instance isEquivalence : (inducedFunctor (of (E := E))).IsEquivalence where
  essSurj := ⟨fun S => by
    let M : ExtendedXSurface X x := ⟨S.toHomotopy.strict, S.lagrangian, S.isLagrangian⟩
    exact ⟨M, ⟨(isoMk (N := of M) S.toHomotopy.toStrict ((congrArg (Submodule.comap · _)
      (singularCohomologyB.map_id ℝ ℝ 1)).trans (Submodule.comap_id _))).symm⟩⟩⟩

end WeightedXCob

end HQFT

end
