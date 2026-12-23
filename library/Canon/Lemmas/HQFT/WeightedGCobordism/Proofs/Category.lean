/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.GCobordism.Proofs.Underlying
import Canon.Published2.ExtendedSurface.Monoidal

/-!
# The category of extended `G`-surfaces and weighted `G`-cobordisms

Let `X` be a `K(G, 1)` with a base point.  An extended `G`-surface is a `G`-surface with a
Lagrangian subspace of its first real cohomology, and a weighted `G`-cobordism is a morphism of the
category `Cob^G` with an integer, its weight.  They form a category: `G`-cobordisms are composed by
gluing, and weights as in the category of extended surfaces.  There the weight of a composite is the
sum of the two weights minus the Maslov index of the three Lagrangian subspaces that meet in the
middle surface.

## Main definitions

* `HQFT.WeightedGCob E`: the category.
* `HQFT.WeightedGCob.toSurface E`: the functor to the category of extended surfaces that forgets the
  maps to `X`.
-/

open CategoryTheory Published2 AlgebraicTopology

universe v w

noncomputable section

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {G : Type w} [Group G]

/-- The **category of extended `G`-surfaces and weighted `G`-cobordisms**.  An object is a
`G`-surface with a Lagrangian subspace of its first real cohomology. -/
structure WeightedGCob (E : PointedEilenbergMacLaneOne G X x) where
  /-- The `G`-surface. -/
  toHomotopy : HomotopyXManifold.{0} X x 2
  /-- The Lagrangian subspace. -/
  lagrangian : Submodule ℝ (singularCohomologyB ℝ toHomotopy.M ℝ 1)
  /-- It is Lagrangian for the intersection form. -/
  isLagrangian : toHomotopy.surface.IsLagrangianB lagrangian

namespace WeightedGCob

variable {E : PointedEilenbergMacLaneOne G X x}

/-- The `G`-surface under an extended `G`-surface. -/
abbrev bare (M : WeightedGCob E) : GCob E :=
  .of M.toHomotopy

/-- The extended surface under an extended `G`-surface. -/
def surface (M : WeightedGCob E) : BordismB.ExtendedSurface :=
  ⟨M.toHomotopy.surface, M.lagrangian, M.isLagrangian⟩

/-- A **weighted `G`-cobordism**: a morphism of `Cob^G` with an integer, its weight. -/
@[ext]
structure Hom (M N : WeightedGCob E) where
  /-- The class of `G`-cobordisms. -/
  cobordism : M.bare ⟶ N.bare
  /-- The weight. -/
  weight : ℤ

variable {M N L : WeightedGCob E}

/-- The morphism of extended surfaces under a weighted `G`-cobordism. -/
def Hom.toSurface (f : Hom M N) : ExtendedSurface.Hom M.surface N.surface where
  bordism := (GCob.forget E).map f.cobordism
  weight := f.weight

/-- Morphisms with the same `G`-cobordism and the same morphism of extended surfaces are equal. -/
theorem Hom.ext_toSurface {f g : Hom M N} (h : f.cobordism = g.cobordism)
    (h' : f.toSurface = g.toSurface) : f = g :=
  Hom.ext h (congrArg ExtendedSurface.Hom.weight h')

/-- The composite of weighted `G`-cobordisms. -/
def Hom.comp (f : Hom M N) (g : Hom N L) : Hom M L where
  cobordism := f.cobordism ≫ g.cobordism
  weight := (f.toSurface.comp g.toSurface).weight

/-- The morphism of extended surfaces under a composite. -/
theorem Hom.toSurface_comp (f : Hom M N) (g : Hom N L) :
    (f.comp g).toSurface = f.toSurface.comp g.toSurface :=
  ExtendedSurface.Hom.ext ((GCob.forget E).map_comp _ _) rfl

attribute [local instance] ExtendedSurface.category

/-- The morphism of extended surfaces under an identity. -/
theorem Hom.toSurface_id (M : WeightedGCob E) :
    (⟨𝟙 M.bare, 0⟩ : Hom M M).toSurface = 𝟙 M.surface :=
  ExtendedSurface.Hom.ext ((GCob.forget E).map_id _) rfl

/-- `G`-cobordisms are composed by gluing, and weights as for extended surfaces. -/
instance : Category (WeightedGCob E) where
  Hom := Hom
  id M := ⟨𝟙 M.bare, 0⟩
  comp := Hom.comp
  id_comp {M N} f := Hom.ext_toSurface (Category.id_comp f.cobordism) (by
    rw [Hom.toSurface_comp, Hom.toSurface_id]
    exact Category.id_comp (X := M.surface) (Y := N.surface) f.toSurface)
  comp_id {M N} f := Hom.ext_toSurface (Category.comp_id f.cobordism) (by
    rw [Hom.toSurface_comp, Hom.toSurface_id]
    exact Category.comp_id (X := M.surface) (Y := N.surface) f.toSurface)
  assoc {M N L P} f g h := Hom.ext_toSurface (Category.assoc _ _ _) (by
    simp only [Hom.toSurface_comp]
    exact Category.assoc (W := M.surface) (X := N.surface) (Y := L.surface) (Z := P.surface)
      f.toSurface g.toSurface h.toSurface)

variable (E) in
/-- The functor that forgets the maps to `X`. -/
def toSurface : WeightedGCob E ⥤ BordismB.ExtendedSurface where
  obj := surface
  map := Hom.toSurface
  map_id := Hom.toSurface_id
  map_comp := Hom.toSurface_comp

end WeightedGCob

end HQFT

end
