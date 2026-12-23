/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Colouring
import Canon.FurtherTheory.GraphHQFT.Gluing.IsoOnto

/-!
# Disjoint unions with empty surfaces

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredSurface.DisjointUnion.ofIsEmpty`: a coloured surface is its
  disjoint union with an empty one.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- A graph in a manifold without points has no strata. -/
theorem ColouredXGraph.isEmpty_stratum (P : ColouredXGraph S φ) [IsEmpty P.space.W] :
    IsEmpty P.graph.Stratum :=
  ⟨fun e => isEmptyElim (P.graph.copy e).1⟩

/-- An X-manifold is its disjoint union with one without points. -/
def _root_.HQFT.XManifold.DisjointUnion.ofIsEmpty (M N : XManifold.{0} X x 2) [IsEmpty M.M] :
    M.DisjointUnion N N where
  i := isEmptyElim
  j := id
  isLocalDiffeomorph_i m := isEmptyElim m
  isLocalDiffeomorph_j := (Diffeomorph.refl (𝓡 2) N.M ∞).isLocalDiffeomorph
  injective_i m := isEmptyElim m
  injective_j := Function.injective_id
  isPreserving_i m := isEmptyElim m
  isPreserving_j := N.orientation.isPreserving_id
  isCompl_range := by
    rw [range_id, range_eq_empty]
    exact isCompl_bot_top
  basepoints := by simp [eq_empty_of_isEmpty M.basepoints]
  charMap_i m := isEmptyElim m
  charMap_j _ := rfl

/-- An empty surface is isomorphic to the empty part of a surface. -/
def ColouredSurface.IsoOnto.ofIsEmpty (M N : ColouredSurface S φ) [IsEmpty M.M] :
    M.IsoOnto N ∅ where
  toFun := isEmptyElim
  isLocalDiffeomorph m := isEmptyElim m
  injective m := isEmptyElim m
  range_eq := range_eq_empty _
  isPreserving m := isEmptyElim m
  mem_basepoints m := isEmptyElim m
  mem_marks m := isEmptyElim m
  direction_eq a := (IsEmpty.false a.1).elim
  sign_eq a := (IsEmpty.false a.1).elim
  mapClass_comp := by
    obtain ⟨f, hf⟩ := Quotient.exists_rep N.mapClass
    obtain ⟨g, hg⟩ := Quotient.exists_rep M.mapClass
    rw [← hf, ← hg]
    exact congrArg BasedMap.HomotopyClass.mk
      (Subtype.ext (ContinuousMap.ext fun m => isEmptyElim m.1))
  colourIso {p} := isEmptyElim p.1.1
  colourIso_comp {p} := isEmptyElim p.1.1

/-- A coloured surface is its disjoint union with an empty one. -/
def ColouredSurface.DisjointUnion.ofIsEmpty (M N : ColouredSurface S φ) [IsEmpty N.M] :
    M.DisjointUnion N M where
  isCompl := isCompl_top_bot
  i := .refl M rfl
  j := .ofIsEmpty N M

end FurtherTheory.GraphHQFT

end
