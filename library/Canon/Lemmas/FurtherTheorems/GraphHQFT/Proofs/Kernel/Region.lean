/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.Region
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Bordism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Tiles.Sum

/-!
# The region of a graph between surfaces with frames

## Main results

* `FurtherTheorems.GraphHQFT.CutBordism.isRegular_region`: the triangles of two frames and those on the
  sheets of the graph make its exterior a regular region.
-/

open Set Function CategoryTheory CategoryTheory.Limits TensorCat DefectTQFT HQFT HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {S : BraidedGCrossed k G γ.GCentre} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : LabelledSurface S φ} (B : CutBordism M N) (f : Frame M R) (g : Frame N R)

namespace CutBordism

/-- **The exterior of a graph between surfaces with frames is a regular region.** -/
theorem isRegular_region (η : ∀ q, Path (B.map q) x) :
    (B.region (Sum.elim (B.inTri f) (B.outTri g)) η).IsRegular := by
  have hs := (f.isTilePattern.not.sum g.isTilePattern).rename B.mark
  rw [show Sum.elim (fun a => !M.sign a) N.sign ∘ B.mark = fun i => i.2 from
    funext B.mark_end] at hs
  have h := B.toColouredCutGraph.isRegular_region B.injective_place B.range_place (fun i q hq => ?_)
    hs η
  · rwa [show (fun t => B.place.comp (_ : C(stdSimplex ℝ (Fin 3), M.M ⊕ N.M))) =
      Sum.elim (B.inTri f) (B.outTri g) from funext fun t => by cases t <;> rfl] at h
  · rw [← B.tile_eq i q hq]
    rcases e : B.mark i with a | a <;> simp [markTile, e]

end CutBordism

end FurtherTheorems.GraphHQFT

end
