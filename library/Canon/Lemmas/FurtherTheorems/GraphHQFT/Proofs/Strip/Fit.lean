/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.Tiles.Fit
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Entry

/-!
# Boxes that end in the tiles of frames

A coloured cobordism is isomorphic to one whose boxes end in the tiles of given frames of its ends.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.exists_fits`
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : ColouredSurface S φ}

/-- **Boxes that end in the tiles of frames.** -/
theorem ColouredCobordism.exists_fits (P : ColouredCobordism M N) (a : Frame M) (b : Frame N) :
    ∃ Q, P.Same Q ∧ Q.source.Fits a ∧ Q.target.Fits b :=
  P.exists_fitsTiles a.toTiles b.toTiles

end FurtherTheory.GraphHQFT

end
