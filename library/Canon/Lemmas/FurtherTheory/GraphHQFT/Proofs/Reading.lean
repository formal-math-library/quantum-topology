/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.Frames
import Canon.Lemmas.FurtherTheory.GraphHQFT.Reading

/-!
# Two readings of a coloured graph

The vectors of a surgery theory do not depend on the reading of a coloured graph.

## Main results

* `FurtherTheory.GraphHQFT.ColouredMappedGraph.Reading.moved`: two readings differ by their tracks.
-/

universe w w' v' v u

open CategoryTheory TensorCat

noncomputable section

namespace FurtherTheory.GraphHQFT.ColouredMappedGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- Two readings differ by their tracks. -/
theorem Reading.moved {P : ColouredMappedGraph S φ} (r r' : P.Reading) (hP : P.IsFilling) :
    Moved (r.toFilling hP).colouring (r'.toFilling hP).colouring :=
  ⟨_, _, _, r.frame.isMoved r'.frame hP.2 r.mk_arcPath r'.mk_arcPath r.mk_couponPath
    r'.mk_couponPath r.colour_mem r'.colour_mem⟩

end FurtherTheory.GraphHQFT.ColouredMappedGraph
