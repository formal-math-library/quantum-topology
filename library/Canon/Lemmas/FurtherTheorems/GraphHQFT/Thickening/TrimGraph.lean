/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Boxes
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.JunctionSeam
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.SeamGraph

/-!
# The graphs of a composite in boxes that are cut straight

Both parts of a composite of coloured cobordisms and the whole get boxes that the surface between
the parts cuts straight.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.Trim.left`, `right` and `whole`: the graphs
  with these boxes.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.ColouredCobordism.Composite.Trim

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {R : ColouredCobordism M N}
  {Q : ColouredCobordism L N} {K : P.Composite R Q} (T : K.Trim)

/-- The first part. -/
def left : GGraph X x :=
  P.toXGraph.withBoxes T.isSeam_left.sameStrata.support_eq

/-- The second part. -/
def right : GGraph X x :=
  R.toXGraph.withBoxes T.isSeam_right.sameStrata.support_eq

/-- The whole graph. -/
def whole : GGraph X x :=
  Q.toXGraph.withBoxes T.narrowing.rebox.sameStrata.support_eq

end FurtherTheory.GraphHQFT.ColouredCobordism.Composite.Trim

end
