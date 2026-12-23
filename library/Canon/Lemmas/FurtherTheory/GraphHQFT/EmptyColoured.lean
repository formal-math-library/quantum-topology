/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Closed
import Canon.Lemmas.HQFT.StateSum.Cylinder.Construct

/-!
# The empty manifold as a coloured cobordism

## Main definitions

* `FurtherTheory.GraphHQFT.emptyColoured`: the empty manifold, between empty surfaces.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G)

/-- The empty manifold as a coloured cobordism. -/
def emptyColoured : ColouredCobordism (.empty S φ) (.empty S φ) :=
  (ColouredXGraph.ofXCobordism S φ (Model.emptyX X x 2).cylinderCobordism).toCobordism
    (eq_empty_of_forall_notMem fun w : Icc (0 : ℝ) 1 × PEmpty => isEmptyElim w.2)

end FurtherTheory.GraphHQFT

end
