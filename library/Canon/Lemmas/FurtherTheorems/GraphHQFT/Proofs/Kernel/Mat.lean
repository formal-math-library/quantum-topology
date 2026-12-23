/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Upright
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Turn.Cobordism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Form

/-!
# Matrices of coloured cobordisms

The matrix of a coloured upright graph between coloured surfaces is that of a refinement with cut
arcs.  A coloured cobordism is made upright by turning coupons.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightBordism.mat`: the matrix of an upright graph in two frames.
* `FurtherTheorems.GraphHQFT.GraphCobordism.mat`: the matrix of a coloured cobordism in two frames.
-/

open CategoryTheory CategoryTheory.Limits TensorCat DefectTQFT HQFT HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction FurtherProofs.HQFTComparison
open scoped Classical

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)] [Nonempty R.Label]
  {hγ : γ.IsGFusion k} [IsIdempotentComplete C] {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A}
  {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : LabelledSurface (Crossing.structure' hγ.anchor cr) φ} (f : Frame M R) (g : Frame N R)

/-- **The matrix of an upright graph** in two frames: that of any refinement with cut arcs. -/
def UprightBordism.mat (P : UprightBordism M N) : Matrix g.State f.State k :=
  if h : ∃ B : CutBordism M N, Nonempty (B.upright.Refinement P) then h.choose.mat f g else 0

variable [RightRigidCategory γ.GCentre]

/-- **The matrix of a coloured cobordism** in two frames: that of the upright graph that is made of
it by turning coupons, and zero if there is none. -/
def GraphCobordism.mat (W : GraphCobordism M N) : Matrix g.State f.State k :=
  if h : W.IsStraight then
    (form (h.isUprightAt W.nonempty_extension.some) (g := W.straightRep _)
      (Classical.arbitrary _)).mat f g
  else 0

end FurtherTheorems.GraphHQFT

end
