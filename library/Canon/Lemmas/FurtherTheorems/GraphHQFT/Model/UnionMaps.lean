/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Graph

/-!
# The maps of the ends of a disjoint union

The maps to `X` of the incoming and of the outgoing surface of a disjoint union of coloured graphs
are those of the two graphs.

## Main results

* `FurtherTheorems.GraphHQFT.ExactGraph.DisjointUnion.charMap₀_i` and its three companions.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT

universe w w' v' v u

namespace FurtherTheorems.GraphHQFT.ExactGraph.DisjointUnion

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {P₀ P₁ Q : ExactGraph S φ} (D : DisjointUnion P₀ P₁ Q)

theorem charMap₀_i {m : P₀.Surface₀} {m' : Q.Surface₀} (h : m'.1 = D.base₀.i m.1) :
    Q.charMap₀ m' = P₀.charMap₀ m := by
  rw [← D.g.2.1, ← D.g₀.2.1]
  exact D.isPart₀.2.2.2 ⟨_, m.2⟩ ⟨_, m'.2⟩
    ((congrArg Q.space.incl₀ h).trans (D.incl₀_i _).symm)

theorem charMap₀_j {m : P₁.Surface₀} {m' : Q.Surface₀} (h : m'.1 = D.base₀.j m.1) :
    Q.charMap₀ m' = P₁.charMap₀ m := by
  rw [← D.g.2.1, ← D.g₁.2.1]
  exact D.isPart₁.2.2.2 ⟨_, m.2⟩ ⟨_, m'.2⟩
    ((congrArg Q.space.incl₀ h).trans (D.incl₀_j _).symm)

theorem charMap₁_i {m : P₀.Surface₁} {m' : Q.Surface₁} (h : m'.1 = D.base₁.i m.1) :
    Q.charMap₁ m' = P₀.charMap₁ m := by
  rw [← D.g.2.2, ← D.g₀.2.2]
  exact D.isPart₀.2.2.2 ⟨_, m.2⟩ ⟨_, m'.2⟩
    ((congrArg Q.space.incl₁ h).trans (D.incl₁_i _).symm)

theorem charMap₁_j {m : P₁.Surface₁} {m' : Q.Surface₁} (h : m'.1 = D.base₁.j m.1) :
    Q.charMap₁ m' = P₁.charMap₁ m := by
  rw [← D.g.2.2, ← D.g₁.2.2]
  exact D.isPart₁.2.2.2 ⟨_, m.2⟩ ⟨_, m'.2⟩
    ((congrArg Q.space.incl₁ h).trans (D.incl₁_j _).symm)

end FurtherTheorems.GraphHQFT.ExactGraph.DisjointUnion
