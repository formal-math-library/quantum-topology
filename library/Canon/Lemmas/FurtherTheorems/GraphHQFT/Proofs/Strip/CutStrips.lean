/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.StripMap

/-!
# The strips of a composite

The surface between both parts of a composite cuts the strips of its ribbon graph.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.IsCut`: the strips of a composite are those
  of both parts.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- The point of a strip with given coordinates. -/
def RibbonGraph.StripMap.point {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} (A : Γ.StripMap)
    (h : Fin Γ.arcs × Bool) (p : ℝ × ℝ) : W.W :=
  RibbonGraph.block (h, false) ((A.map h p).1, 0, (A.map h p).2)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {R : ColouredCobordism M N}
  {Q : ColouredCobordism L N}

/-- **The strips of a composite are those of both parts**, cut in the middles of the inserted
coupons. -/
structure ColouredCobordism.Composite.IsCut (K : P.Composite R Q) (A : P.graph.StripMap)
    (A' : R.graph.StripMap) (B : Q.graph.StripMap) : Prop where
  left : ∀ h, ∀ p ∈ RibbonGraph.stripBox, B.point (K.part₀.arc h.1, h.2) p = K.j₀ (A.point h p)
  right : ∀ h, ∀ p ∈ RibbonGraph.stripBox, B.point (K.part₁.arc h.1, h.2) p = K.j₁ (A'.point h p)

end FurtherTheory.GraphHQFT

end
