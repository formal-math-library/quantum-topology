/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.MarkedPart
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.PartPortion

/-!
# Parts of coloured cobordisms as upright graphs in larger ones

A coloured cobordism is a part of another one, where its arcs may be shorter.  If both have the same
source or the same target, the colours at its marked points are identified in the same way.

## Main definitions

* `FurtherTheorems.GraphHQFT.GraphCobordism.portion`: the upright graph in the larger one.
* `FurtherTheorems.GraphHQFT.GraphCobordism.portionIso`: the isomorphism of the colourings.

## Main results

* `FurtherTheorems.GraphHQFT.GraphCobordism.compIso_colourIso_inl`,
  `FurtherTheorems.GraphHQFT.GraphCobordism.compIso_colourIso_inr`: the colours at the marked points.
-/

open Set Function CategoryTheory TensorCat
open FurtherTheory.GraphHQFT hiding tensorObj
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.GraphCobordism

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

section General

variable {M M' L L' : LabelledSurface S φ} {W₀ : GraphCobordism M M'} {W : GraphCobordism L L'}
  {g₀ : W₀.Rep} {g : W.Rep} {j : C(W₀.space.W, W.space.W)}
  {arc : Fin W₀.graph.arcs → Fin W.graph.arcs} {coupon : Fin W₀.graph.coupons → Fin W.graph.coupons}
  (F : GGraph.IsPart g₀.1 g.1 j arc coupon)
  (hc : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j) (hj : Injective j)
  (ho : W₀.space.orientation.IsPreserving W.space.orientation j)
  (h₀ : ∀ c, IsUprightAt W₀.graph c) (h : ∀ c, IsUprightAt W.graph c)

/-- **A part of a coloured cobordism as an upright graph in the larger one.** -/
def portion : (UprightGraph.ofRibbonGraph h₀).Portion (UprightGraph.ofRibbonGraph h) :=
  GraphPart.toPortion (P := (W₀.withMap g₀).toMappedGraph) (Q := (W.withMap g).toMappedGraph) F
    hc hj ho h₀ h

variable (r₀ : (W₀.withMap g₀).Reading) (r : (W.withMap g).Reading)

/-- The maps off both graphs agree. -/
theorem agree_portion : UprightGraph.Refinement.Agree (portion F hc hj ho h₀ h).map
    (W.form h r).map (W₀.form h₀ r₀).map :=
  GraphPart.agree_toPortion (P := (W₀.withMap g₀).toMappedGraph)
    (Q := (W.withMap g).toMappedGraph) F hc hj ho h₀ h

variable {F} (Φ : F.ColouringIso W₀.colouring W.colouring)

/-- **The colouring of a part is that of the larger graph**, for the upright graphs. -/
def portionIso : (portion F hc hj ho h₀ h).ColouringIso (agree_portion F hc hj ho h₀ h r₀ r)
    (W.form h r).colouring (W₀.form h₀ r₀).colouring :=
  GraphPart.portionIso (P := (W₀.withMap g₀).toMappedGraph) (Q := (W.withMap g).toMappedGraph)
    hc hj ho h₀ h Φ r₀.frame r.frame r₀.colour_mem r.colour_mem

/-- The colours at a marked point in both upright graphs are identified in the same way if they are
in both coloured cobordisms. -/
theorem compIso_colourIso_portion {a : Marks M M'} {b : Marks L L'}
    (hr : arc (W₀.freeEnds a).1 = (W.freeEnds b).1) (ec : markColour b = markColour a)
    (hm : ∀ h₁, W.markIso b = Φ.iso (W.tipTrack b).track (W₀.tipTrack a).track hr.symm 1 h₁ ≪≫
      S.action.unitIso.app _ ≪≫ W₀.markIso a ≪≫ eqToIso ec.symm) (hh) :
    S.action.compIso hh ((W.form h r).colourIso b) ((portion F hc hj ho h₀ h).arcIso
        (agree_portion F hc hj ho h₀ h r₀ r) (portionIso hc hj ho h₀ h r₀ r Φ).iso
          (r := (W₀.freeEnds a).1) hr) =
      eqToIso ec ≪≫ (W₀.form h₀ r₀).colourIso a :=
  (congrArg (S.action.compIso hh _) (GraphPart.arcIso_toPortion
    (P := (W₀.withMap g₀).toMappedGraph) (Q := (W.withMap g).toMappedGraph) hc hj ho h₀ h Φ
      r₀.frame r.frame hr)).trans (compIso_colourIso_part Φ h₀ h r₀ r hr.symm _ hh ec hm)

end General

/-- **The colours at a marked point of the source.** -/
theorem compIso_colourIso_inl {M N L : LabelledSurface S φ} {W₀ : GraphCobordism M N}
    {W : GraphCobordism M L} {g₀ : W₀.Rep} {g : W.Rep} {j : C(W₀.space.W, W.space.W)}
    {arc : Fin W₀.graph.arcs → Fin W.graph.arcs}
    {coupon : Fin W₀.graph.coupons → Fin W.graph.coupons}
    {F : GGraph.IsPart g₀.1 g.1 j arc coupon} {Φ : F.ColouringIso W₀.colouring W.colouring}
    (hs : W₀.source.Extends W.source id Φ) (hc hj ho h₀ h r₀ r) (a : Fin M.marks)
    (hr : (portion F hc hj ho h₀ h).arc ((W₀.form h₀ r₀).arcAt (.inl a)) =
      (W.form h r).arcAt (.inl a)) (hh) :
    S.action.compIso hh ((W.form h r).colourIso (.inl a)) ((portion F hc hj ho h₀ h).arcIso
        (agree_portion F hc hj ho h₀ h r₀ r) (portionIso hc hj ho h₀ h r₀ r Φ).iso hr) =
      (W₀.form h₀ r₀).colourIso (.inl a) :=
  (compIso_colourIso_portion hc hj ho h₀ h r₀ r Φ (a := .inl a) (b := .inl a) hr rfl
    (hs.2 rfl rfl _ _ _ _ hr.symm) hh).trans (Iso.refl_trans _)

/-- **The colours at a marked point of the target.** -/
theorem compIso_colourIso_inr {M N L : LabelledSurface S φ} {W₁ : GraphCobordism N L}
    {W : GraphCobordism M L} {g₁ : W₁.Rep} {g : W.Rep} {j : C(W₁.space.W, W.space.W)}
    {arc : Fin W₁.graph.arcs → Fin W.graph.arcs}
    {coupon : Fin W₁.graph.coupons → Fin W.graph.coupons}
    {F : GGraph.IsPart g₁.1 g.1 j arc coupon} {Φ : F.ColouringIso W₁.colouring W.colouring}
    (ht : W₁.target.Extends W.target id Φ) (hc hj ho h₁ h r₁ r) (a : Fin L.marks)
    (hr : (portion F hc hj ho h₁ h).arc ((W₁.form h₁ r₁).arcAt (.inr a)) =
      (W.form h r).arcAt (.inr a)) (hh) :
    S.action.compIso hh ((W.form h r).colourIso (.inr a)) ((portion F hc hj ho h₁ h).arcIso
        (agree_portion F hc hj ho h₁ h r₁ r) (portionIso hc hj ho h₁ h r₁ r Φ).iso hr) =
      (W₁.form h₁ r₁).colourIso (.inr a) :=
  (compIso_colourIso_portion hc hj ho h₁ h r₁ r Φ (a := .inr a) (b := .inr a) hr rfl
    (ht.2 rfl rfl _ _ _ _ hr.symm) hh).trans (Iso.refl_trans _)

end FurtherTheorems.GraphHQFT.GraphCobordism

end
