/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Weight

/-!
# The weight of a graph that ends on the boundary

The halves of the arcs of a ribbon graph run from the middle of an arc to a coupon or to the
boundary.  The weight of the graph depends on states at the ends on the boundary.

## Main definitions

* `FurtherTheory.GraphHQFT.Dress`: colours of the strands and coupons of a ribbon graph.
* `FurtherTheory.GraphHQFT.Dress.weight`: the weight for labels and states on the sheets.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum
open FieldTheoryResults.DeltaSurface (sideMiddlePoint)

universe w w' v v'' u u'

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {D : Type u'} [Category.{v''} D]
  [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D] (F : D ⥤ C) [F.Monoidal]
  {W : HQFT.Cobordism.{0} 2}

/-- The end of an arc at a place on a coupon or on the boundary, where `tip` lists the ends on the
boundary. -/
abbrev endOf {Γ : RibbonGraph W} {ι : Type} (tip : ι → Fin Γ.arcs × Bool) :
    Γ.Leg ⊕ ι → Fin Γ.arcs × Bool :=
  Sum.elim RibbonGraph.Leg.tip tip

/-- **A dress** of a ribbon graph: colours of its strands and coupons.  The strands have the colours
`mid` in the middles of the arcs and `near` at the coupons and at the boundary, and between both they
pass behind faces. -/
structure Dress (Γ : RibbonGraph W) {ι : Type} (tip : ι → Fin Γ.arcs × Bool) where
  /-- The colour of an arc in its middle. -/
  mid : Fin Γ.arcs → D
  /-- The colour of an arc at its end. -/
  near : Γ.Leg ⊕ ι → D
  /-- The way of a strand behind a face. -/
  pass (h : Γ.Leg ⊕ ι) (A : C) :
    A ⊗ F.obj (signed ((endOf tip h).2 != false) (mid (endOf tip h).1)) ⟶
      F.obj (signed ((endOf tip h).2 != false) (near h)) ⊗ A
  /-- The morphism of a coupon. -/
  hom (c : Fin Γ.coupons) :
    tensorObj (fun i => signed (((Γ.legs c false).get i).2 != false) (near (.inl ⟨c, false, i⟩))) ⟶
      tensorObj fun i => signed (((Γ.legs c true).get i).2 != true) (near (.inl ⟨c, true, i⟩))

namespace Dress

variable {F} {Γ : RibbonGraph W} {ι : Type} {tip : ι → Fin Γ.arcs × Bool} (d : Dress F Γ tip)
  (ρ : Γ.Flank → Bool) (out : ι → Bool) (b : ι → ℕ)

/-- The weight of the end `a` of an arc on the boundary, with the objects `L` and `R` on its sides,
where the boundary has the state `m` and the strand the state `n`.  They agree on the outgoing surface
and are paired on the incoming one. -/
def endWeight (a : ι) (L R : C) (m n : ℕ) : k :=
  if out a then if m = n then 1 else 0
  else StateSum.sphericalTrace k R (vec k R _ m ≫
    asOutput F (d.near (.inr a)) (tip a).2 (vec k L _ n))

/-- **The weight of a dressed graph** for objects and states on both sides of its strips and the
states `b` on the boundary, where `out` tells which ends are on the outgoing surface. -/
def openWeight (ob : Γ.Leg ⊕ ι → Bool → Bool → Fin 3 → C) (s : Γ.Leg ⊕ ι → Bool → Bool → ℕ) : k :=
  ∑ᶠ (m : Fin Γ.arcs → ℕ) (n : Γ.Leg ⊕ ι → ℕ),
    (∏ᶠ h, halfArc F (fun o => ρ (endOf tip h, !o)) (endOf tip h).2 (d.pass h) (ob h) (s h)
      (m (endOf tip h).1) (n h)) *
    (∏ c, couponWeight k F (d.hom c) (besideCoupon (fun l => ob (.inl l)) c false)
      (besideCoupon (fun l => ob (.inl l)) c true) (fun i => vec k _ _ (n (.inl ⟨c, false, i⟩)))
      fun i => asOutput F _ _ (vec k _ _ (n (.inl ⟨c, true, i⟩)))) *
    ∏ᶠ a, d.endWeight out a (ob (.inr a) true true 1) (ob (.inr a) true false 1) (b a) (n (.inr a))

variable {G : Type w'} [Group G] {γ : Grading G C} (R : Reps k γ)
  (tri : Γ.Flank × Bool → C(stdSimplex ℝ (Fin 3), W.W))

/-- **The weight of a dressed graph for labels and states on its sheets.** -/
def weight (χ : W.W → R.Label) (s : W.W → ℕ) : k :=
  d.openWeight ρ out b
    (fun h near o i => R.obj (χ (tri ((endOf tip h, !o), near) (sideMiddlePoint i))))
    fun h near o => s (tri ((endOf tip h, !o), near) stdSimplex.barycenter)

end Dress

end FurtherTheory.GraphHQFT

end
