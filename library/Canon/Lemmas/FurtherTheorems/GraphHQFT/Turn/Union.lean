/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Turn.Extends

/-!
# Disjoint unions of coloured cobordisms with turned coupons

A disjoint union of coloured cobordisms stays one when the coupons that arcs pass upwards are turned
in all three.  Arcs pass the coupons of a disjoint union or of a composite in one direction if and
only if they do so in both parts.

## Main results

* `FurtherTheorems.GraphHQFT.GraphCobordism.IsUnion.exists_straightened`: the disjoint union.
* `FurtherTheorems.GraphHQFT.GraphCobordism.IsUnion.isStraight_iff`, `IsComposite.isStraight_iff`: the
  directions in which arcs pass the coupons.
-/

open Set CategoryTheory TensorCat
open FurtherTheory.GraphHQFT hiding tensorObj

universe w w' v' v u

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- Arcs pass a coupon of a part in one direction if and only if they do so in the whole graph. -/
theorem isUprightAt_or_isUpsideDown_part {P Q : GGraph X x} {g : P.mapClass.Rep}
    {h : Q.mapClass.Rep} {j : P.space.W → Q.space.W} {arc : Fin P.graph.arcs → Fin Q.graph.arcs}
    {coupon : Fin P.graph.coupons → Fin Q.graph.coupons} (F : GGraph.IsPart g h j arc coupon)
    (c : Fin P.graph.coupons) : IsUprightAt P.graph c ∨ IsUpsideDown P.graph c ↔
      IsUprightAt Q.graph (coupon c) ∨ IsUpsideDown Q.graph (coupon c) := by
  simp [IsUprightAt, IsUpsideDown, F.legs_eq c, Fin.forall_iff]

namespace GraphCobordism

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N L M' N' L' : LabelledSurface S φ}

section Union

variable {W₀ : GraphCobordism M M'} {W₁ : GraphCobordism N N'} {W : GraphCobordism L L'}
  {D : M.DisjointUnion N L} {D' : M'.DisjointUnion N' L'}

/-- **The disjoint union of coloured cobordisms** gives one of the straightened cobordisms, for some
maps. -/
theorem IsUnion.exists_straightened (H : W₀.IsUnion W₁ W D D') :
    ∃ (g₀ : W₀.Rep) (g₁ : W₁.Rep) (g : W.Rep),
      (W₀.straightened g₀).IsUnion (W₁.straightened g₁) (W.straightened g) D D' := by
  obtain ⟨U, h₀, h₁, h₂, h₃⟩ := H
  obtain ⟨Φ₀, e₀⟩ := exists_colouringIso_straighten (P := W₀.withMap U.g₀) (Q := W.withMap U.g)
    U.isPart₀ U.colouringIso₀
  obtain ⟨Φ₁, e₁⟩ := exists_colouringIso_straighten (P := W₁.withMap U.g₁) (Q := W.withMap U.g)
    U.isPart₁ U.colouringIso₁
  let U' : ExactGraph.DisjointUnion (W₀.straightened U.g₀).toExactGraph
      (W₁.straightened U.g₁).toExactGraph (W.straightened U.g).toExactGraph :=
    { toManifoldUnion := U.toManifoldUnion
      g₀ := W₀.straightRep U.g₀
      g₁ := W₁.straightRep U.g₁
      g := W.straightRep U.g
      arc₀ := U.arc₀
      arc₁ := U.arc₁
      coupon₀ := U.coupon₀
      coupon₁ := U.coupon₁
      isPart₀ := isPart_straighten (P := W₀.withMap U.g₀) (Q := W.withMap U.g) U.isPart₀
      isPart₁ := isPart_straighten (P := W₁.withMap U.g₁) (Q := W.withMap U.g) U.isPart₁
      bijective_arc := U.bijective_arc
      bijective_coupon := U.bijective_coupon
      points_eq := U.points_eq
      colouringIso₀ := Φ₀
      colouringIso₁ := Φ₁ }
  exact ⟨U.g₀, U.g₁, U.g, U',
    h₀.straighten e₀ _ (fun m h _ => U.g₀.2.1 ⟨m, h⟩) _ fun m h _ => U.g.2.1 ⟨m, h⟩,
    h₁.straighten e₁ _ (fun m h _ => U.g₁.2.1 ⟨m, h⟩) _ fun m h _ => U.g.2.1 ⟨m, h⟩,
    h₂.straighten e₀ _ (fun m h _ => U.g₀.2.2 ⟨m, h⟩) _ fun m h _ => U.g.2.2 ⟨m, h⟩,
    h₃.straighten e₁ _ (fun m h _ => U.g₁.2.2 ⟨m, h⟩) _ fun m h _ => U.g.2.2 ⟨m, h⟩⟩

/-- Arcs pass the coupons of a disjoint union in one direction if and only if they do so in both
parts. -/
theorem IsUnion.isStraight_iff (H : W₀.IsUnion W₁ W D D') :
    W.IsStraight ↔ W₀.IsStraight ∧ W₁.IsStraight := by
  obtain ⟨U, -⟩ := H
  have h₀ := isUprightAt_or_isUpsideDown_part U.isPart₀
  have h₁ := isUprightAt_or_isUpsideDown_part U.isPart₁
  refine ⟨fun h => ⟨fun c => (h₀ c).2 (h _), fun c => (h₁ c).2 (h _)⟩, fun h c => ?_⟩
  obtain ⟨c | c, rfl⟩ := U.bijective_coupon.surjective c
  exacts [(h₀ c).1 (h.1 c), (h₁ c).1 (h.2 c)]

end Union

/-- Arcs pass the coupons of a composite in one direction if and only if they do so in both parts,
as those at the glued marked points have one arc on each base. -/
theorem IsComposite.isStraight_iff {W₀ : GraphCobordism M N} {W₁ : GraphCobordism N L}
    {W : GraphCobordism M L} (H : W₀.IsComposite W₁ W) :
    W.IsStraight ↔ W₀.IsStraight ∧ W₁.IsStraight := by
  obtain ⟨f, F, -⟩ := H
  have h₀ := isUprightAt_or_isUpsideDown_part F.isPart₀
  have h₁ := isUprightAt_or_isUpsideDown_part F.isPart₁
  refine ⟨fun h => ⟨fun c => (h₀ c).2 (h _), fun c => (h₁ c).2 (h _)⟩, fun h c => ?_⟩
  obtain ⟨(c | c) | a, rfl⟩ := F.bijective_coupon.surjective c
  · exact (h₀ c).1 (h.1 c)
  · exact (h₁ c).1 (h.2 c)
  · change IsUprightAt W.graph (F.join a) ∨ IsUpsideDown W.graph (F.join a)
    rcases ha : a.1.2 with _ | _
    · exact .inr (by simp [IsUpsideDown, F.legs_join₀, F.legs_join₁, F.mark_snd, ha])
    · exact .inl (by simp [IsUprightAt, F.legs_join₀, F.legs_join₁, F.mark_snd, ha])

end GraphCobordism

end FurtherTheorems.GraphHQFT
