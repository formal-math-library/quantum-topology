/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Map
import Canon.Lemmas.FurtherTheorems.GraphHQFT.PulledColouring

/-!
# Coloured graphs in other boxes

The strata of a coloured graph can be thickened in other ways.  It stays the same up to isomorphism.

## Main definitions

* `FurtherTheory.GraphHQFT.GGraph.withBoxes`: a `G`-graph with other boxes of its strata.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.exists_withBoxes`: the same for coloured cobordisms.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FurtherTheorems.GraphHQFT.Thickening (SameStrata midline mid sheet)

variable {X : Type v'} [TopologicalSpace X] {x : X}

theorem RibbonGraph.image_face_arc {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (r : Fin Γ.arcs) :
    (Γ.rise (.inl r) · 0) '' Γ.face (.inl r) = Γ.arc r '' midline := by
  ext w
  constructor
  · rintro ⟨⟨_, t⟩, ⟨rfl, ht⟩, rfl⟩
    exact mem_image_of_mem _ (mem_image_of_mem mid ht)
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨(1 / 2, t), ⟨rfl, ht⟩, rfl⟩

theorem RibbonGraph.image_face_coupon {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)
    (c : Fin Γ.coupons) :
    (Γ.rise (.inr c) · 0) '' Γ.face (.inr c) = Γ.coupon c '' (sheet '' unitSquare) := by
  rw [image_image]
  rfl

/-- The `G`-graph `P` with another ribbon graph that has the same points. -/
def GGraph.withBoxes (P : GGraph X x) {Γ : RibbonGraph P.space}
    (h : P.graph.support = Γ.support) : GGraph X x where
  space := P.space
  graph := Γ
  points := P.points
  point_mem := h ▸ P.point_mem
  existsUnique_point := h ▸ P.existsUnique_point
  mapClass := P.mapClass.comap ⟨fun w => ⟨w, fun hw => w.2 (h.subset hw)⟩, by fun_prop⟩
    fun _ hp => hp

/-- The identity of the manifold as an isomorphism between graphs with the same strata. -/
def GGraph.isoWithBoxes (P : GGraph X x) {Γ : RibbonGraph P.space} (h : SameStrata P.graph Γ) :
    P.Iso (P.withBoxes h.support_eq) where
  toDiffeomorph := Diffeomorph.refl _ _ _
  isPreserving := ManifoldOrientation.isPreserving_id _
  image_boundaryPoints := image_id _
  image_points := image_id _
  arc := h.arc
  coupon := h.coupon
  legs_eq := h.legs_eq
  image_face := by
    rintro (r | c)
    · exact (image_id _).trans ((P.graph.image_face_arc r).trans
        ((h.image_arc r).trans (Γ.image_face_arc _).symm))
    · exact (image_id _).trans ((P.graph.image_face_coupon c).trans
        ((h.image_coupon c).trans (Γ.image_face_coupon _).symm))
  framing_eq := by
    rintro (r | c)
    · rintro ⟨_, t⟩ ⟨rfl, ht⟩ ⟨_, t'⟩ ⟨rfl, ht'⟩ H
      exact h.arc_eq r t ht t' ht' H
    · exact fun p hp q hq H => h.coupon_eq c p hp q hq H
  mapClass_eq := by
    obtain ⟨g, hg⟩ := Quotient.exists_rep P.mapClass
    let i : C(↥Γ.supportᶜ, ↥P.graph.supportᶜ) :=
      ⟨fun w => ⟨w, fun hw => w.2 (h.support_eq.subset hw)⟩, by fun_prop⟩
    exact ⟨⟨g, hg⟩, ⟨g.comap i fun _ hp => hp,
      congrArg (HQFT.BasedMap.HomotopyClass.comap i fun _ hp => hp) hg⟩,
      fun w w' h => congrArg g.1 (Subtype.ext h)⟩

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {M N : ColouredSurface S φ}

/-- **A coloured cobordism in other boxes** of the same strata is isomorphic to the given one, by
the identity of the manifold. -/
theorem ColouredCobordism.exists_withBoxes (P : ColouredCobordism M N) {Γ : RibbonGraph P.space}
    (h : SameStrata P.graph Γ) : ∃ Q : ColouredCobordism M N,
      Q.toXGraph = P.toXGraph.withBoxes h.support_eq ∧
      ∃ f : P.toColouredXGraph.Iso Q.toColouredXGraph, (∀ w, f.toDiffeomorph w ≍ w) ∧
        (∀ r, f.arc r ≍ h.arc r) ∧ (∀ c, f.coupon c ≍ h.coupon c) ∧
        P.CarriesEnds Q f.toDiffeomorph
          fun _ _ _ _ τ τ' g => ∃ hr h, g = f.colourIso hr τ τ' h := by
  let f := (P.toColouredXGraph.pullbackIso (P.toXGraph.isoWithBoxes h).symm).symm
  obtain ⟨s, t, H⟩ := P.exists_carriesEnds f (fun o => .refl (𝓡 2) (endSurface P.space o).M _)
    (fun o => ManifoldOrientation.isPreserving_id (endSurface P.space o).orientation)
    (fun o => image_id (endSurface P.space o).basepoints) fun _ _ => rfl
  exact ⟨⟨_, s, t⟩, rfl, f, fun _ => .rfl, fun _ => .rfl, fun _ => .rfl, H⟩

end FurtherTheory.GraphHQFT
