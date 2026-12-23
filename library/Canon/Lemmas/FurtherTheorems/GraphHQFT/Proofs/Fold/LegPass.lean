/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Crossing
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.LegColours
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Entry

/-!
# Arcs behind faces

Behind a face an arc changes its colour, from that along one track to that along another. This way
is the inverse of the half-braiding of the colour along the first track, followed by the comparison
of the colours.

## Main results

* `FurtherTheory.GraphHQFT.ColouredXGraph.pass_eq`,
  `FurtherTheory.GraphHQFT.ColouredXGraph.pass_eq_zero`: the way behind a face.
* `FurtherTheory.GraphHQFT.pass_leg`, `FurtherTheory.GraphHQFT.pass_leg_eq_zero`: the way from the
  middle of an arc to a coupon.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre} (hS : IsGCentreConstruction γ S)
  {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}

section Pass

variable {P : ColouredXGraph S φ} {p q : P.Point} {r : Fin P.graph.arcs} {δ : P.Track p (.inl r)}
  {ρ : P.Track q (.inl r)} (β : P.Detour q p) (hβ : β.trans δ = ρ) {g : G}
  (hg : GGraph.elem φ β = g) {A : C} (e : Bool)

/-- **The way of an arc behind a face** of the degree of a detour between its tracks. -/
theorem ColouredXGraph.pass_eq (hA : γ.component g A) :
    P.pass hS δ ρ e A = (hS.inverseBraiding hA _).hom ≫
      (signedIso (S.action.F g) (P.colouring.iso β δ ρ hβ g hg) (rfl : e = e)).inv.f ▷ A := by
  let β' : P.Detour p q := δ.trans ρ.symm
  have hδ : β'.trans ρ = δ := by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  have hβδ : β.trans β' = .refl _ := by
    rw [← Path.Homotopic.Quotient.trans_assoc, hβ, Path.Homotopic.Quotient.trans_symm]
  have hδg : GGraph.elem φ β' = g⁻¹ := by rw [← hg, GGraph.elem_trans_symm φ β hβ]
  have key : ∀ (a : G) (ha : a = g) (h₁ : GGraph.elem φ β' = a⁻¹),
      (open scoped Classical in if h : γ.component a A then
        A ◁ (signedIso (S.action.F a⁻¹) (P.colouring.iso β' ρ _ hδ a⁻¹ h₁) rfl).hom.f ≫
          (hS.enhancedBraiding h (signed e _)).inv else 0) =
      (hS.inverseBraiding hA _).hom ≫
        (signedIso (S.action.F g) (P.colouring.iso β _ ρ hβ g hg) rfl).inv.f ▷ A := by
    rintro _ rfl h₁
    rw [dif_pos hA]
    exact signedIso_comp_enhancedBraiding_inv hS hA _ _
      (P.colouring.transIso_iso β β' hβδ _ _ hβ hδ hg h₁) _
  exact key _ (by rw [hδg, inv_inv]) (inv_inv _).symm

include hβ hg in
/-- There is no way behind a face of another degree. -/
theorem ColouredXGraph.pass_eq_zero (hA : ¬ γ.component g A) : P.pass hS δ ρ e A = 0 := by
  refine dif_neg fun h => hA ?_
  rwa [GGraph.elem_trans_symm φ β hβ, inv_inv, hg] at h

end Pass

variable (P : ColouredXGraph S φ) (g : P.mapClass.Rep) {t : P.TrackSystem} (hP : P.IsFilling)
  {A : ∀ r, Path x (g.1.1 (P.graph.copyPoint (.inl r) (RibbonGraph.endPlace true)))}
  (hA : ∀ r, .mk (A r) = (GGraph.image g (t (.inl r)).2).trans
    (.mk (MappedGraph.startPath (P := (P.withMap g).toMappedGraph) r)))
  {T : ∀ c, Path x (g.1.1 (P.graph.copy (.inr c)))}
  (hT : ∀ c, .mk (T c) = GGraph.image g (t (.inr c)).2) (l : P.graph.Leg) {B : C} (e : Bool)

/-- The way of an arc behind a face of the degree of its label at a coupon. -/
theorem pass_leg (hB : γ.component (legLabel hP.2 (trackColouring P g hP hA hT) l).1 B) :
    P.pass hS (t (.inl l.tip.1)).2 (GGraph.leg (t (.inr l.1)).2 l.2.1 l.2.2) e B =
      (hS.inverseBraiding hB _).hom ≫
        (signedIso (S.action.F _) (legIso P g hP hA hT l) (rfl : e = e)).inv.f ▷ B :=
  ColouredXGraph.pass_eq hS _ _ (elem_legLabel P g hP hA hT l) e hB

/-- There is no way behind a face of another degree. -/
theorem pass_leg_eq_zero
    (hB : ¬ γ.component (legLabel hP.2 (trackColouring P g hP hA hT) l).1 B) :
    P.pass hS (t (.inl l.tip.1)).2 (GGraph.leg (t (.inr l.1)).2 l.2.1 l.2.2) e B = 0 :=
  ColouredXGraph.pass_eq_zero hS _
    (MappedGraph.trans_symm_trans (P := (P.withMap g).toMappedGraph) _ _)
    (elem_legLabel P g hP hA hT l) e hB

end FurtherTheory.GraphHQFT

end
