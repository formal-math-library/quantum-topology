/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Halves
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.GaugeDress

/-!
# Tracks of a graph with an inserted coupon

A track of a piece of the divided arc gives one of the arc, and so do tracks of the other piece and
of the inserted coupon.  Tracks of different strata from different base points are compared as
elements of one type.

## Main definitions

* `FurtherTheory.GraphHQFT.GGraph.toSigma`: a track with its stratum and its base point.

## Main results

* `FurtherTheory.GraphHQFT.GGraph.exists_newTrack`: the tracks of the inserted coupon.
* `FurtherTheory.GraphHQFT.GGraph.exists_stabilisedTrack`: tracks of strata that are given by tracks
  of the graph with the inserted coupon.
* `FurtherTheory.GraphHQFT.ColouredXGraph.pass_stabilise`: the way of an arc behind a face.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

namespace GGraph

section Sigma

variable {P : GGraph X x} {p q : P.Point}

/-- A track with its stratum and its base point. -/
def toSigma {e : P.graph.Stratum} (δ : P.Track p e) :
    Σ (e : P.graph.Stratum) (p : P.Point), P.Track p e :=
  ⟨e, p, δ⟩

theorem toSigma_eq {e e' : P.graph.Stratum} {δ : P.Track p e} {ρ : P.Track p e'} (he : e = e')
    (h : δ ≍ ρ) : toSigma δ = toSigma ρ := by
  subst he
  rw [eq_of_heq h]

theorem leg_congr {c : Fin P.graph.coupons} {δ : P.Track p (.inr c)} {ρ : P.Track q (.inr c)}
    (h : toSigma δ = toSigma ρ) (top : Bool) (i : Fin (P.graph.legs c top).length) :
    toSigma (leg δ top i) = toSigma (leg ρ top i) := by
  cases h
  rfl

end Sigma

variable {P : GGraph X x} {Γ' : RibbonGraph P.space} (J : P.graph.Insertion Γ')
  (h : Disjoint P.points Γ'.support) {p : (P.stabilise J h).Point}

/-- A track of a piece is given by one of the new coupon. -/
theorem exists_newTrack {r : Fin Γ'.arcs} (hr : J.arc r = J.whole)
    (δ : (P.stabilise J h).Track p (.inl r)) :
    ∃ γ : (P.stabilise J h).Track p (.inr (J.coupon none)),
      toSigma (newTrack J h γ) = toSigma (arcTrack J h δ) := by
  refine Exists.imp (fun γ => toSigma_eq (congrArg Sum.inl hr.symm)) ?_
  obtain ⟨e, rfl⟩ := J.eq_piece hr
  have key : ∀ (top : Bool) (i : Fin (Γ'.legs (J.coupon none) top).length) (r : Fin Γ'.arcs)
      (_ : ((Γ'.legs (J.coupon none) top).get i).1 = r) (δ : (P.stabilise J h).Track p (.inl r)),
        ∃ γ : (P.stabilise J h).Track p (.inr (J.coupon none)),
          newTrack J h γ ≍ arcTrack J h δ := by
    rintro top i _ rfl δ
    refine ⟨Path.Homotopic.Quotient.trans δ (Path.Homotopic.Quotient.symm
      (.mk (Γ'.legPath (J.coupon none) top i))), (arcTrack_new J h _ top i).symm.trans ?_⟩
    refine heq_of_eq (congrArg (arcTrack J h) ?_)
    exact (Path.Homotopic.Quotient.trans_assoc _ _ _).trans
      ((congrArg _ (Path.Homotopic.Quotient.symm_trans _)).trans
        (Path.Homotopic.Quotient.trans_refl _))
  exact key _ _ _ (congrArg Prod.fst (J.tip_inner e)) δ

/-- A track of the new coupon gives tracks of both pieces. -/
theorem exists_pieceTrack {r : Fin Γ'.arcs} (hr : J.arc r = J.whole)
    (γ : (P.stabilise J h).Track p (.inr (J.coupon none))) :
    ∃ δ : (P.stabilise J h).Track p (.inl r),
      toSigma (arcTrack J h δ) = toSigma (newTrack J h γ) := by
  refine Exists.imp (fun δ => toSigma_eq (congrArg Sum.inl hr)) ?_
  obtain ⟨e, rfl⟩ := J.eq_piece hr
  have key : ∀ (top : Bool) (i : Fin (Γ'.legs (J.coupon none) top).length) (r : Fin Γ'.arcs)
      (_ : ((Γ'.legs (J.coupon none) top).get i).1 = r),
        ∃ δ : (P.stabilise J h).Track p (.inl r), arcTrack J h δ ≍ newTrack J h γ := by
    rintro top i _ rfl
    exact ⟨leg γ top i, arcTrack_new J h γ top i⟩
  exact key _ _ _ (congrArg Prod.fst (J.tip_inner e))

/-- **Tracks of the strata** that are given by tracks in the graph with an inserted coupon. -/
theorem exists_stabilisedTrack (e : P.graph.Stratum) : ∃ (p : P.Point) (τ : P.Track p e),
    (∀ r, e = .inl (J.arc r) → ∃ q, ∃ δ : (P.stabilise J h).Track q (.inl r),
      toSigma (arcTrack J h δ) = toSigma τ) ∧
    ∀ c, e = .inr c → ∃ q, ∃ δ : (P.stabilise J h).Track q (.inr (J.coupon (some c))),
      toSigma (couponTrack J h δ) = toSigma τ := by
  rcases e with r | c
  · obtain ⟨r, rfl⟩ := J.arc_surjective r
    obtain ⟨p, ⟨δ⟩⟩ := (P.stabilise J h).exists_track (.inl r)
    refine ⟨_, arcTrack J h δ, fun r' hr => ⟨p, ?_⟩, by simp⟩
    have hr := Sum.inl_injective hr
    by_cases h' : J.arc r = J.whole
    · obtain ⟨ν, hν⟩ := exists_newTrack J h h' δ
      exact hν ▸ exists_pieceTrack J h (hr.symm.trans h') ν
    · rcases J.arc_eq_arc_iff.1 hr with rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [⟨δ, rfl⟩, (h' rfl).elim, (h' J.arc_above).elim]
  · obtain ⟨p, ⟨δ⟩⟩ := (P.stabilise J h).exists_track (.inr (J.coupon (some c)))
    refine ⟨_, couponTrack J h δ, by simp, ?_⟩
    rintro _ ⟨⟩
    exact ⟨p, δ, rfl⟩

end GGraph

open GGraph (toSigma)

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {γ : Grading G C} [RightRigidCategory γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredXGraph

section Congr

variable {P : ColouredXGraph S φ} {r r' : Fin P.graph.arcs} {c : Fin P.graph.coupons}
  {p q p' q' : P.Point}

theorem colour_congr {δ : P.Track p (.inl r)} {ρ : P.Track q (.inl r')}
    (h : toSigma δ = toSigma ρ) : P.colouring.colour δ = P.colouring.colour ρ := by
  cases h
  rfl

theorem passDegree_self (δ : P.Track p (.inl r)) : passDegree δ δ = 1 :=
  (congrArg (GGraph.elem φ (p := p) (q := p)) (Path.Homotopic.Quotient.trans_symm δ)).trans
    (GGraph.elem_refl φ)

theorem hom_congr {δ : P.Track p (.inr c)} {ρ : P.Track q (.inr c)} (h : toSigma δ = toSigma ρ) :
    P.colouring.hom δ ≍ P.colouring.hom ρ := by
  cases h
  rfl

variable {δ : P.Track p (.inl r)} {ρ : P.Track q (.inl r)} {δ' : P.Track p' (.inl r')}
  {ρ' : P.Track q' (.inl r')} (h : toSigma δ = toSigma δ') (h' : toSigma ρ = toSigma ρ')

include h h'

theorem passDegree_congr : passDegree δ ρ = passDegree δ' ρ' := by
  cases h
  cases h'
  rfl

variable [RightRigidCategory C] [PivotalCategoryB C] (hS : IsGCentreConstruction γ S) {e e' : Bool}
  (he : e = e') {A : C}

include he

theorem pass_congr : P.pass hS δ ρ e A ≍ P.pass hS δ' ρ' e' A := by
  cases h
  cases h'
  subst he
  rfl

theorem pass_comp_congr {U U' : γ.GCentre} (hU : U = U') {j : P.colouring.colour ρ ≅ U}
    {j' : P.colouring.colour ρ' ≅ U'} (hj : j ≍ j') :
    P.pass hS δ ρ e A ≫ (signedIso (𝟭 _) (Y := U) j (rfl : e = e)).hom.f ▷ A ≍
      P.pass hS δ' ρ' e' A ≫ (signedIso (𝟭 _) (Y := U') j' (rfl : e' = e')).hom.f ▷ A := by
  cases h
  cases h'
  subst he hU
  rw [eq_of_heq hj]

end Congr

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- The way of a piece of an arc behind a face is that of the arc. -/
theorem pass_stabilise (P : ColouredXGraph S φ) {Γ' : RibbonGraph P.space}
    (J : P.graph.Insertion Γ') (h : Disjoint P.points Γ'.support) (hS : IsGCentreConstruction γ S)
    {p q : (P.stabilise J h).Point} {r : Fin Γ'.arcs} (δ : (P.stabilise J h).Track p (.inl r))
    (ρ : (P.stabilise J h).Track q (.inl r)) (e : Bool) (A : C) :
    (P.stabilise J h).pass hS δ ρ e A =
      P.pass hS (GGraph.arcTrack J h δ) (GGraph.arcTrack J h ρ) e A := by
  let β : (P.stabilise J h).Detour q p := ρ.trans δ.symm
  have hβ : β.trans δ = ρ := by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  have hβ' := hβ ▸ GGraph.trans_arcTrack J h β δ
  have hg := GGraph.elem_stabilise φ J h β
  by_cases hA : γ.component (GGraph.elem φ β) A
  · exact (pass_eq hS β hβ rfl e hA).trans
      (pass_eq (p := GGraph.oldPoint J h p) (q := GGraph.oldPoint J h q) hS
        (β.map J.incl) hβ' hg e hA).symm
  · exact (pass_eq_zero hS β hβ rfl e hA).trans
      (pass_eq_zero (p := GGraph.oldPoint J h p) (q := GGraph.oldPoint J h q) hS
        (β.map J.incl) hβ' hg e hA).symm

end ColouredXGraph

end FurtherTheory.GraphHQFT

end
