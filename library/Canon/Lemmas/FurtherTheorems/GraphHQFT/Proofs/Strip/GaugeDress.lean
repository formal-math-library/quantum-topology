/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.LegPass
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Behind

/-!
# Dressed graphs over a group

The strands and coupons of a ribbon graph are coloured by objects and morphisms of the `G`-centre.
The colour of a strand changes by an isomorphism over the degree of the face behind which it passes.
Elements of the group at the strata of the graph change the colours.

## Main definitions

* `FurtherTheory.GraphHQFT.GDress`: a dress with degrees.
* `FurtherTheory.GraphHQFT.GDress.gauge`: the change of a dress by elements of the group.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.gdress`: the dress of a choice for the matrix.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.toDress_gdress`: it is the same dress.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {γ : Grading G C} [RightRigidCategory γ.GCentre]

/-- **A dress over the group**: colours in the `G`-centre, and the degrees of the faces behind which
the strands pass. -/
structure GDress (S : BraidedGCrossed k G γ.GCentre) {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)
    {ι : Type} (tip : ι → Fin Γ.arcs × Bool) where
  /-- The colour of an arc in its middle. -/
  mid : Fin Γ.arcs → γ.GCentre
  /-- The colour of an arc at its end. -/
  near : Γ.Leg ⊕ ι → γ.GCentre
  /-- The degree of the face in front of a strand. -/
  degree : Γ.Leg ⊕ ι → G
  /-- The isomorphism of the colours of a strand. -/
  iso (h : Γ.Leg ⊕ ι) : near h ≅ (S.action.F (degree h)).obj (mid (endOf tip h).1)
  /-- The morphism of a coupon. -/
  hom (c : Fin Γ.coupons) :
    tensorObj (fun i => signed (((Γ.legs c false).get i).2 != false) (near (.inl ⟨c, false, i⟩))) ⟶
      tensorObj fun i => signed (((Γ.legs c true).get i).2 != true) (near (.inl ⟨c, true, i⟩))

namespace GDress

variable {S : BraidedGCrossed k G γ.GCentre} {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}
  {ι : Type} {tip : ι → Fin Γ.arcs × Bool} (D : GDress S Γ tip)

open scoped Classical in
/-- The dress, where the strands pass behind faces of their degrees. -/
def toDress [RightRigidCategory C] [PivotalCategoryB C] (hS : IsGCentreConstruction γ S) :
    Dress (Grading.GCentre.forget γ) Γ tip where
  mid := D.mid
  near := D.near
  pass h A := if hA : γ.component (D.degree h) A then
    (behind hS hA (signedIso (S.action.F (D.degree h)) (D.iso h) rfl)).hom else 0
  hom := D.hom

/-- A tensor product of colours that an element of the group changes. -/
def moveIso (g : G) {n : ℕ} (s : Fin n → Bool) (X : Fin n → γ.GCentre) :
    tensorObj (fun i => signed (s i) ((S.action.F g).obj (X i))) ≅
      (S.action.F g).obj (tensorObj fun i => signed (s i) (X i)) :=
  tensorIso (S.action.F g) (Y := fun i => signed (s i) (X i)) rfl
    fun _ => signedIso (S.action.F g) (Iso.refl _) rfl

/-- **The change of a dress** by elements of the group at the strata. -/
def gauge (u : Γ.Stratum → G) : GDress S Γ tip where
  mid r := (S.action.F (u (.inl r))).obj (D.mid r)
  near := Sum.elim (fun l => (S.action.F (u (.inr l.1))).obj (D.near (.inl l)))
    fun a => D.near (.inr a)
  degree := Sum.elim (fun l => u (.inr l.1) * D.degree (.inl l) * (u (.inl l.tip.1))⁻¹)
    fun a => D.degree (.inr a) * (u (.inl (tip a).1))⁻¹
  iso := Sum.rec (fun l => S.action.rightDivIso (inv_mul_cancel_right _ _)
    (S.action.compIso rfl (Iso.refl _) (D.iso (.inl l))) (Iso.refl _))
    fun a => S.action.rightDivIso (inv_mul_cancel_right _ _) (D.iso (.inr a)) (Iso.refl _)
  hom c := (moveIso (S := S) (u (.inr c)) _ fun i => D.near (.inl ⟨c, false, i⟩)).hom ≫
    (S.action.F (u (.inr c))).map (D.hom c) ≫ (moveIso (u (.inr c)) _ _).inv

end GDress

variable {X : Type v'} [TopologicalSpace X] {x : X} [RightRigidCategory C] [PivotalCategoryB C]
  {S : BraidedGCrossed k G γ.GCentre} {φ : FundamentalGroup.Concat X x ≃* G}

section Pass

variable {P : ColouredXGraph S φ} {p q : P.Point} {r : Fin P.graph.arcs} (δ : P.Track p (.inl r))
  (ρ : P.Track q (.inl r))

/-- The degree of a face behind which the colour of an arc changes from that along `δ` to that along
`ρ`. -/
def ColouredXGraph.passDegree : G :=
  GGraph.elem φ (p := q) (q := p) (ρ.trans δ.symm)

omit [RightRigidCategory C] [PivotalCategoryB C] in
theorem trans_symm_trans_track : (Path.Homotopic.Quotient.trans ρ δ.symm).trans δ = ρ := by
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

/-- The isomorphism of the colours along two tracks of an arc. -/
def ColouredXGraph.passIso : P.colouring.colour ρ ≅
    (S.action.F (ColouredXGraph.passDegree δ ρ)).obj (P.colouring.colour δ) :=
  P.colouring.iso _ δ ρ (trans_symm_trans_track δ ρ) _ rfl

variable (hS : IsGCentreConstruction γ S) (e : Bool) (A : C)

open scoped Classical in
/-- The way of an arc behind a face. -/
theorem ColouredXGraph.pass_eq_behind : P.pass hS δ ρ e A =
    if hA : γ.component (passDegree δ ρ) A then
      (behind hS hA (signedIso (S.action.F _) (passIso δ ρ) (rfl : e = e))).hom else 0 := by
  split_ifs with hA
  · exact P.pass_eq hS _ (trans_symm_trans_track δ ρ) rfl e hA
  · exact P.pass_eq_zero hS _ (trans_symm_trans_track δ ρ) rfl e hA

open scoped Classical in
/-- The way of an arc behind a face to a free end. -/
theorem ColouredXGraph.pass_comp_eq_behind {U : γ.GCentre} (j : P.colouring.colour ρ ≅ U) :
    P.pass hS δ ρ e A ≫ (signedIso (𝟭 _) (Y := U) j (rfl : e = e)).hom.f ▷ A =
      if hA : γ.component (passDegree δ ρ) A then
        (behind hS hA (signedIso (S.action.F _) (j.symm ≪≫ passIso δ ρ) (rfl : e = e))).hom
      else 0 := by
  rw [pass_eq_behind]
  split_ifs with hA
  swap
  · exact Limits.zero_comp
  have h := signedIso_transIso (Functor.rightUnitor (S.action.F (passDegree δ ρ))) (F := 𝟭 _) j
    (j.symm ≪≫ passIso δ ρ) (rfl : e = e) rfl rfl
  rw [transIso_rightUnitor, transIso_rightUnitor, Iso.self_symm_id_assoc] at h
  refine (whiskerLeft_behind hS hA (n := 𝟙 _)
    (f' := signedIso (S.action.F _) (j.symm ≪≫ passIso δ ρ) rfl) ?_).symm.trans ?_
  · rw [h]
    simp
  · exact (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.id_comp _)

end Pass

namespace ColouredCobordism.Choice

variable {M N : ColouredSurface S φ} {P : ColouredCobordism M N} {a : Frame M} {b : Frame N}
  (d : P.Choice a b)

/-- **The colours of the strands and coupons**, with the degrees. -/
def gdress : GDress S P.graph P.tip where
  mid r := P.colouring.colour (d.track (.inl r))
  near := Sum.elim (fun l => P.colouring.colour (GGraph.leg (d.track (.inr l.1)) l.2.1 l.2.2))
    (Sum.elim a.object b.object)
  degree := Sum.elim (fun l => ColouredXGraph.passDegree (d.track (.inl l.tip.1))
      (GGraph.leg (d.track (.inr l.1)) l.2.1 l.2.2))
    (Sum.elim (fun m => ColouredXGraph.passDegree (d.track (.inl (P.source.tip m).1))
        (d.source.track m))
      fun n => ColouredXGraph.passDegree (d.track (.inl (P.target.tip n).1)) (d.target.track n))
  iso
    | .inl l => ColouredXGraph.passIso (d.track (.inl l.tip.1))
      (GGraph.leg (d.track (.inr l.1)) l.2.1 l.2.2)
    | .inr (.inl m) => ((P.source.colourIso (a.track m) (d.source.track m)
        (d.source.mapsTrack m)).symm ≪≫ a.objectIso m).symm ≪≫
      ColouredXGraph.passIso (d.track (.inl (P.source.tip m).1)) (d.source.track m)
    | .inr (.inr n) => ((P.target.colourIso (b.track n) (d.target.track n)
        (d.target.mapsTrack n)).symm ≪≫ b.objectIso n).symm ≪≫
      ColouredXGraph.passIso (d.track (.inl (P.target.tip n).1)) (d.target.track n)
  hom c := P.colouring.hom (d.track (.inr c))

/-- The dress of a choice for the matrix is the one with degrees. -/
theorem toDress_gdress (hS : IsGCentreConstruction γ S) : d.gdress.toDress hS = d.dress hS := by
  have h : (d.gdress.toDress hS).pass = (d.dress hS).pass := by
    funext h A
    rcases h with l | m | n
    · exact (ColouredXGraph.pass_eq_behind _ _ hS _ A).symm
    · exact (ColouredXGraph.pass_comp_eq_behind _ _ hS _ A _).symm
    · exact (ColouredXGraph.pass_comp_eq_behind _ _ hS _ A _).symm
  exact congrArg (fun p => (⟨_, _, p, _⟩ : Dress (Grading.GCentre.forget γ) P.graph P.tip)) h

end ColouredCobordism.Choice

end FurtherTheory.GraphHQFT

end
