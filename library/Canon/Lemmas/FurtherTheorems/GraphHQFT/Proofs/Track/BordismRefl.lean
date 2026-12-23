/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FillingImage
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Lines.IsoId
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Bordism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Refl

/-!
# The identity refinement of a coloured upright graph

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightBordism.Refinement.refl`: a coloured upright graph between coloured
  surfaces refines itself.
-/

open CategoryTheory TensorCat FurtherTheory.GraphHQFT

universe w w' v' v u

noncomputable section

theorem TensorCat.GroupAction.compIso_isoId {G : Type w} [Group G] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] (T : GroupAction G C) {a b : G} (hb : b = 1) (h : a * b = a) {X Y : C}
    (f : X ≅ (T.F a).obj Y) : T.compIso h f ((T.isoId hb).app Y).symm = f := by
  subst hb
  have e : ((T.isoId rfl).app Y).symm = (T.unitIso.app Y).symm := by
    ext
    simp [isoId, congrIso]
  rw [e, T.compIso_unitIso]

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace UprightGraph.Refinement

variable {W : HQFT.Cobordism.{0} 2} {Γ : UprightGraph W} {g : C(↥Γ.supportᶜ, X)}

variable (φ) in
theorem arcElem_refl {r : Γ.Arc} (ρ : Path.Homotopic.Quotient x (g (Γ.front r 1))) :
    (refl Γ).arcElem agree_refl φ (r' := r) rfl ρ ρ = 1 :=
  (congrArg (between φ ρ · ρ) (arcClass_refl r)).trans (between_self φ ρ)

variable (φ) in
theorem couponElem_refl {c : Γ.Coupon}
    (τ : Path.Homotopic.Quotient x (g (Γ.couponFront c (unitHalf, unitHalf)))) :
    (refl Γ).couponElem agree_refl φ (c := c) τ τ = 1 :=
  (congrArg (between φ τ · τ) (couponClass_refl c)).trans (between_self φ τ)

theorem baseIso_refl (u : Γ.Colouring φ g S) (c : Γ.Coupon) (top : Bool) :
    (refl Γ).baseIso agree_refl (τ' := u.couponTrack) (τ := u.couponTrack) (U' := u.colour)
      (fun r => ((S.action.isoId (arcElem_refl φ (u.track r))).app (u.colour r)).symm) c top =
        ((S.action.isoId (couponElem_refl φ (u.couponTrack c))).app
          (base φ S u.track u.colour (u.couponTrack c) top)).symm := by
  have key : ∀ {Y Z : C} {f : Y ≅ Z} {e : Z ≅ Y}, f ≪≫ e = Iso.refl _ → f = e.symm :=
    fun {_ _ f e} h => by simpa using congrArg (· ≪≫ e.symm) h
  refine key ((tensorIso_trans_app (S.action.isoId (couponElem_refl φ (u.couponTrack c))) rfl
    _).trans ((congrArg (tensorIso _ _) (funext fun i => ?_)).trans (tensorIso_refl _)))
  refine (S.action.moveIso_trans_isoId (arcElem_refl φ (u.track (Γ.leg top ⟨c, i⟩))) _ _ rfl
    _).trans ?_
  refine (Iso.trans_refl _).trans (Iso.ext ?_)
  exact (congrArg (fun e => (S.action.F _).map (Iso.hom e)) (Iso.symm_self_id _)).trans
    ((S.action.F _).map_id _)

/-- A colouring is isomorphic to itself. -/
def ColouringIso.refl (u : Γ.Colouring φ g S) :
    (Refinement.refl Γ).ColouringIso agree_refl u u where
  iso r := ((S.action.isoId (arcElem_refl φ (u.track r))).app (u.colour r)).symm
  hom_comp c := by
    have h := (S.action.isoId (couponElem_refl φ (u.couponTrack c))).inv.naturality (u.hom c)
    exact (congrArg (fun e => u.hom c ≫ Iso.hom e) (baseIso_refl u c true)).trans
      (h.trans (congrArg (fun e => Iso.hom e ≫ _) (baseIso_refl u c false).symm))
  hom_inserted c hc := (hc ⟨c, rfl⟩).elim

end UprightGraph.Refinement

variable {M N : LabelledSurface S φ}

/-- **A coloured upright graph refines itself.** -/
def UprightBordism.Refinement.refl (P : UprightBordism M N) : P.Refinement P where
  toDiffeomorph := .refl _ _ _
  isPreserving := HQFT.ManifoldOrientation.isPreserving_id _
  place_eq _ := rfl
  refines := UprightGraph.Refinement.refl P.graph
  agree := UprightGraph.Refinement.agree_refl
  colouringIso := .refl P.colouring
  compIso_colourIso _ := S.action.compIso_isoId _ _ _

end FurtherTheorems.GraphHQFT

end
