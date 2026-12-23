/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Lone.Weight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Lone
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Tied.Colouring

/-!
# State sums of coloured graphs with coupons without arcs

The state sum of a coloured graph is that of the graph without its coupons without arcs, times the
scalars of these coupons.

## Main results

* `FurtherTheory.GraphHQFT.ColouredXGraph.IsStateSum.exists_tied`
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open GGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}

/-- Scalars of a colouring of the faces for equal colours of the graph. -/
theorem PlexusPresentation.scalar_congr {P : GGraph X x} {Q : PlexusPresentation P}
    {φ : FundamentalGroup.Concat X x ≃* G} {n : G → ℕ} {I : ∀ a, Fin (n a) → C}
    (hS : IsGCentreConstruction γ S) {U U' : P.graph.Leg → γ.GCentre} (hU : U = U')
    {V V' : Fin P.graph.arcs → γ.GCentre} (hV : V = V') {a a' : P.graph.Leg → G} (ha : a = a')
    {ψ : ∀ l, signed (l.tip.2 != false) (V l.tip.1) ⟶
      (S.action.F (a l)⁻¹).obj (signed (l.tip.2 != false) (U l))}
    {ψ' : ∀ l, signed (l.tip.2 != false) (V' l.tip.1) ⟶
      (S.action.F (a' l)⁻¹).obj (signed (l.tip.2 != false) (U' l))} (hψ : ∀ l, ψ l ≍ ψ' l)
    {f : ∀ d : Fin P.graph.coupons,
      tensorObj (fun i => signed (((P.graph.legs d false).get i).2 != false) (U ⟨d, false, i⟩)) ⟶
        tensorObj fun i => signed (((P.graph.legs d true).get i).2 != true) (U ⟨d, true, i⟩)}
    {f' : ∀ d : Fin P.graph.coupons,
      tensorObj (fun i => signed (((P.graph.legs d false).get i).2 != false) (U' ⟨d, false, i⟩)) ⟶
        tensorObj fun i => signed (((P.graph.legs d true).get i).2 != true) (U' ⟨d, true, i⟩)}
    (hf : ∀ d, f d ≍ f' d) (c : Q.FaceColouring φ I) :
    scalar hS a ψ f c = scalar hS a' ψ' f' c := by
  subst hU hV ha
  obtain rfl : ψ = ψ' := funext fun l => eq_of_heq (hψ l)
  obtain rfl : f = f' := funext fun d => eq_of_heq (hf d)
  rfl

namespace ColouredXGraph

/-- The colour of a crossing: the isomorphism between the colours of an arc, or their duals, along
two tracks. -/
def crossHom {φ : FundamentalGroup.Concat X x ≃* G} (P : ColouredXGraph S φ) {p q : P.Point}
    {r : Fin P.graph.arcs} (δ : P.Track p (.inl r)) (ρ : P.Track q (.inl r)) (e : Bool) :
    signed e (P.colouring.colour δ) ⟶
      (S.action.F (elem φ (δ.trans ρ.symm))⁻¹⁻¹).obj (signed e (P.colouring.colour ρ)) :=
  (signedIso _ (P.colouring.iso (δ.trans ρ.symm) ρ δ (by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]) _ (inv_inv _).symm) (rfl : e = e)).hom

omit [IsAdditiveSpherical k C] [PivotalCategoryB γ.GCentre] [PivotalCategoryB C]
  [RightRigidCategory C] in
/-- The colours of crossings for equal tracks. -/
theorem crossHom_congr {φ : FundamentalGroup.Concat X x ≃* G} (P : ColouredXGraph S φ)
    {p q : P.Point} {r : Fin P.graph.arcs} {δ δ' : P.Track p (.inl r)} (hδ : δ = δ')
    {ρ ρ' : P.Track q (.inl r)} (hρ : ρ = ρ') (e : Bool) :
    P.crossHom δ ρ e ≍ P.crossHom δ' ρ' e := by
  subst hδ hρ
  rfl

variable {T : PointedEilenbergMacLaneOne G X x} (P : ColouredXGraph S T.fundamentalGroupEquiv)

omit [IsAdditiveSpherical k C] [PivotalCategoryB γ.GCentre] [PivotalCategoryB C]
  [RightRigidCategory C] in
/-- The loop between two tracks of an arc off the reduced graph. -/
theorem liftDetour_between {p q : P.tied.Point} {r : Fin P.graph.arcs} (δ : P.tied.Track p (.inl r))
    (ρ : P.tied.Track q (.inl r)) :
    liftDetour (p := p) (q := q) (δ.trans ρ.symm) = (liftTrack δ).trans (liftTrack ρ).symm :=
  ((congrArg _ (RibbonGraph.liftTied_symm (w := (old q).1) (v := P.graph.copy (.inl r)) ρ)).trans
    (RibbonGraph.liftTied_trans (w := (old p).1) (v := P.graph.copy (.inl r)) (u := (old q).1)
      _ _)).symm

omit [IsAdditiveSpherical k C] [PivotalCategoryB γ.GCentre] [PivotalCategoryB C]
  [RightRigidCategory C] in
/-- Off both graphs, the colours of the crossings are the same. -/
theorem crossHom_tied {p q : P.tied.Point} {r : Fin P.graph.arcs} (δ : P.tied.Track p (.inl r))
    (ρ : P.tied.Track q (.inl r)) (e : Bool) :
    P.tied.crossHom δ ρ e ≍ P.crossHom (liftTrack δ) (liftTrack ρ) e := by
  have key : ∀ (β : P.Detour (old p) (old q)) (_ : (liftTrack δ).trans (liftTrack ρ).symm = β)
      (a : G) (_ : (elem T.fundamentalGroupEquiv β)⁻¹⁻¹ = a) (h₁) (h₂),
      (signedIso (S.action.F a) (P.colouring.iso β (liftTrack ρ) (liftTrack δ) h₁ a h₂)
        (rfl : e = e)).hom ≍ P.crossHom (liftTrack δ) (liftTrack ρ) e := by
    rintro _ rfl _ rfl h₁ h₂
    rfl
  exact key (liftDetour (p := p) (q := q) (δ.trans ρ.symm)) (P.liftDetour_between δ ρ).symm _
    (congrArg (fun a : G => a⁻¹⁻¹) (elem_liftDetour (p := p) (q := q) _)) _ _

omit [IsAdditiveSpherical k C] [PivotalCategoryB γ.GCentre] [PivotalCategoryB C]
  [RightRigidCategory C] in
/-- The loop between the tracks of an arc and of a coupon. -/
theorem between_tied {P : ColouredXGraph S T.fundamentalGroupEquiv}
    {Q : PlexusPresentation P.toXGraph} {g : C(↥P.graph.dropLone.supportᶜ, X)}
    (h : Q.map.1.1.HomotopicRel (g.comp P.graph.offTied) Q.trackedMap.marked)
    (hq : .mk (TrackedMap.tiedMap (Q := Q.trackedMap) h) = P.tiedClass T)
    (l : P.graph.dropLone.Leg) :
    liftDetour (P.tied.between (PlexusPresentation.dropLone h hq) l) =
      P.between Q (P.graph.tiedLeg l) := by
  refine (P.liftDetour_between ((PlexusPresentation.dropLone h hq).track (.inl l.tip.1))
    (leg ((PlexusPresentation.dropLone h hq).track (.inr l.1)) l.2.1 l.2.2)).trans ?_
  exact congrArg₂ (fun δ ρ => Path.Homotopic.Quotient.trans δ (Path.Homotopic.Quotient.symm ρ))
    (TrackedMap.liftTrack_tied h hq l.tip.1) (TrackedMap.liftTrack_leg_tied h hq l.1 l.2.1 l.2.2)

/-- **The state sum of a coloured graph** is that of the graph without its coupons without arcs,
times the scalars of these coupons. -/
theorem IsStateSum.exists_tied {P : ColouredXGraph S T.fundamentalGroupEquiv}
    {Q : PlexusPresentation P.toXGraph} {hS : IsGCentreConstruction γ S} {n : G → ℕ}
    {I : ∀ a, Fin (n a) → C} {z : k} (H : P.IsStateSum Q hS I z) :
    ∃ (Q' : PlexusPresentation P.tied.toXGraph) (z' : k),
      z = (Weight.scalar S T.fundamentalGroupEquiv).total P * z' ∧
        P.tied.IsStateSum Q' hS I z' := by
  obtain ⟨g, h, hq⟩ := Q.trackedMap.exists_tied T
  refine ⟨.dropLone h hq, _, ?_, H.isGFusion, H.isPivotalFunctor, H.isRepresentativeSimples,
    H.neutralDim_ne_zero, rfl⟩
  rw [H.eq_sum, mul_left_comm]
  refine congrArg (_ * ·) ?_
  rw [← smul_eq_mul (_ : k), smul_finsum]
  refine finsum_eq_of_bijective _ (PlexusPresentation.colouringEquiv h hq).bijective fun c => ?_
  rw [smul_eq_mul, mul_left_comm]
  refine congrArg₂ (· * ·) (finprod_comp_equiv (PlexusPresentation.faceEquivDropLone h hq)).symm ?_
  refine (PlexusPresentation.scalar_eq_dropLone h hq hS _ _ _ c).trans
    (congrArg₂ (· * ·) ?_ (PlexusPresentation.scalar_congr hS ?_ ?_ ?_ ?_ ?_ _))
  · exact (Weight.total_scalar S P fun c => Q.track (.inr c)).symm
  · exact funext fun l =>
      congrArg P.colouring.colour (TrackedMap.liftTrack_leg_tied h hq l.1 l.2.1 l.2.2).symm
  · exact funext fun r => congrArg P.colouring.colour (TrackedMap.liftTrack_tied h hq r).symm
  · exact funext fun l => congrArg (fun a : G => a⁻¹)
      ((congrArg _ (between_tied h hq l)).symm.trans (elem_liftDetour _))
  · exact fun l => (P.crossHom_congr (TrackedMap.liftTrack_tied h hq _).symm
      (TrackedMap.liftTrack_leg_tied h hq _ _ _).symm _).trans (P.crossHom_tied _ _ _).symm
  · intro d
    exact HEq.symm (((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans
      (congr_arg_heq (fun τ => P.colouring.hom τ) (TrackedMap.liftCoupon_tied h hq d)))

end ColouredXGraph

end FurtherTheory.GraphHQFT

end
