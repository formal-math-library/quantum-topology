/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.MapsTrack
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.DressIso
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.PassIso

/-!
# The colours of isomorphic coloured cobordisms

An isomorphism of coloured cobordisms gives isomorphisms of the colours of the strands for choices
whose tracks correspond.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.dressIso`
-/

open CategoryTheory TensorCat DefectTQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}

/-- The isomorphisms of colours on an end are those on the other one, followed by those of the
graphs. -/
theorem ColouredSurface.EndIso.Carries.colourIso_eq {D : Type u} [Category.{v} D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] [RightRigidCategory D] {S : BraidedGCrossed k G D}
    {M : ColouredSurface S φ} {P Q : ColouredXGraph S φ} {o : Bool} {r : M.EndIso P o}
    {s : M.EndIso Q o} {f : P.Iso Q} (hf : r.Carries s (.refl M rfl) f.toDiffeomorph
      fun _ _ _ _ τ τ' g => ∃ hr h, g = f.colourIso hr τ τ' h) {m : M.Point} {a : M.marks}
    (γ : M.Track m a) {p : P.Point} {q : Q.Point} {τ : P.Track p (.inl (r.tip a).1)}
    {τ' : Q.Track q (.inl (s.tip a).1)} (hτ hτ' hr h) :
    s.colourIso γ τ' hτ' = r.colourIso γ τ hτ ≪≫ f.colourIso hr τ τ' h := by
  induction γ using Quot.ind with | mk γ =>
  exact Eq.trans (Iso.refl_trans _).symm (hf.2 (Quot.mk _ γ) τ hτ τ' hτ' _ ⟨hr, h, rfl⟩)

namespace ColouredCobordism

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre} {M N : ColouredSurface S φ} {P Q : ColouredCobordism M N}
  {f : P.toColouredXGraph.Iso Q.toColouredXGraph}
  (hf : P.CarriesEnds Q f.toDiffeomorph fun _ _ _ _ τ τ' g => ∃ hr h, g = f.colourIso hr τ τ' h)

include hf in
/-- The ends of arcs at the marked points correspond. -/
theorem CarriesEnds.tip_eq (m : M.marks ⊕ N.marks) : Q.tip m = Prod.map f.arc id (P.tip m) := by
  cases m
  exacts [P.source.tip_eq_map Q.source _ hf.1.1 _, P.target.tip_eq_map Q.target _ hf.2.1 _]

variable [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  [PivotalCategoryB γ.GCentre]

variable {a : Frame M} {b : Frame N} {d : P.Choice a b} {d' : Q.Choice a b}
  (hd : ∀ e, f.MapsTrack (d.track e) (d'.track (e.map f.arc f.coupon)))
  (hs : ∀ m, f.MapsTrack (d.source.track m) (d'.source.track m))
  (ht : ∀ m, f.MapsTrack (d.target.track m) (d'.target.track m)) (hS : IsGCentreConstruction γ S)

/-- **The isomorphism of the colours.** -/
def Choice.dressIso : (d.dress hS).Iso (d'.dress hS) where
  arc := f.arc
  coupon := f.coupon
  legs_eq := f.legs_eq
  toPart :=
    { endOf_eq := by
        rintro (l | m)
        exacts [RibbonGraph.tip_mapLeg f.legs_eq l, hf.tip_eq m]
      mid := fun r r' hr => (f.colourIso hr _ _ (by subst hr; exact hd (.inl r))).symm
      near := Sum.rec (fun l => (f.colourIso
        (congrArg Prod.fst (RibbonGraph.get_of_eq_map (f.legs_eq l.1 l.2.1) _)) _ _
          (f.mapsTrack_leg (hd (.inr l.1)) l.2.1 _)).symm) fun _ => eqToIso rfl
      pass_comp := by
        rintro (l | m | n) A
        · exact f.pass_comp hS _ _ _ _ A
        · exact f.pass_comp_end hS (hf.1.colourIso_eq _ _ _ _ (hs m)) _ _ _ A
        · exact f.pass_comp_end hS (hf.2.colourIso_eq _ _ _ _ (ht n)) _ _ _ A
      hom_comp := fun c =>
        f.hom_comp _ _ (hd (.inr c)) fun top i => f.mapsTrack_leg (hd (.inr c)) top i }
  near_eq _ := ⟨rfl, rfl⟩

end ColouredCobordism

end FurtherTheory.GraphHQFT

end
