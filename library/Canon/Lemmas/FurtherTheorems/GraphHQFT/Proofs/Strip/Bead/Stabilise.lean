/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Adapted
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Front
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Tracks

/-!
# Choices for a graph with an inserted coupon

A choice of a map, of paths and of tracks for the matrix of a coloured cobordism gives one for the
graph with an inserted coupon, if the degrees of paths are adapted to it.  The strands then have the
same colours.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.stabilise`: the map and the paths are the same.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.IsStabilised`: the tracks agree.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.exists_isStabilised`: there is such a choice.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.IsStabilised.pass_heq`: the ways behind faces.
-/

open Set CategoryTheory TensorCat DefectTQFT
open FieldTheoryResults.RimSystem (pathsDegree)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open GGraph (toSigma toSigma_eq arcTrack couponTrack newTrack)
open ColouredSurface (EndIso)
open ColouredXGraph (colour_congr passDegree passDegree_congr pass_comp_congr)

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {γ : Grading G C} [RightRigidCategory γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {M N : ColouredSurface S φ}

namespace ColouredSurface.EndIso

variable {P : ColouredXGraph S φ} {o : Bool} {r : M.EndIso P o} {Γ' : RibbonGraph P.space}
  {J : P.graph.Insertion Γ'} {h : Disjoint P.points Γ'.support} {s : M.EndIso (P.stabilise J h) o}

section

variable (hs : ∀ m, s.toFun m = r.toFun m)

include hs

theorem tip_stabilise (a : M.marks) : s.tip a = J.half (r.tip a) :=
  Γ'.end_injective (((s.apply_mark a).symm.trans (hs a)).trans
    ((r.apply_mark a).trans (J.arc_end (r.tip a) (z := 0) (by norm_num)).symm))

/-- A track of a marked point gives the same track of the arc in both graphs. -/
theorem toSigma_arcTrack {p : M.Point} {m : M.marks} {γ : M.Track p m}
    {q : (P.stabilise J h).Point} {τ : (P.stabilise J h).Track q (.inl (s.tip m).1)}
    (hτ : MarkedSurface.MapsTrack s.toFun γ τ) {q' : P.Point} {τ' : P.Track q' (.inl (r.tip m).1)}
    (hτ' : MarkedSurface.MapsTrack r.toFun γ τ') : toSigma (arcTrack J h τ) = toSigma τ' := by
  have hb : J.arc (s.tip m).1 = (r.tip m).1 :=
    (congrArg (fun a => J.arc a.1) (tip_stabilise hs m)).trans (J.arc_half _)
  have h := r.mapsTrack_arcTrack J h hb.symm ((funext hs : s.toFun = r.toFun) ▸ hτ)
  have key : ∀ {b : Fin P.graph.arcs} (_ : b = (r.tip m).1) {q : P.Point} {τ : P.Track q (.inl b)},
      MarkedSurface.MapsTrack r.toFun γ τ → toSigma τ = toSigma τ' := by
    rintro _ rfl q τ hτ
    obtain rfl := r.eq_point hτ
    obtain rfl := r.eq_point hτ'
    rw [← r.mapsTrack_iff.1 hτ, ← r.mapsTrack_iff.1 hτ']
  exact key hb h

end

theorem colourIso_stabilise
    (hr : r.Carries s (.refl M rfl) id fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e) {p : M.Point}
    {m : M.marks} (γ : M.Track p m) {q : P.Point} {q' : (P.stabilise J h).Point}
    {τ : P.Track q (.inl (r.tip m).1)} {τ' : (P.stabilise J h).Track q' (.inl (s.tip m).1)} (hτ hτ')
    (e : P.colouring.colour τ = (P.stabilise J h).colouring.colour τ') :
    s.colourIso γ τ' hτ' = r.colourIso γ τ hτ ≪≫ eqToIso e := by
  induction γ using Quot.ind with | mk γ =>
  exact Eq.trans (Iso.refl_trans _).symm (hr.2 (Quot.mk _ γ) τ hτ τ' hτ' _ ⟨e, rfl⟩)

end ColouredSurface.EndIso

namespace ColouredCobordism.Choice

variable {P : ColouredCobordism M N} {a : Frame M} {b : Frame N} (d : P.Choice a b)
  {Γ : RibbonGraph P.space} {J : P.graph.Insertion Γ} {h : Disjoint P.points Γ.support}

section Stabilise

variable {s : M.EndIso (P.stabilise J h) false} {t : N.EndIso (P.stabilise J h) true}
  (hs : ∀ m, s.toFun m = P.source.toFun m) (ht : ∀ m, t.toFun m = P.target.toFun m)

/-- **A choice for a graph with an inserted coupon**, with the map and the paths of one for the
graph without it. -/
def stabilise {p : Γ.Stratum → (P.stabilise J h).Point} (δ : ∀ e, (P.stabilise J h).Track (p e) e)
    (hδ : ∀ e, Path.Homotopic.Quotient.mk (d.path (J.incl (Γ.copy e))) =
      (GGraph.image d.map (p := GGraph.oldPoint J h (p e)) ((δ e).map J.incl)).symm) :
    Choice (P := ⟨P.toColouredXGraph.stabilise J h, s, t⟩) a b where
  map := ⟨⟨d.map.1.1.comp J.incl, fun w hw => d.map.1.2 _ hw⟩,
    congrArg (HQFT.BasedMap.HomotopyClass.comap J.incl fun _ hp => hp) d.map.2⟩
  path w := d.path (J.incl w)
  source :=
    { map_eq := fun m w e => d.source.map_eq m (J.incl w) (e.trans (hs m))
      path_eq := fun m w e => d.source.path_eq m (J.incl w) (e.trans (hs m))
      point := fun m => s.point (a.point m)
      track := fun m => s.track (a.track m)
      mapsTrack := fun _ => s.mapsTrack_iff.2 rfl }
  target :=
    { map_eq := fun m w e => d.target.map_eq m (J.incl w) (e.trans (ht m))
      path_eq := fun m w e => d.target.path_eq m (J.incl w) (e.trans (ht m))
      point := fun m => t.point (b.point m)
      track := fun m => t.track (b.track m)
      mapsTrack := fun _ => t.mapsTrack_iff.2 rfl }
  point := p
  track := δ
  path_copy e := by
    obtain ⟨ρ, hρ⟩ := Path.Homotopic.Quotient.mk_surjective (δ e)
    refine (hδ e).trans ?_
    rw [← hρ]
    rfl
  strips := .refl _
  strips_eq _ _ _ := rfl
  rises _ := true

end Stabilise

section Relation

variable {s t} (d' : Choice (P := ⟨P.toColouredXGraph.stabilise J h, s, t⟩) a b)

/-- **The tracks for the graph with an inserted coupon give those for the graph without it.**  The
tracks of both pieces give that of the arc, and the one of the new coupon gives that of the end `e`
of the arc. -/
structure IsStabilised (e : P.graph.Leg ⊕ M.marks ⊕ N.marks) : Prop where
  ends : P.CarriesEnds ⟨P.toColouredXGraph.stabilise J h, s, t⟩ id
    fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e
  endOf_eq : endOf P.tip e = (J.whole, true)
  arc r : toSigma (arcTrack J h (d'.track (.inl r))) = toSigma (d.track (.inl (J.arc r)))
  coupon c : toSigma (couponTrack J h (d'.track (.inr (J.coupon (some c))))) =
    toSigma (d.track (.inr c))
  new : toSigma (newTrack J h (d'.track (.inr (J.coupon none)))) = toSigma (d.endTrack e)

variable {d d'} {e₀ : P.graph.Leg ⊕ M.marks ⊕ N.marks} (H : d.IsStabilised d' e₀)

include H

namespace IsStabilised

theorem endOf_endOld (e : P.graph.Leg ⊕ M.marks ⊕ N.marks) :
    endOf (tip ⟨P.toColouredXGraph.stabilise J h, s, t⟩) (Sum.map J.leg id e) =
      J.half (endOf P.tip e) := by
  rcases e with l | m | n
  exacts [J.tip_leg l, EndIso.tip_stabilise H.ends.1.1 m, EndIso.tip_stabilise H.ends.2.1 n]

/-- The tracks of the ends of the old halves of arcs. -/
theorem endTrack_old (e : P.graph.Leg ⊕ M.marks ⊕ N.marks) :
    toSigma (arcTrack J h (d'.endTrack (Sum.map J.leg id e))) = toSigma (d.endTrack e) := by
  rcases e with l | m | n
  · have hl : J.arc (J.leg l).tip.1 = l.tip.1 :=
      (congrArg (fun a => J.arc a.1) (J.tip_leg l)).trans (J.arc_half _)
    exact (toSigma_eq (congrArg Sum.inl hl) (GGraph.arcTrack_leg J h
      (d'.track (.inr (J.coupon (some l.1)))) l.2.1 (J.leg l).2.2)).trans
        (GGraph.leg_congr (H.coupon l.1) _ _)
  · exact EndIso.toSigma_arcTrack H.ends.1.1 (d'.source.mapsTrack m) (d.source.mapsTrack m)
  · exact EndIso.toSigma_arcTrack H.ends.2.1 (d'.target.mapsTrack n) (d.target.mapsTrack n)

/-- The tracks of the ends of the new halves of arcs. -/
theorem endTrack_inner (e : Bool) :
    toSigma (arcTrack J h (d'.endTrack (.inl (J.inner e)))) = toSigma (d.endTrack e₀) := by
  refine Eq.trans ?_ H.new
  have hl : J.arc (J.inner e).tip.1 = J.whole :=
    (congrArg (fun a => J.arc a.1) (J.tip_inner e)).trans (J.arc_piece e)
  exact toSigma_eq (congrArg Sum.inl hl) (GGraph.arcTrack_new J h
    (d'.track (.inr (J.coupon none))) (J.inner e).2.1 (J.inner e).2.2)

variable [RightRigidCategory C] [PivotalCategoryB C] (hS : IsGCentreConstruction γ S)

theorem near_eq (e : P.graph.Leg ⊕ M.marks ⊕ N.marks) :
    (d'.dress hS).near (Sum.map J.leg id e) = (d.dress hS).near e := by
  rcases e with l | m | n
  exacts [colour_congr (H.endTrack_old (.inl l)), rfl, rfl]

theorem endIso_heq (e : P.graph.Leg ⊕ M.marks ⊕ N.marks) :
    d'.endIso hS (Sum.map J.leg id e) ≍ d.endIso hS e := by
  have key : ∀ {A B B' D : γ.GCentre} (i : A ≅ B) (e : B = B') (j : A ≅ D),
      (i ≪≫ eqToIso e).symm ≪≫ j ≍ i.symm ≪≫ j := by
    rintro A B _ D i rfl j
    exact heq_of_eq (congrArg (fun i : A ≅ B => i.symm ≪≫ j) (Iso.trans_refl i))
  rcases e with l | m | n
  · exact congr_arg_heq Iso.refl (colour_congr (H.endTrack_old (.inl l)))
  · have h₁ := EndIso.colourIso_stabilise H.ends.1 (a.track m) (d.source.mapsTrack m)
      (d'.source.mapsTrack m) (colour_congr (H.endTrack_old (.inr (.inl m)))).symm
    exact (heq_of_eq (congrArg (fun i => i.symm ≪≫ a.objectIso m) h₁)).trans (key _ _ _)
  · have h₁ := EndIso.colourIso_stabilise H.ends.2 (b.track n) (d.target.mapsTrack n)
      (d'.target.mapsTrack n) (colour_congr (H.endTrack_old (.inr (.inr n)))).symm
    exact (heq_of_eq (congrArg (fun i => i.symm ≪≫ b.objectIso n) h₁)).trans (key _ _ _)

/-- **The strands pass behind faces as before** at the ends of the old halves of arcs. -/
theorem pass_heq (e : P.graph.Leg ⊕ M.marks ⊕ N.marks) (A : C) :
    (d'.dress hS).pass (Sum.map J.leg id e) A ≍ (d.dress hS).pass e A := by
  have ht := H.endOf_endOld e
  have h₁ : toSigma (arcTrack J h (d'.track (.inl (endOf (tip
      ⟨P.toColouredXGraph.stabilise J h, s, t⟩) (Sum.map J.leg id e)).1))) =
        toSigma (d.track (.inl (endOf P.tip e).1)) := by
    refine (H.arc _).trans (congrArg (fun r => toSigma (d.track (.inl r))) ?_)
    exact (congrArg (fun a => J.arc a.1) ht).trans (J.arc_half _)
  refine (heq_of_eq ((d'.dress_pass hS (Sum.map J.leg id e) A).trans (congrArg (· ≫ _)
    (ColouredXGraph.pass_stabilise _ J h hS _ _ _ A)))).trans (HEq.trans ?_
      (heq_of_eq (d.dress_pass hS e A).symm))
  exact pass_comp_congr h₁ (H.endTrack_old e) hS (congrArg (·.2 != false) ht) (H.near_eq hS e)
    (H.endIso_heq hS e)

end IsStabilised

end Relation

/-- In front of a stratum the path runs back along a track that has there the right degree. -/
theorem mk_path_eq {r : Fin P.graph.arcs} {w w' : ↥P.graph.supportᶜ} (e : w' = w) {p : P.Point}
    {δ : Path.Homotopic.Quotient p.1 w'} {κ : Path w (P.graph.copy (.inl r))}
    (hκ : (pathsDegree φ d.map.1.1 d.path).deg κ =
      passDegree (d.track (.inl r)) ((δ.cast rfl e.symm).trans (.mk κ))) :
    .mk (d.path w') = (GGraph.image d.map δ).symm := by
  subst e
  rw [Path.Homotopic.Quotient.cast_rfl_rfl] at hκ
  exact (GGraph.deg_eq_elem_iff φ (d.path_copy (.inl r)) κ).1 hκ

theorem mk_path_copy {e : P.graph.Stratum} {w : ↥P.graph.supportᶜ} (he : w = P.graph.copy e)
    {p : P.Point} {δ : Path.Homotopic.Quotient p.1 w}
    (hδ : toSigma (P := P.toXGraph) (p := p) (e := e) (δ.cast rfl he.symm) = toSigma (d.track e)) :
    .mk (d.path w) = (GGraph.image d.map δ).symm := by
  subst he
  have key : ∀ {q : P.Point} {ρ : P.Track q e},
      toSigma (P := P.toXGraph) (p := p) (e := e) δ = toSigma ρ →
        .mk (d.path (P.graph.copy e)) = (GGraph.image d.map ρ).symm →
          .mk (d.path (P.graph.copy e)) = (GGraph.image d.map δ).symm := by
    rintro q ρ ⟨⟩ h
    exact h
  exact key (by simpa using hδ) (d.path_copy e)

section Exists

variable {s t} (hst : P.CarriesEnds ⟨P.toColouredXGraph.stabilise J h, s, t⟩ id
    fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e)
  (hτ : ∀ c, ∃ q, ∃ δ : (P.stabilise J h).Track q (.inr (J.coupon (some c))),
    toSigma (couponTrack J h δ) = toSigma (d.track (.inr c)))

include hst hτ

/-- The tracks of the ends of arcs are given by tracks in the graph with an inserted coupon. -/
theorem exists_endTrack (e : P.graph.Leg ⊕ M.marks ⊕ N.marks) :
    ∃ r q, ∃ δ : (P.stabilise J h).Track q (.inl r),
      toSigma (arcTrack J h δ) = toSigma (d.endTrack e) := by
  rcases e with l | m | n
  · obtain ⟨q, δ, hδ⟩ := hτ l.1
    have hl : J.arc (J.leg l).tip.1 = l.tip.1 :=
      (congrArg (fun a => J.arc a.1) (J.tip_leg l)).trans (J.arc_half _)
    exact ⟨_, _, GGraph.leg δ l.2.1 (J.leg l).2.2, (toSigma_eq (congrArg Sum.inl hl)
      (GGraph.arcTrack_leg J h δ l.2.1 (J.leg l).2.2)).trans (GGraph.leg_congr hδ _ _)⟩
  · exact ⟨_, _, s.track (a.track m), EndIso.toSigma_arcTrack hst.1.1 (s.mapsTrack_iff.2 rfl)
      (d.source.mapsTrack m)⟩
  · exact ⟨_, _, t.track (b.track n), EndIso.toSigma_arcTrack hst.2.1 (t.mapsTrack_iff.2 rfl)
      (d.target.mapsTrack n)⟩

/-- **There is a choice for the graph with an inserted coupon** with the same map and paths, if the
degrees of paths are adapted to it. -/
theorem exists_isStabilised (ha : P.source.Fits a) (hb : P.target.Fits b)
    (hm : ∀ z ∈ Icc (-1 : ℝ) 1,
      Γ.arc (J.piece true) (1 / 2, 1 / 2, z) = P.graph.arc J.whole (1 / 2, 1 / 2, z))
    (hψ : J.IsAdapted (pathsDegree φ d.map.1.1 d.path))
    (hτ' : ∀ r, ∃ q, ∃ δ : (P.stabilise J h).Track q (.inl r),
      toSigma (arcTrack J h δ) = toSigma (d.track (.inl (J.arc r))))
    {e₀ : P.graph.Leg ⊕ M.marks ⊕ N.marks} (he₀ : endOf P.tip e₀ = (J.whole, true)) :
    ∃ d' : Choice (P := ⟨P.toColouredXGraph.stabilise J h, s, t⟩) a b,
      (∀ w, d'.map.1.1 w = d.map.1.1 (J.incl w)) ∧ (∀ w r, d'.path w r = d.path (J.incl w) r) ∧
        d.IsStabilised d' e₀ := by
  obtain ⟨r, q, δ, hδ⟩ := d.exists_endTrack hst hτ e₀
  have hr : J.arc r = J.whole := (Sum.inl_injective (congrArg Sigma.fst hδ)).trans
    (congrArg Prod.fst he₀)
  obtain ⟨ν, hν⟩ := GGraph.exists_newTrack J h hr δ
  replace hν := hν.trans hδ
  choose q₁ δ₁ hδ₁ using hτ'
  choose q₂ δ₂ hδ₂ using hτ
  let Θ : ∀ c, Σ q, (P.stabilise J h).Track q (.inr c) :=
    J.coupon.piCongrLeft (fun c => Σ q, (P.stabilise J h).Track q (.inr c))
      fun | none => ⟨q, ν⟩ | some c => ⟨q₂ c, δ₂ c⟩
  have hΘ : Θ (J.coupon none) = ⟨q, ν⟩ := J.coupon.piCongrLeft_apply_apply _ _ none
  have hΘ' : ∀ c, Θ (J.coupon (some c)) = ⟨q₂ c, δ₂ c⟩ := fun c =>
    J.coupon.piCongrLeft_apply_apply _ _ (some c)
  have hp : ∀ c, Path.Homotopic.Quotient.mk (d.path (J.incl (Γ.copy (.inr c)))) =
      (GGraph.image d.map (p := GGraph.oldPoint J h (Θ c).1) ((Θ c).2.map J.incl)).symm := by
    intro c
    obtain ⟨_ | c, rfl⟩ := J.coupon.surjective c
    · rw [hΘ]
      refine d.mk_path_eq J.incl_new (κ := P.graph.copyPath (.inl J.whole) J.newPlace
        RibbonGraph.centre) ?_
      obtain ⟨w, v, c, hc⟩ := RibbonGraph.exists_outwardPath (Γ := P.graph) ((J.whole, true), true)
        true
      refine (hψ.deg_newPlace hc).trans ((d.deg_front ha hb e₀ true fun u => ?_).trans ?_)
      · rw [he₀]
        exact hc u
      · exact passDegree_congr (congrArg (fun r => toSigma (d.track (.inl r)))
          (congrArg Prod.fst he₀)) hν.symm
    · rw [hΘ']
      exact d.mk_path_copy (J.incl_coupon c) (hδ₂ c)
  have hp' : ∀ r, Path.Homotopic.Quotient.mk (d.path (J.incl (Γ.copy (.inl r)))) =
      (GGraph.image d.map (p := GGraph.oldPoint J h (q₁ r)) ((δ₁ r).map J.incl)).symm := fun r =>
    d.mk_path_eq (J.incl_copy r) ((hψ.deg_place hm r).trans
      ((ColouredXGraph.passDegree_self _).symm.trans (passDegree_congr rfl (hδ₁ r).symm)))
  let τ : ∀ e, (P.stabilise J h).Track (Sum.elim q₁ (fun c => (Θ c).1) e) e :=
    Sum.rec δ₁ fun c => (Θ c).2
  refine ⟨d.stabilise hst.1.1 hst.2.1 τ (Sum.rec hp' hp), fun _ => rfl, fun _ _ => rfl, hst, he₀,
    hδ₁, fun c => Eq.trans ?_ (hδ₂ c), Eq.trans ?_ hν⟩
  · exact congrArg (fun t : Σ q, (P.stabilise J h).Track q (.inr (J.coupon (some c))) =>
      toSigma (couponTrack J h t.2)) (hΘ' c)
  · exact congrArg (fun t : Σ q, (P.stabilise J h).Track q (.inr (J.coupon none)) =>
      toSigma (newTrack J h t.2)) hΘ

end Exists

end ColouredCobordism.Choice

end FurtherTheory.GraphHQFT

end
