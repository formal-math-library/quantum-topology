/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Change
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Collar
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Degrees
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Stabilise
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Move

/-!
# The colours and degrees for a graph with an inserted coupon

The tracks of a graph with an inserted coupon can be chosen such that the new halves of arcs have
the colours and degrees of the divided half.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.exists_choices_stabilise`
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT RibbonGraphB
open FurtherTheory.GraphHQFT.RibbonGraph (IsDegree sheet)
open FieldTheoryResults.RimSystem (pathsDegree)
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open GGraph (toSigma)
open ColouredXGraph (colour_congr pass_congr pass_comp_congr passDegree)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  {γ : Grading G C} [RightRigidCategory γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  (hS : IsGCentreConstruction γ S)

/-- The way of an arc behind a face to a free end is one behind faces of one degree. -/
theorem ColouredXGraph.passesBehind {φ : FundamentalGroup.Concat X x ≃* G} {P : ColouredXGraph S φ}
    {r : Fin P.graph.arcs} {p q : P.Point} (δ : P.Track p (.inl r)) (ρ : P.Track q (.inl r))
    {U : γ.GCentre} (j : P.colouring.colour ρ ≅ U) :
    PassesBehind hS (passDegree δ ρ) (j.symm ≪≫ passIso δ ρ) fun e A => P.pass hS δ ρ e A ≫
      (signedIso (𝟭 _) (Y := U) j (rfl : e = e)).hom.f ▷ A where
  eq_of_mem e A hA := by
    rw [pass_comp_eq_behind, dif_pos hA, behind_hom]
  eq_zero e A hA := by
    rw [pass_comp_eq_behind, dif_neg hA]

variable {T : PointedEilenbergMacLaneOne G X x} {M N : ColouredSurface S T.fundamentalGroupEquiv}

namespace ColouredCobordism

variable {P : ColouredCobordism M N} {Γ : RibbonGraph P.space}

/-- **The dress of the graph with an inserted coupon**, up to isomorphisms of colours. -/
theorem Choice.IsStabilised.exists_isBead {J : P.graph.Insertion Γ}
    {h : Disjoint P.points Γ.support} {s t} {a : Frame M} {b : Frame N} {d : P.Choice a b}
    {d' : Choice (P := ⟨P.toColouredXGraph.stabilise J h, s, t⟩) a b}
    {e₀ : P.graph.Leg ⊕ M.marks ⊕ N.marks} (H : d.IsStabilised d' e₀) :
    ∃ (D : Dress (Grading.GCentre.forget γ) Γ
        (tip ⟨P.toColouredXGraph.stabilise J h, s, t⟩)) (φ : D.Iso (d'.dress hS)),
      φ.arc = .refl _ ∧ (d.dress hS).IsBead J D
        (P.colouring.colour (d.track (.inl (endOf P.tip e₀).1))) ((d.dress hS).near e₀) fun e A =>
          P.pass hS (d.track (.inl (endOf P.tip e₀).1)) (d.endTrack e₀) e A ≫
            (signedIso (𝟭 _) (Y := (d.dress hS).near e₀) (d.endIso hS e₀)
              (rfl : e = e)).hom.f ▷ A := by
  have hw := congrArg Prod.fst H.endOf_eq
  have hh : ∀ {e}, endOf P.tip e = (J.whole, true) → e = e₀ := fun he =>
    P.bijective_endOf.1 (he.trans H.endOf_eq.symm)
  refine Dress.exists_isBead (d := d.dress hS) (e := d'.dress hS) (d.endIso hS e₀)
    (κ := fun e A => P.pass hS (d.track (.inl (endOf P.tip e₀).1)) (d.endTrack e₀) e A)
    (fun a => H.endOf_endOld (.inr a)) (fun r => colour_congr (H.arc r)) ?_ (H.near_eq hS)
    (fun e => colour_congr (H.endTrack_inner e)) (fun e he => by rw [hh he]) (H.pass_heq hS)
    (fun e A => ?_) (fun e A he => ?_) (fun c => ?_)
    ⟨_, P.colouring.stabiliseHom_none J h (d'.track (.inr (J.coupon none)))⟩
  · exact congrArg (fun r => P.colouring.colour (d.track (.inl r))) hw.symm
  · refine (heq_of_eq (ColouredXGraph.pass_stabilise _ J h hS _ _ _ A)).trans (pass_congr ?_
      (H.endTrack_inner e) hS (congrArg (·.2 != false) (J.tip_inner e)))
    refine (H.arc _).trans (congrArg (fun r => toSigma (d.track (.inl r))) ?_)
    exact (congrArg (fun a => J.arc a.1) (J.tip_inner e)).trans ((J.arc_piece e).trans hw.symm)
  · obtain rfl := hh he
    refine (heq_of_eq (d.dress_pass hS e A)).trans ?_
    exact pass_comp_congr (δ := d.track (.inl (endOf P.tip e).1)) (ρ := d.endTrack e) rfl rfl hS
      (congrArg (·.2 != false) he) rfl .rfl
  · have key : ∀ {A A' B B' : γ.GCentre} (hA : A = A') (hB : B = B') (f : A' ⟶ B'),
        eqToHom hA ≫ f ≫ eqToHom hB.symm ≍ f := by
      rintro A _ B _ rfl rfl f
      simp
    refine (heq_of_eq (P.colouring.stabiliseHom_some J h
      (d'.track (.inr (J.coupon (some c)))))).trans ?_
    exact (key _ (P.colouring.base_old J h _ true) _).trans (ColouredXGraph.hom_congr (H.coupon c))

/-- **Choices for a graph with an inserted coupon** and for the graph without it.  The maps and
paths agree.  Up to isomorphisms of the colours, the new halves of arcs have the colours of the
divided half, and the curves in front of them and behind them have the same degrees. -/
theorem exists_choices_stabilise (J : P.graph.Insertion Γ) (h : Disjoint P.points Γ.support) (s t)
    (hst : P.CarriesEnds ⟨P.toColouredXGraph.stabilise J h, s, t⟩ id
      fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e) {a : Frame M} {b : Frame N}
    (ha : P.source.Fits a) (hb : P.target.Fits b)
    (hm : ∀ z ∈ Icc (-1 : ℝ) 1,
      Γ.arc (J.piece true) (1 / 2, 1 / 2, z) = P.graph.arc J.whole (1 / 2, 1 / 2, z)) :
    ∃ (d : P.Choice a b)
      (d' : Choice (P := ⟨P.toColouredXGraph.stabilise J h, s, t⟩) a b)
      (D : Dress (Grading.GCentre.forget γ) Γ (tip ⟨P.toColouredXGraph.stabilise J h, s, t⟩))
      (φ : D.Iso (d'.dress hS)) (v g g' : G) (V U : γ.GCentre) (θ : U ≅ (S.action.F g).obj V)
      (κ : ∀ (e : Bool) (A : C), A ⊗ (signed e V).1 ⟶ (signed e U).1 ⊗ A),
      (∀ w, d'.map.1.1 w = d.map.1.1 (J.incl w)) ∧ (∀ w r, d'.path w r = d.path (J.incl w) r) ∧
      φ.arc = .refl _ ∧ (d.dress hS).IsBead J D V U κ ∧ γ.component v V.1 ∧
      PassesBehind hS g θ κ ∧
      (∀ z, IsDegree T.fundamentalGroupEquiv d.path
        (fun r => sheet ((J.whole, true), true) (1 - r, outward z)) (bif z then g else g')) ∧
      (∀ n ∈ ({(J.piece true, true), (J.piece false, false), (J.piece false, true)} :
          Set (Fin Γ.arcs × Bool)), ∀ z, IsDegree T.fundamentalGroupEquiv d.path
        (fun r => sheet (n, true) (1 - r, outward z)) (bif z then g else g')) ∧
      IsDegree T.fundamentalGroupEquiv d.path
        (fun r => sheet ((J.whole, true), true) (0, 2 * r - 1)) 1 := by
  have := T.isEilenbergMacLaneOne.1
  choose p τ hτ hτ' using GGraph.exists_stabilisedTrack J h
  obtain ⟨d₁⟩ := P.nonempty_choice a b
  let d₀ := Choice.ofTracks (g := d₁.map) (fun m => d₁.source.map_eq m _ rfl)
    (fun m => d₁.target.map_eq m _ rfl) τ
  obtain ⟨u, hu, hψ⟩ := J.exists_isAdapted hm
    (pathsDegree T.fundamentalGroupEquiv d₀.map.1.1 d₀.path)
  obtain ⟨η, hη⟩ := d₀.exists_gauge hu
  rw [← hη] at hψ
  let d := d₀.withPath η
  obtain ⟨e₀, he₀⟩ := P.bijective_endOf.2 (J.whole, true)
  obtain ⟨d', hd, hd', H⟩ := d.exists_isStabilised hst (fun c => hτ' _ c rfl) ha hb hm hψ
    (fun r => hτ _ r rfl) he₀
  obtain ⟨D, φ, hφ, hB⟩ := H.exists_isBead hS
  choose E m c hc using fun z =>
    RibbonGraph.exists_outwardPath (Γ := P.graph) ((J.whole, true), true) z
  let ψ := pathsDegree T.fundamentalGroupEquiv d.map.1.1 d.path
  have hg : ∀ z, ψ.deg (c z) = bif z then passDegree (d.track (.inl (endOf P.tip e₀).1))
      (d.endTrack e₀) else ψ.deg (c false) := fun z => by
    cases z
    · rfl
    · refine d.deg_front ha hb e₀ true fun u => ?_
      rw [he₀]
      exact hc true u
  exact ⟨d, d', D, φ, GGraph.degree _ (d.track (.inl (endOf P.tip e₀).1)), _, ψ.deg (c false), _, _,
    _, _, hd, hd', hφ, hB, (hS.2.1 _ _).1 (P.colouring.colour_mem _),
    ColouredXGraph.passesBehind hS _ _ _, fun z w v p hp => (ψ.deg_eq_of_apply_eq p (c z) fun r =>
      Subtype.ext ((hp r).trans (hc z r).symm)).trans (hg z),
    fun n hn z w v p hp => (hψ.deg_sheet hm (hc z) hn p hp).trans (hg z), hψ.deg_edge⟩

end ColouredCobordism

end FurtherTheory.GraphHQFT

end
