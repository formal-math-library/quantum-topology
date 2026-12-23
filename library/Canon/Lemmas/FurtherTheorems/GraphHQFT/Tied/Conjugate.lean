/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.EilenbergMacLane.InnerMaps
import Canon.Lemmas.FurtherTheory.GraphHQFT.ConjugateEnd
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Tied.Stabilise

/-!
# Conjugation and coupons that carry no arcs

The conjugation of a part of a coloured `G`-graph is compatible with leaving out the coupons that
carry no arcs.  The conjugation of a part without strata changes nothing.

## Main results

* `FurtherTheory.GraphHQFT.ColouredXGraph.tied_conjugateOn`: conjugation of the reduced graph.
* `FurtherTheory.GraphHQFT.ColouredXGraph.conjugateOn_eq_self`: a part without strata.
* `FurtherTheory.GraphHQFT.ColouredCobordism.exists_tied_conjugateOn`, `tied_conjugateOn_eq`: both
  for cobordisms.
-/

open Set CategoryTheory MonoidalCategory TensorCat TopologicalSpace
open HQFT (BasedMap)
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open GGraph RibbonGraph
open ColouredSurface.EndIso (pieces)

/-- The conjugation of equal morphisms between tensor products. -/
theorem conj_heq {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (F : C ⥤ C) [F.Monoidal] {m n : ℕ} {e : Fin m → Bool} {e' : Fin n → Bool} {A A' : Fin m → C}
    {B B' : Fin n → C} (hA : A = A') (hB : B = B')
    {f : tensorObj (fun i => signed (e i) (A i)) ⟶ tensorObj fun i => signed (e' i) (B i)}
    {f' : tensorObj (fun i => signed (e i) (A' i)) ⟶ tensorObj fun i => signed (e' i) (B' i)}
    (hf : f ≍ f') :
    (tensorIso F (X := fun i => signed (e i) (F.obj (A i))) rfl
        fun _ => signedIso F (Iso.refl _) rfl).hom ≫ F.map f ≫
      (tensorIso F (X := fun i => signed (e' i) (F.obj (B i))) rfl
        fun _ => signedIso F (Iso.refl _) rfl).inv ≍
    (tensorIso F (X := fun i => signed (e i) (F.obj (A' i))) rfl
        fun _ => signedIso F (Iso.refl _) rfl).hom ≫ F.map f' ≫
      (tensorIso F (X := fun i => signed (e' i) (F.obj (B' i))) rfl
        fun _ => signedIso F (Iso.refl _) rfl).inv := by
  subst hA hB
  obtain rfl := eq_of_heq hf
  rfl

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {T : PointedEilenbergMacLaneOne G X x} {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} (P : ColouredXGraph S T.fundamentalGroupEquiv) (κ : G)
  (D : Clopens P.space.W)

namespace ColouredXGraph

/-- The class of maps off the reduced graph. -/
theorem tiedClass_conjugateOn : (P.tied.conjugateOn κ D).mapClass.comap (.id _) (fun _ hp => hp) =
    (P.conjugateOn κ D).toXGraph.tiedClass T := by
  let α := (conjugationMap T.fundamentalGroupEquiv κ).2
  refine ((P.conjugateOn κ D).toXGraph.bijective_comap_offTied T).1 ?_
  refine Eq.trans ?_ ((P.conjugateOn κ D).toXGraph.comap_tiedClass T).symm
  have h₁ : ∀ c : BasedMap.HomotopyClass X x ↥P.graph.dropLone.supportᶜ
      (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.toXGraph.tiedPoints)),
      ((piecewiseClass (P.tied.offGraph D) (compClass α.1 c) c).comap (.id _) fun _ hp => hp).comap
        P.graph.offTied (fun _ hp => hp) = piecewiseClass (P.offGraph D)
          (compClass α.1 (c.comap P.graph.offTied fun _ hp => hp))
            (c.comap P.graph.offTied fun _ hp => hp) := by
    rintro ⟨c⟩
    exact congrArg BasedMap.HomotopyClass.mk (Subtype.ext (ContinuousMap.ext fun w => rfl))
  have hp : MapsTo (ContinuousMap.id ↥P.graph.supportᶜ)
      (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.toXGraph.tiedPoints))
      (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points)) := fun _ h => h.imp_right And.left
  have h₂ : ∀ c : BasedMap.HomotopyClass X x ↥P.graph.supportᶜ
      (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points)),
      piecewiseClass (P.offGraph D) (compClass α.1 (c.comap _ hp)) (c.comap _ hp) =
        (piecewiseClass (P.offGraph D) (compClass α.1 c) c).comap _ hp := by
    rintro ⟨c⟩
    exact congrArg BasedMap.HomotopyClass.mk (Subtype.ext (ContinuousMap.ext fun w => rfl))
  refine (h₁ _).trans (Eq.trans ?_ (h₂ _))
  exact congrArg (fun c => piecewiseClass (P.offGraph D) (compClass α.1 c) c) (P.comap_tiedClass T)

variable {p q : (P.toXGraph.tied T).Point}

/-- The colours on both parts. -/
theorem pieces_tied_colour (b : Bool) {r : Fin P.graph.arcs}
    (γ : (P.toXGraph.tied T).Track p (.inl r)) :
    (pieces κ P b).colour (p := old (P := P.toXGraph) (T := T) p)
        (liftTrack (P := P.toXGraph) (T := T) (p := p) γ) =
      (pieces κ P.tied b).colour (p := p) γ := by
  cases b <;> rfl

/-- The isomorphisms of detours on both parts. -/
theorem pieces_tied_iso {b b' : Bool} (e : b' = b) {r : Fin P.graph.arcs}
    (β : (P.toXGraph.tied T).Detour p q) (γ : (P.toXGraph.tied T).Track q (.inl r))
    (γ' : (P.toXGraph.tied T).Track p (.inl r)) (a : G) (h₁ h₂ h₁' h₂') :
    pieceIso (pieces κ P) e (p := old p) (q := old q) (liftDetour β) (liftTrack γ) (liftTrack γ')
        h₁ a h₂ ≍ pieceIso (pieces κ P.tied) e (p := p) (q := q) β γ γ' h₁' a h₂' := by
  subst e
  refine (heq_of_eq (pieceIso_rfl (pieces κ P) (p := old p) (q := old q) _ _ _ _ _ _)).trans
    (HEq.trans ?_ (heq_of_eq (pieceIso_rfl (pieces κ P.tied) (p := p) (q := q) _ _ _ _ _ _).symm))
  cases b'
  · rfl
  · have key : ∀ b (hb : elem T.fundamentalGroupEquiv (liftDetour β) = b)
        (h : (conjugationMap T.fundamentalGroupEquiv κ).1 *
          elem T.fundamentalGroupEquiv (liftDetour β) =
            a * (conjugationMap T.fundamentalGroupEquiv κ).1)
        (h' : (conjugationMap T.fundamentalGroupEquiv κ).1 * b =
          a * (conjugationMap T.fundamentalGroupEquiv κ).1),
        S.action.conjIso h (P.colouring.iso (liftDetour β) (liftTrack γ) (liftTrack γ') h₁ _ rfl) =
          S.action.conjIso h'
            (P.colouring.iso (liftDetour β) (liftTrack γ) (liftTrack γ') h₁ b hb) := by
      rintro _ rfl h h'
      rfl
    exact heq_of_eq (key _ (elem_liftDetour β) _ _)

/-- The morphisms of coupons on both parts. -/
theorem pieces_tied_hom (b : Bool) {c : Fin P.graph.dropLone.coupons}
    (γ : (P.toXGraph.tied T).Track p (.inr c)) :
    (pieces κ P b).hom (p := old (P := P.toXGraph) (T := T) p)
        (liftCoupon (P := P.toXGraph) (T := T) (p := p) γ) ≍
      (pieces κ P.tied b).hom (p := p) γ := by
  cases b
  · exact (eqToHom_comp_comp_heq _ _ _).symm
  · have hl (top : Bool) : (fun i => P.colouring.colour (leg (liftCoupon γ) top i)) =
        fun i => P.tied.colouring.colour (p := p) (leg γ top i) :=
      funext fun i => congrArg P.colouring.colour (leg_liftCoupon γ top i).symm
    exact conj_heq (S.action.F _) (hl false) (hl true) (eqToHom_comp_comp_heq _ _ _).symm

/-- **Conjugation of the graph without the coupons that carry no arcs.** -/
theorem tied_conjugateOn : (P.conjugateOn κ D).tied = P.tied.conjugateOn κ D := by
  refine ColouredXGraph.mk_eq_mk rfl (P.tiedClass_conjugateOn κ D) ?_ ?_ ?_
  · intro p hp hp' r γ
    exact P.pieces_tied_colour κ (side D (P := P.tied.toXGraph) ⟨p, hp'⟩) (p := ⟨p, hp'⟩) γ
  · intro p q hp hp' hq hq' r β γ γ' hγ hγ' a ha ha'
    exact P.pieces_tied_iso κ (side_eq D (P := P.tied.toXGraph) β) (p := ⟨p, hp'⟩)
      (q := ⟨q, hq'⟩) β γ γ' a _ _ _ _
  · intro p hp hp' c γ
    exact (eqToHom_comp_comp_heq _ _ _).trans
      (P.pieces_tied_hom κ (side D (P := P.tied.toXGraph) ⟨p, hp'⟩) (p := ⟨p, hp'⟩) γ)

end ColouredXGraph

/-- **A part without strata and base points**: a self-map that conjugates the fundamental group does
not change the class of the maps there. -/
theorem GGraph.piecewiseClass_self {c : G} (α : InnerMap T.fundamentalGroupEquiv c)
    {Q : GGraph X x} {D : Clopens Q.space.W}
    (hD : Disjoint (D : Set Q.space.W) Q.graph.support)
    (hp : Disjoint (D : Set Q.space.W) (boundaryPoints Q.space ∪ Q.points)) :
    piecewiseClass (Q.offGraph D) (compClass α.1 Q.mapClass) Q.mapClass = Q.mapClass := by
  classical
  induction Q.mapClass using Quotient.ind with | _ f
  refine Quotient.sound ?_
  let g : Q.space.W → X := fun w => if h : w ∈ Q.graph.supportᶜ then f.1 ⟨w, h⟩ else x
  have hg₀ : ∀ w : ↥Q.graph.supportᶜ, g w = f.1 w := fun w => dif_pos w.2
  have hg : ContinuousOn g Q.graph.supportᶜ :=
    continuousOn_iff_continuous_domRestrict.2 (f.1.continuous.congr fun w => (hg₀ w).symm)
  let g' : C(Q.space.W, X) := ⟨(D : Set Q.space.W).piecewise g fun _ => x,
    continuous_piecewise (by simp [D.isClopen.frontier_eq])
      (hg.mono (by rw [D.isClopen.isClosed.closure_eq]; exact hD.subset_compl_right))
        continuousOn_const⟩
  obtain ⟨H⟩ := T.isEilenbergMacLaneOne.homotopic_comp_of_conj (n := 2 + 1) (α.1.2 x rfl)
    (T.fundamentalGroupEquiv.symm c) (fun a => T.fundamentalGroupEquiv.injective
      ((α.2 a).trans (by simp))) g'
  have hg' : ∀ w : ↥Q.graph.supportᶜ, (w : Q.space.W) ∈ D → g' w = f.1 w := fun w hw =>
    (piecewise_eq_of_mem (D : Set Q.space.W) g (fun _ => x) hw).trans (hg₀ w)
  have hD' : IsClopen {q : I × ↥Q.graph.supportᶜ | (q.2 : Q.space.W) ∈ D} :=
    D.isClopen.preimage (by fun_prop)
  refine ContinuousMap.HomotopicRel.symm ⟨⟨⟨⟨fun q => if (q.2 : Q.space.W) ∈ D then
      H (q.1, q.2.1) else f.1 q.2, continuous_if (by simp [hD'.frontier_eq])
    (by fun_prop) (by fun_prop)⟩, fun w => ?_, fun w => ?_⟩, fun t w hw => ?_⟩⟩
  · change (if (w : Q.space.W) ∈ D then H (0, w.1) else f.1 w) = f.1 w
    split_ifs with hw
    exacts [(H.apply_zero _).trans (hg' w hw), rfl]
  · change (if (w : Q.space.W) ∈ D then H (1, w.1) else f.1 w) =
      if (w : Q.space.W) ∈ D then α.1.1 (f.1 w) else f.1 w
    split_ifs with hw
    exacts [(H.apply_one _).trans (congrArg α.1.1 (hg' w hw)), rfl]
  · exact if_neg (disjoint_right.1 hp hw)

/-- **The conjugation of a part without strata** changes nothing. -/
theorem ColouredXGraph.conjugateOn_eq_self {Q : ColouredXGraph S T.fundamentalGroupEquiv}
    {D : Clopens Q.space.W} (hD : Disjoint (D : Set Q.space.W) Q.graph.support)
    (hD' : Disjoint (D : Set Q.space.W) ((𝓡∂ (2 + 1)).boundary Q.space.W)) :
    Q.conjugateOn κ D = Q := by
  have hp : Disjoint (D : Set Q.space.W) (boundaryPoints Q.space ∪ Q.points) := by
    refine (hD'.mono_right (Q.space.range_union ▸ union_subset_union (image_subset_range _ _)
      (image_subset_range _ _))).union_right (disjoint_left.2 fun p hp hq => ?_)
    obtain ⟨w, hw, h⟩ := (Q.point_mem p hq).2.2
    exact disjoint_left.1 hD (D.isClopen.connectedComponent_subset hp hw) h
  have hs : ∀ {p : ↥Q.graph.supportᶜ} (h : (p : Q.space.W) ∈ boundaryPoints Q.space ∪ Q.points),
      side D (P := Q.toXGraph) ⟨p, h⟩ = false := fun h => by
    classical
    exact decide_eq_false (disjoint_right.1 hp h)
  refine ColouredXGraph.mk_eq_mk (W := Q.space) (Γ := Q.graph) rfl ?_ ?_ ?_ ?_
  · refine Eq.trans ?_ (GGraph.piecewiseClass_self
      (conjugationMap T.fundamentalGroupEquiv κ).2 hD hp).symm
    induction Q.mapClass using Quotient.ind
    rfl
  · intro p h h' r γ
    have key : ∀ b, b = false →
        (pieces κ Q b).colour (p := ⟨p, h⟩) γ = Q.colouring.colour (p := ⟨p, h'⟩) γ := by
      rintro _ rfl
      rfl
    exact key _ (hs h)
  · intro p q hp hp' hq hq' r β γ γ' hγ hγ' a ha ha'
    have key : ∀ b b' (e : b' = b) (_ : b = false) (ha),
        pieceIso (pieces κ Q) e (p := ⟨p, hp⟩) (q := ⟨q, hq⟩) β γ γ' hγ a ha ≍
          Q.colouring.iso (p := ⟨p, hp'⟩) (q := ⟨q, hq'⟩) β γ γ' hγ' a ha' := by
      rintro _ _ rfl rfl ha
      exact (heq_of_eq (pieceIso_rfl (pieces κ Q) (p := ⟨p, hp⟩) (q := ⟨q, hq⟩) β γ γ' hγ a
        ha)).trans .rfl
    exact key _ _ (side_eq D β) (hs hp) _
  · intro p h h' c γ
    have key : ∀ b, b = false →
        (pieces κ Q b).hom (p := ⟨p, h⟩) γ ≍ Q.colouring.hom (p := ⟨p, h'⟩) γ := by
      rintro _ rfl
      rfl
    exact key _ (hs h)

namespace ColouredCobordism

variable {M N : ColouredSurface S T.fundamentalGroupEquiv} (P : ColouredCobordism M N)
  {D : Clopens P.space.W} {s t} (H : P.CarriesEnds ⟨P.toColouredXGraph.conjugateOn κ D, s, t⟩ id
    fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e)

include H

/-- **Conjugation of the cobordism without the coupons that carry no arcs.** -/
theorem exists_tied_conjugateOn : ∃ s' t',
    (ColouredCobordism.mk (P.toColouredXGraph.conjugateOn κ D) s t).tied =
      ⟨P.tied.toColouredXGraph.conjugateOn κ D, s', t'⟩ ∧
    P.tied.CarriesEnds ⟨P.tied.toColouredXGraph.conjugateOn κ D, s', t'⟩ id
      fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e :=
  exists_mk_eq_mk (P.toColouredXGraph.tied_conjugateOn κ D) (P := P.tied) (j := id)
    (s := s.tied) (t := t.tied) ⟨H.1.tied_eqToIso, H.2.tied_eqToIso⟩

/-- The conjugation of a part that contains only coupons without arcs. -/
theorem tied_conjugateOn_eq (hD : Disjoint (D : Set P.space.W) P.graph.dropLone.support)
    (hD' : Disjoint (D : Set P.space.W) ((𝓡∂ (2 + 1)).boundary P.space.W)) :
    (ColouredCobordism.mk (P.toColouredXGraph.conjugateOn κ D) s t).tied = P.tied := by
  obtain ⟨s', t', e, h₁, h₂⟩ := exists_mk_eq_mk ((P.toColouredXGraph.tied_conjugateOn κ D).trans
    (ColouredXGraph.conjugateOn_eq_self κ hD hD')) (P := P.tied) (j := id) (s := s.tied)
      (t := t.tied) ⟨H.1.tied_eqToIso, H.2.tied_eqToIso⟩
  refine e.trans ?_
  obtain rfl := ColouredSurface.EndIso.eq_of_carries h₁
  obtain rfl := ColouredSurface.EndIso.eq_of_carries h₂
  rfl

end ColouredCobordism

end FurtherTheory.GraphHQFT

end
