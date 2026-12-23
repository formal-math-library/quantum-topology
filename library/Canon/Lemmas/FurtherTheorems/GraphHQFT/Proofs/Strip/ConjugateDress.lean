/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Conjugate
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.GaugeIso

/-!
# The colours of a conjugated graph

The conjugation of a part of a coloured cobordism changes the colours of the strands and coupons of
this part by an element of the group.  If they are changed by its inverse, then the colours are
those of the cobordism again.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.conjugateTurn`: the change of the colours.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.conjugateIso`: it is undone.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT TopologicalSpace

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} (κ : G)

section Pieces

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} (P : ColouredXGraph S φ)

/-- The element by which the colours change on one of the parts. -/
def pieceElem (φ : FundamentalGroup.Concat X x ≃* G) (b : Bool) : G :=
  bif b then (conjugationMap φ κ).1 else 1

open ColouredSurface.EndIso (pieces)

variable {P} in
/-- The change of a colour. -/
def pieceTurn {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) : ∀ b,
    (pieces κ P b).colour (p := p) γ ≅
      (S.action.F (pieceElem κ φ b)).obj (P.colouring.colour γ)
  | true => Iso.refl _
  | false => S.action.oneIso rfl _

variable {P}

/-- The elements of detours are conjugated. -/
theorem pieceElem_mul {p q : P.Point} (β : P.Detour p q) : ∀ (b : Bool) {a a' : G}
    (_ : GGraph.elem φ (P := { P.toXGraph with mapClass := bif b then (P.conjugate κ).mapClass
      else P.mapClass }) (p := p) (q := q) β = a') (_ : GGraph.elem φ β = a),
    a' * pieceElem κ φ b = pieceElem κ φ b * a
  | true, a, a', ha', ha => by
    have h := ha'.symm.trans (GGraph.elem_conjugate (P := P.toXGraph) (conjugationMap φ κ).2 β)
    rw [h, ha]
    exact inv_mul_cancel_right _ _
  | false, a, a', ha', ha => by
    obtain rfl := ha'.symm.trans ha
    exact (mul_one _).trans (one_mul _).symm

/-- The isomorphisms of detours for the changed colours. -/
theorem compIso_pieceTurn {b b' : Bool} (e : b' = b) {p q : P.Point} {r : Fin P.graph.arcs}
    (β : P.Detour p q) (γ : P.Track q (.inl r)) (γ' : P.Track p (.inl r)) (hγ : β.trans γ = γ')
    {a a' m : G} (ha') (ha) (h₁ : a' * pieceElem κ φ b' = m) (h₂ : pieceElem κ φ b * a = m) :
    S.action.compIso h₁ (pieceIso (pieces κ P) e β γ γ' hγ a' ha') (pieceTurn κ γ b') =
      S.action.compIso h₂ (pieceTurn κ γ' b) (P.colouring.iso β γ γ' hγ a ha) := by
  subst e
  rw [pieceIso_rfl]
  cases b'
  · obtain rfl : a' = a := ha'.symm.trans ha
    exact S.action.compIso_oneIso h₁ h₂ _
  · have hc : (conjugationMap φ κ).1 * a = a' * (conjugationMap φ κ).1 :=
      (pieceElem_mul κ β true ha' ha).symm
    refine Eq.trans ?_ (S.action.compIso_conjIso hc h₁ h₂ _)
    exact congrArg (fun f => S.action.compIso h₁ f (Iso.refl _))
      (P.colouring.conjugate_iso (conjugationMap φ κ).2 β γ γ' hγ ha' ha hc)

/-- The morphisms of coupons for the changed colours. -/
theorem hom_comp_pieceTurn {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c))
    (b : Bool) : (pieces κ P b).hom (p := p) γ ≫ (tensorIso (S.action.F (pieceElem κ φ b))
      (Y := fun i => signed (((P.graph.legs c true).get i).2 != true)
        (P.colouring.colour (GGraph.leg γ true i))) rfl fun i => signedIso _
          (pieceTurn κ (GGraph.leg γ true i) b) rfl).hom =
    (tensorIso (S.action.F (pieceElem κ φ b))
      (Y := fun i => signed (((P.graph.legs c false).get i).2 != false)
        (P.colouring.colour (GGraph.leg γ false i))) rfl fun i => signedIso _
          (pieceTurn κ (GGraph.leg γ false i) b) rfl).hom ≫
      (S.action.F (pieceElem κ φ b)).map (P.colouring.hom γ) := by
  cases b
  · refine (congrArg (_ ≫ Iso.hom ·) (tensorIso_oneIso S.action rfl _)).trans
      ((S.action.oneIso_naturality rfl _).trans
        (congrArg (Iso.hom · ≫ _) (tensorIso_oneIso S.action rfl _)).symm)
  · have key : ∀ {A A' B B' : C} (E : A ≅ B) (E' : A' ≅ B') (f : B ⟶ B'),
        (E.hom ≫ f ≫ E'.inv) ≫ E'.hom = E.hom ≫ f := fun E E' f => by simp
    exact key (P.colouring.conjugateBase (conjugationMap φ κ).2 γ false)
      (P.colouring.conjugateBase (conjugationMap φ κ).2 γ true)
      ((S.action.F (conjugationMap φ κ).1).map (P.colouring.hom γ))

/-- The element of a detour in a conjugated graph. -/
theorem elem_conjugateOn (D : Clopens P.space.W) {p q : P.Point} (β : P.Detour p q) :
    GGraph.elem φ (P := (P.conjugateOn κ D).toXGraph) (p := p) (q := q) β *
        pieceElem κ φ (GGraph.side D q) =
      pieceElem κ φ (GGraph.side D p) * GGraph.elem φ β := by
  rw [GGraph.side_eq D β]
  exact pieceElem_mul κ β _ (GGraph.elem_piecewise (m := fun b => bif b then
    (P.conjugate κ).mapClass else P.mapClass) D β).symm rfl

end Pieces

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre} {M N : ColouredSurface S φ}

/-- The isomorphisms of the colours of a strand behind a face. -/
theorem compIso_passIso {P : ColouredXGraph S φ}
    (D : Clopens P.space.W) {p q : P.Point} {r : Fin P.graph.arcs} (δ : P.Track p (.inl r))
    (ρ : P.Track q (.inl r)) {m : G}
    (h₁ : ColouredXGraph.passDegree (P := P.conjugateOn κ D) (p := p) (q := q) δ ρ *
      pieceElem κ φ (GGraph.side D p) = m)
    (h₂ : pieceElem κ φ (GGraph.side D q) * ColouredXGraph.passDegree δ ρ = m) :
    S.action.compIso h₁ (ColouredXGraph.passIso (P := P.conjugateOn κ D) (p := p) (q := q) δ ρ)
        (pieceTurn κ δ (GGraph.side D p)) =
      S.action.compIso h₂ (pieceTurn κ ρ (GGraph.side D q)) (ColouredXGraph.passIso δ ρ) :=
  compIso_pieceTurn κ (GGraph.side_eq D (p := q) (q := p) (ρ.trans δ.symm)) _ δ ρ
    (trans_symm_trans_track δ ρ) _ rfl h₁ h₂

/-- The same at an end, where the colour is compared with another one. -/
theorem compIso_passIso_end {P : ColouredXGraph S φ}
    {D : Clopens P.space.W} {o : Bool} (r : M.EndIso P o) (hD : Disjoint (D : Set P.space.W)
      ((modelWithCornersEuclideanHalfSpace (2 + 1)).boundary P.space.W)) {i : M.marks} {w : M.Point}
    {t : M.Track w i} {p q : P.Point} {ρ : P.Track q (.inl (r.tip i).1)} (h) {U : _}
    (j : M.colour t ≅ U) (δ : P.Track p (.inl (r.tip i).1)) {m : G}
    (h₁ : ColouredXGraph.passDegree (P := P.conjugateOn κ D) (p := p) (q := q) δ ρ *
      pieceElem κ φ (GGraph.side D p) = m)
    (h₂ : 1 * ColouredXGraph.passDegree δ ρ = m) :
    S.action.compIso h₁ ((((r.conjugateOn κ hD).colourIso t ρ h).symm ≪≫ j).symm ≪≫
        ColouredXGraph.passIso (P := P.conjugateOn κ D) (p := p) (q := q) δ ρ)
          (pieceTurn κ δ (GGraph.side D p)) =
      S.action.compIso h₂ (S.action.oneIso rfl U)
        (((r.colourIso t ρ h).symm ≪≫ j).symm ≪≫ ColouredXGraph.passIso δ ρ) := by
  have hq := ColouredSurface.EndIso.side_eq_false hD (r.start_mem_boundary h)
  have aux : ∀ {b} (hb : GGraph.side D q = b) {h₃ h₄},
      eqToIso (Colouring.piecewise_colour (ColouredSurface.EndIso.pieces κ P) hb ρ) ≪≫
        S.action.compIso (c := m) h₃ (pieceTurn κ ρ (GGraph.side D q))
          (ColouredXGraph.passIso δ ρ) =
          S.action.compIso h₄ (pieceTurn κ ρ b) (ColouredXGraph.passIso δ ρ) := by
    rintro _ rfl h₃ h₄
    exact Iso.refl_trans _
  have h₃ : pieceElem κ φ (GGraph.side D q) * ColouredXGraph.passDegree δ ρ = m := by
    rw [hq]
    exact h₂
  obtain rfl : ColouredXGraph.passDegree δ ρ = m := (one_mul _).symm.trans h₂
  refine (S.action.iso_trans_compIso h₁ _ _ _).trans ((congrArg (_ ≪≫ ·)
    (compIso_passIso κ D δ ρ h₁ h₃)).trans (Eq.trans ?_ (S.action.oneIso_compIso h₂ _).symm))
  refine Eq.trans ?_ (congrArg (((r.colourIso t ρ h).symm ≪≫ j).symm ≪≫ ·)
    ((aux hq (h₃ := h₃) (h₄ := h₂)).trans (S.action.oneIso_compIso h₂ _)))
  have key : ∀ {A B B' U Z : γ.GCentre} (c : A ≅ B) (e : B ≅ B') (j : A ≅ U) (f : B' ≅ Z),
      ((c ≪≫ e).symm ≪≫ j).symm ≪≫ f = (c.symm ≪≫ j).symm ≪≫ e ≪≫ f := fun c e j f => by
    ext1
    simp
  exact key _ _ j _

namespace ColouredCobordism.Choice

variable {P : ColouredCobordism M N} {a : Frame M} {b : Frame N}
  {D : Clopens P.space.W} (hD : Disjoint (D : Set P.space.W)
    ((modelWithCornersEuclideanHalfSpace (2 + 1)).boundary P.space.W)) (d : P.Choice a b)
  {c : Path x x} {l : ↥P.graph.supportᶜ → Path x x}
  (hl : ∀ e, P.graph.copy e ∈ P.offGraph D → φ (.mk (l (P.graph.copy e))) = φ (.mk c))

/-- The change of the colour of an arc in its middle. -/
def midTurn {r r' : Fin P.graph.arcs} (hr : r' = r) : (d.conjugateOn κ hD hl).gdress.mid r' ≅
    (S.action.F (pieceElem κ φ (GGraph.side D (d.point (.inl r))))).obj (d.gdress.mid r) :=
  hr ▸ pieceTurn κ (d.track (.inl r')) _

/-- The change of the colour of an arc at its end. -/
def nearTurn : ∀ h, (d.conjugateOn κ hD hl).gdress.near h ≅ (S.action.F
    (Sum.elim (fun l => pieceElem κ φ (GGraph.side D (d.point (.inr l.1)))) (fun _ => 1) h)).obj
      (d.gdress.near h)
  | .inl l => pieceTurn κ (GGraph.leg (d.track (.inr l.1)) l.2.1 l.2.2) _
  | .inr _ => S.action.oneIso rfl _

theorem compIso_nearTurn (h) {m : G}
    (h₁ : (d.conjugateOn κ hD hl).gdress.degree h *
      pieceElem κ φ (GGraph.side D (d.point (.inl (endOf P.tip h).1))) = m)
    (h₂ : (Sum.elim (fun l => pieceElem κ φ (GGraph.side D (d.point (.inr l.1)))) (fun _ => 1) h) *
      d.gdress.degree h = m) :
    S.action.compIso h₁ ((d.conjugateOn κ hD hl).gdress.iso h) (d.midTurn κ hD hl rfl) =
      S.action.compIso h₂ (d.nearTurn κ hD hl h) (d.gdress.iso h) := by
  rcases h with l | m | m
  · exact compIso_passIso κ D (P := P.toColouredXGraph) (d.track (.inl l.tip.1))
      (GGraph.leg (d.track (.inr l.1)) l.2.1 l.2.2) h₁ h₂
  · exact compIso_passIso_end κ P.source hD _ (a.objectIso m) (d.track (.inl (P.source.tip m).1))
      h₁ h₂
  · exact compIso_passIso_end κ P.target hD _ (b.objectIso m) (d.track (.inl (P.target.tip m).1))
      h₁ h₂

/-- **The colours are turned by the conjugation of a part.** -/
def conjugateTurn : d.gdress.Turn (d.conjugateOn κ hD hl).gdress (f := id) (g := id)
    P.graph.legs_eq_map_id .inr
      (fun s => pieceElem κ φ (GGraph.side D (d.point s))) fun _ => 1 where
  endOf_eq h := by rcases h <;> rfl
  mid _ _ hr := d.midTurn κ hD hl hr
  near
    | .inl l => d.nearTurn κ hD hl (.inl l)
    | .inr a => d.nearTurn κ hD hl (.inr a)
  degree_eq
    | .inl _ => elem_conjugateOn κ D _
    | .inr (.inl m) => by
      have h := elem_conjugateOn κ D (P := P.toColouredXGraph)
        ((d.source.track m).trans (d.track (.inl (P.source.tip m).1)).symm)
      rwa [ColouredSurface.EndIso.side_eq_false hD
        (P.source.start_mem_boundary (d.source.mapsTrack m))] at h
    | .inr (.inr m) => by
      have h := elem_conjugateOn κ D (P := P.toColouredXGraph)
        ((d.target.track m).trans (d.track (.inl (P.target.tip m).1)).symm)
      rwa [ColouredSurface.EndIso.side_eq_false hD
        (P.target.start_mem_boundary (d.target.mapsTrack m))] at h
  iso_comp
    | .inl l => d.compIso_nearTurn κ hD hl (.inl l) _ _
    | .inr a => d.compIso_nearTurn κ hD hl (.inr a) _ _
  hom_comp c := hom_comp_pieceTurn κ (d.track (.inr c)) _

variable [RightRigidCategory C] [PivotalCategoryB C] [PivotalCategoryB γ.GCentre]
  (hS : IsGCentreConstruction γ S)

/-- The elements that undo the conjugation of a part. -/
def unturn (D : Clopens P.space.W) (s : P.graph.Stratum) : G :=
  (pieceElem κ φ (GGraph.side D (d.point s)))⁻¹

/-- **The colours are those of the conjugated graph, turned back.** -/
def conjugateIso : (d.gdress.toDress hS).Iso
    (((d.conjugateOn κ hD hl).gdress.gauge (d.unturn κ D)).toDress hS) :=
  (d.conjugateTurn κ hD hl).toIso hS (fun _ => ⟨rfl, (Iso.refl_trans _).symm⟩)
    fun _ => inv_mul_cancel _

end ColouredCobordism.Choice

end FurtherTheory.GraphHQFT

end
