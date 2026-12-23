/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Conjugation
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Tracks

/-!
# The ends of a conjugated graph

The conjugation of a part of a coloured `G`-graph off the boundary keeps its ends.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.conjugateOn`: the identification of an end with a
  coloured surface.
-/

open Set CategoryTheory MonoidalCategory TensorCat TopologicalSpace HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

section Piecewise

variable {P : GGraph X x} {D : Clopens P.space.W} {m : Bool → BasedMap.HomotopyClass X x
  ↥P.graph.supportᶜ (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points))}
  (v : ∀ b, Colouring S φ { P with mapClass := m b }) {b : Bool} {p : P.Point}
  (hp : GGraph.side D p = b)

include hp in
theorem Colouring.piecewise_colour {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) :
    (v b).colour (p := p) γ = (Colouring.piecewise D v).colour (p := p) γ := by
  rw [← hp]
  rfl

include hp in
theorem Colouring.piecewise_iso {r : Fin P.graph.arcs} (β : P.Detour p p)
    (γ γ' : P.Track p (.inl r)) (hγ : β.trans γ = γ') (a : G) (ha) (ha') :
    eqToIso (piecewise_colour v hp γ') ≪≫
        (Colouring.piecewise D v).iso (p := p) (q := p) β γ γ' hγ a ha =
      (v b).iso (p := p) (q := p) β γ γ' hγ a ha' ≪≫
        (S.action.F a).mapIso (eqToIso (piecewise_colour v hp γ)) := by
  subst hp
  exact (Iso.refl_trans _).trans ((pieceIso_rfl v β γ γ' hγ a _).trans
    ((Iso.trans_refl _).symm.trans (congrArg (_ ≪≫ ·) (Functor.mapIso_refl _ _).symm)))

end Piecewise

namespace ColouredSurface.EndIso

variable {M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} (r : M.EndIso P o)

theorem start_mem_boundary {p : M.Point} {q : P.Point} {a : M.marks} {γ : M.Track p a}
    {τ : P.Track q (.inl (r.tip a).1)} (h : MarkedSurface.MapsTrack r.toFun γ τ) :
    (q : P.space.W) ∈ (𝓡∂ (2 + 1)).boundary P.space.W :=
  r.eq_point h ▸ r.mem_boundary _

variable (κ : G) {D : Clopens P.space.W}
  (hD : Disjoint (D : Set P.space.W) ((𝓡∂ (2 + 1)).boundary P.space.W))

include hD in
theorem side_eq_false {q : P.Point} (hq : (q : P.space.W) ∈ (𝓡∂ (2 + 1)).boundary P.space.W) :
    GGraph.side D q = false := by
  classical
  exact decide_eq_false fun h => disjoint_left.1 hD h hq

/-- The colourings on the two parts of a conjugated graph. -/
abbrev pieces (P : ColouredXGraph S φ) : ∀ b, Colouring S φ
    { P.toXGraph with mapClass := bif b then (P.conjugate κ).mapClass else P.mapClass }
  | true => (P.conjugate κ).colouring
  | false => P.colouring

/-- The conjugation of a part off the boundary keeps the ends. -/
def conjugateOn : M.EndIso (P.conjugateOn κ D) o where
  toDiffeomorph := r.toDiffeomorph
  isPreserving := r.isPreserving
  image_basepoints := r.image_basepoints
  mem_marks := r.mem_marks
  tip := r.tip
  apply_mark := r.apply_mark
  direction_eq := r.direction_eq
  sign_eq := r.sign_eq
  mapClass_eq := r.mapClass_eq.imp fun g ⟨h, e⟩ =>
    ⟨⟨piecewiseMap (P.offGraph D) (compMap (conjugationMap φ κ).2.1 h.1) h.1,
      congrArg₂ (piecewiseClass _) (congrArg (compClass _) h.2) h.2⟩, fun m w hw =>
        (e m w hw).trans (if_neg fun h => disjoint_left.1 hD h
          (hw ▸ r.mem_boundary m.1)).symm⟩
  colourIso γ τ h := r.colourIso γ τ h ≪≫ eqToIso
    (Colouring.piecewise_colour (pieces κ P) (b := false)
      (side_eq_false hD (r.start_mem_boundary h)) τ)
  colourIso_comp {p q b} β β' hβ γ γ' τ τ' hγ hτ h h' c hc hc' := by
    have hq := side_eq_false hD (r.start_mem_boundary h)
    have hc₀ := (GGraph.elem_piecewise (m := fun b => bif b then (P.conjugate κ).mapClass
      else P.mapClass) D β').symm.trans hc'
    rw [hq] at hc₀
    calc _ = r.colourIso γ' τ' h' ≪≫ _ := Iso.trans_assoc _ _ _
      _ = _ := congrArg (_ ≪≫ ·)
        (Colouring.piecewise_iso (pieces κ P) (b := false) hq β' τ τ' hτ c hc' hc₀)
      _ = _ := (Iso.trans_assoc _ _ _).symm
      _ = _ := congrArg (· ≪≫ _) (r.colourIso_comp β β' hβ γ γ' τ τ' hγ hτ h h' c hc hc₀)
      _ = _ := Iso.trans_assoc _ _ _
      _ = _ := congrArg (_ ≪≫ ·) (Functor.mapIso_trans _ _ _).symm

theorem carries_conjugateOn : r.Carries (r.conjugateOn κ hD) (.refl M rfl) id
    fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e := by
  refine ⟨fun _ => rfl, ?_⟩
  rintro m b γ p q τ h τ' h' _ ⟨e, rfl⟩
  have key : ∀ (γ' : M.Track m b) (hγ : γ = γ') (h' : MarkedSurface.MapsTrack r.toFun γ' τ'),
      eqToIso (congrArg M.colour hγ) ≪≫ (r.conjugateOn κ hD).colourIso γ' τ' h' =
        r.colourIso γ τ h ≪≫ eqToIso e := by
    rintro _ rfl h'
    obtain rfl := r.eq_point h
    obtain rfl : q = r.point m := r.eq_point h'
    obtain rfl : τ = τ' := (r.mapsTrack_iff.1 h).symm.trans (r.mapsTrack_iff.1 h')
    exact Iso.refl_trans _
  exact key _ (MarkedSurface.IsoOnto.track_refl rfl γ).symm h'

end ColouredSurface.EndIso

end FurtherTheory.GraphHQFT
