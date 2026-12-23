/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Tied.Isomorphism

/-!
# Graphs all of whose coupons carry arcs

If all coupons of a coloured `G`-graph carry arcs, then it is isomorphic with the graph without the
coupons that carry no arcs.

## Main definitions

* `FurtherTheory.GraphHQFT.GGraph.tiedIso`, `FurtherTheory.GraphHQFT.ColouredXGraph.tiedIso`: the
  isomorphisms.

## Main results

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.carries_tiedIso`: the isomorphism keeps
  identifications of ends.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open GGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (T : PointedEilenbergMacLaneOne G X x)

namespace GGraph

variable {P : GGraph X x} (h : ∀ c, ¬P.graph.IsLone c)

include h in
/-- If all coupons have arcs, the reduced graph has the same base points. -/
theorem tiedPoints_eq : P.tiedPoints = P.points :=
  sep_eq_self_iff_mem_true.2 fun p hp => by
    have : P.graph.dropLone.support = P.graph.support := by
      rw [P.graph.support_eq_dropLone]
      simp [h]
    exact this ▸ (P.point_mem p hp).2.2

/-- If all coupons have arcs, the reduced graph is isomorphic with the graph. -/
def tiedIso : (P.tied T).Iso P where
  toDiffeomorph := .refl _ _ _
  isPreserving := (Iso.refl P).isPreserving
  image_boundaryPoints := image_id _
  image_points := (image_id _).trans (tiedPoints_eq h)
  arc := .refl _
  coupon := P.graph.tied.trans (.subtypeUnivEquiv h)
  legs_eq c top := (Iso.refl P).legs_eq (P.graph.tied c) top
  image_face e := by
    rcases e with r | c
    exacts [(Iso.refl P).image_face (.inl r), (Iso.refl P).image_face (.inr (P.graph.tied c))]
  framing_eq e := by
    rcases e with r | c
    exacts [(Iso.refl P).framing_eq (.inl r), (Iso.refl P).framing_eq (.inr (P.graph.tied c))]
  mapClass_eq := by
    obtain ⟨f, hf⟩ := Quotient.exists_rep P.mapClass
    obtain ⟨g, hg⟩ := Quotient.exists_rep (P.tiedClass T)
    have H := P.comap_tiedClass T
    rw [← hf, ← hg] at H
    have hp := tiedPoints_eq h
    refine ⟨⟨g, hg⟩, ⟨⟨g.1.comp P.graph.offTied, fun w hw => g.2 _ (hp ▸ hw)⟩,
      (Quotient.sound ?_).trans hf⟩, fun w w' hw => congrArg g.1 (Subtype.ext hw)⟩
    exact (Quotient.exact H).map fun F => ⟨F.toHomotopy, fun t w hw => F.prop t w (hp ▸ hw)⟩

variable {T} {p q : (P.tied T).Point}

/-- The image of a track is the track off the graph. -/
theorem mapsTrack_tiedIso {e : (P.tied T).graph.Stratum} {γ : (P.tied T).Track p e} :
    (tiedIso T h).MapsTrack γ (Iso.liftStratum γ) := by
  obtain ⟨w, w', α, α', ρ, ρ', hγ, hγ', H⟩ := Iso.mapsTrack_refl (Iso.liftStratum γ)
  rcases e with r | c <;>
  exact ⟨P.graph.offTied w, w', α.map P.graph.offTied.continuous, α',
    ρ.map P.graph.offTied.continuous, ρ',
    (congrArg Path.Homotopic.Quotient.mk (Path.map_trans α ρ _).symm).trans
      (RibbonGraph.liftTied_eq_iff.1 hγ.symm).symm, hγ', H⟩

/-- The image of a detour is the detour off the graph. -/
theorem mapsDetour_tiedIso {β : (P.tied T).Detour p q} :
    (tiedIso T h).MapsDetour β (liftDetour β) := by
  obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective (liftDetour β)
  exact ⟨δ.map P.graph.offTied.continuous, δ, (RibbonGraph.liftTied_eq_iff.1 hδ.symm).symm, hδ,
    fun _ => rfl⟩

end GGraph

/-- A tensor product of signed identities between equal objects. -/
theorem tensorIso_signedIso_eqToIso {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {n : ℕ} (e : Fin n → Bool) {A B : Fin n → C} (h : ∀ i, A i = B i) :
    (tensorIso (𝟭 C) (X := fun i => signed (e i) (B i)) (Y := fun i => signed (e i) (A i)) rfl
      fun i => signedIso (𝟭 C) (eqToIso (h i)).symm rfl).hom =
        eqToHom (congrArg tensorObj (funext fun i => congrArg (signed (e i)) (h i).symm)) := by
  obtain rfl : A = B := funext h
  exact congrArg CategoryTheory.Iso.hom (tensorIso_signedIso_refl e A)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {S : BraidedGCrossed k G C} {T}
  {P : ColouredXGraph S T.fundamentalGroupEquiv} (h : ∀ c, ¬P.graph.IsLone c)

/-- A track and its image have the same colour. -/
theorem colour_eq_of_mapsTrack {p : P.tied.Point} {q : P.Point} {r r' : Fin P.graph.arcs}
    (hr : r' = r) {γ : P.tied.Track p (.inl r)} {γ' : P.Track q (.inl r')}
    (hγ : (tiedIso T h).MapsTrack γ γ') : P.tied.colouring.colour γ = P.colouring.colour γ' := by
  subst hr
  obtain rfl : q = old p := Subtype.ext ((tiedIso T h).eq_of_mapsTrack hγ)
  exact congrArg P.colouring.colour
    ((tiedIso T h).mapsTrack_unique (mapsTrack_tiedIso (e := .inl r') h) hγ)

/-- **If all coupons have arcs**, the reduced coloured graph is isomorphic with the graph. -/
def ColouredXGraph.tiedIso : P.tied.Iso P where
  toGraphIso := GGraph.tiedIso T h
  colourIso hr γ γ' hγ := eqToIso (colour_eq_of_mapsTrack h hr hγ)
  colourIso_detour {p p' q q' r r'} hr β β' hβ γ γ' hγ ρ ρ' hρ hρ' h' b hb hb' := by
    obtain rfl : r' = r := hr
    obtain rfl : q = old p := Subtype.ext ((GGraph.tiedIso T h).eq_of_mapsTrack hγ)
    obtain rfl : q' = old p' := Subtype.ext ((GGraph.tiedIso T h).eq_of_mapsTrack h')
    obtain rfl := (GGraph.tiedIso T h).mapsTrack_unique (mapsTrack_tiedIso (e := .inl r') h) hγ
    obtain rfl := (GGraph.tiedIso T h).mapsTrack_unique (mapsTrack_tiedIso (e := .inl r') h) h'
    obtain rfl : β' = liftDetour β :=
      (((GGraph.tiedIso T h).mapsDetour_iff rfl rfl).1 hβ).trans
        (((GGraph.tiedIso T h).mapsDetour_iff rfl rfl).1 (mapsDetour_tiedIso h)).symm
    exact (CategoryTheory.Iso.refl_trans _).trans ((CategoryTheory.Iso.trans_refl _).symm.trans
      (congrArg _ (Functor.mapIso_refl _ _).symm))
  hom_comp {p q c} γ γ' hγ hl := by
    obtain rfl : q = old p := Subtype.ext ((GGraph.tiedIso T h).eq_of_mapsTrack hγ)
    obtain rfl := (GGraph.tiedIso T h).mapsTrack_unique (mapsTrack_tiedIso (e := .inr c) h) hγ
    intro E
    have hE top : (E top).hom = eqToHom (P.colouring.base_tied γ top).symm :=
      tensorIso_signedIso_eqToIso (fun i => ((P.graph.legs (P.graph.tied c) top).get i).2 != top)
        fun i => colour_eq_of_mapsTrack h rfl (hl top i)
    rw [hE, hE]
    exact (eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)

/-- The isomorphism keeps identifications of ends. -/
theorem ColouredSurface.EndIso.carries_tiedIso {M : ColouredSurface S T.fundamentalGroupEquiv}
    {o : Bool} (r : M.EndIso P o) : r.tied.Carries r (.refl M rfl) (P.tiedIso h).toDiffeomorph
      fun _ _ _ _ τ τ' g => ∃ hr h', g = (P.tiedIso h).colourIso hr τ τ' h' := by
  refine carries_iff.2 ⟨fun _ => rfl, fun {p a} γ hr hγ => ?_⟩
  have key : ∀ {q : P.Point} (τ : P.Track q (.inl (r.tip a).1)) (hτ)
      (e : P.colouring.colour τ = P.colouring.colour (r.track γ)),
      r.colourIso γ (r.track γ) (r.mapsTrack_iff.2 rfl) = r.colourIso γ τ hτ ≪≫ eqToIso e :=
    fun τ hτ e => by
      obtain rfl := r.eq_point hτ
      obtain rfl := r.mapsTrack_iff.1 hτ
      exact (CategoryTheory.Iso.trans_refl _).symm
  exact key _ _ _

end FurtherTheory.GraphHQFT
