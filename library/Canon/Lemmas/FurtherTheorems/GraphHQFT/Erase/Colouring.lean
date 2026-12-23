/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Refinement
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Comp
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.SameCoupon

/-!
# Colourings and erased coupons

A graph with cut arcs is coloured like a graph that it refines.  When a new coupon is erased, the
strands keep their colours, and the morphism of the new coupon is composed with that of the coupon
next to it.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.IsErasable.colouring`: the colouring of the graph without the
  coupon.
-/

open Set CategoryTheory MonoidalCategory TensorCat FurtherTheory.GraphHQFT RibbonGraphB
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box portPlace)

namespace UprightGraph.Refinement

variable {V W : HQFT.Cobordism.{0} 2} {Γ' : UprightGraph W} {Γ : UprightGraph V} {j : V.W → W.W}
  (F F' : Γ'.Refinement Γ j)

/-- The arc on which an arc runs is determined. -/
theorem arc_unique (r : Γ'.Arc) : F.arc r = F'.arc r := by
  by_contra hr
  have hq : ((1 / 2 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∈ box := by norm_num [box]
  obtain ⟨t, ht, h⟩ := F.arc_eq r _ hq
  obtain ⟨t', ht', h'⟩ := F'.arc_eq r _ hq
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, ((1 / 2 : ℝ), t, (0 : ℝ)) ∈ box := fun t ht => ⟨hq.1, ht, hq.2.2⟩
  exact (Γ.arc_disjoint _ _ hr).ne_of_mem (mem_image_of_mem _ (hm t ht))
    (mem_image_of_mem _ (hm t' ht')) (F.injective (h.symm.trans h'))

variable {X : Type v'} [TopologicalSpace X] {x : X} {g' : C(↥Γ'.supportᶜ, X)}
  {g : C(↥Γ.supportᶜ, X)} (hg : Agree j g' g)

theorem arcClass_unique {r' : Γ'.Arc} {r : Γ.Arc} (hr : F.arc r' = r) (hr' : F'.arc r' = r) :
    F.arcClass hg hr = F'.arcClass hg hr' := by
  subst hr
  exact along_congr (F.eq_height ((F'.front_eq r' 1).trans (by rw [hr']))) rfl _ _

end UprightGraph.Refinement

namespace CutGraph.IsErasable

variable {V W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W} {D : Fin Γ.coupons} {e : Bool}
  (h : Γ.IsErasable D e)

theorem arc_oldStrand (r : h.erase.Strand) : h.refinement.arc (h.oldStrand r) = r :=
  (h.exists_runsOn _).choose_spec.eq (h.runsOn_oldStrand r)

variable {X : Type v'} [TopologicalSpace X] {x : X} {g : C(↥Γ.toUpright.supportᶜ, X)}
  {g₁ : C(↥h.erase.toUpright.supportᶜ, X)} (hg : UprightGraph.Refinement.Agree id g g₁)

section Tracks

variable (ρ : ∀ r, Path.Homotopic.Quotient x (g (Γ.toUpright.front r 1)))
  (τ : ∀ c, Path.Homotopic.Quotient x (g (Γ.toUpright.couponFront c (unitHalf, unitHalf))))

/-- The track of a strand of the graph without the coupon. -/
def track (r : h.erase.Strand) : Path.Homotopic.Quotient x (g₁ (h.erase.toUpright.front r 1)) :=
  (ρ (h.oldStrand r)).trans (h.refinement.arcClass hg (h.arc_oldStrand r))

/-- The track of a coupon of the graph without the coupon `D`. -/
def couponTrack (c : Fin h.erase.coupons) :
    Path.Homotopic.Quotient x (g₁ (h.erase.toUpright.couponFront c (unitHalf, unitHalf))) :=
  (τ (Γ.keep D c).1).trans (h.refinement.couponClass hg c)

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

theorem arcElem_track (r : h.erase.Strand) :
    h.refinement.arcElem hg φ (h.arc_oldStrand r) (ρ (h.oldStrand r)) (h.track hg ρ r) = 1 :=
  quot_self φ _

theorem couponElem_couponTrack (c : Fin h.erase.coupons) :
    h.refinement.couponElem hg φ (c := c) (τ (Γ.keep D c).1) (h.couponTrack hg τ c) = 1 :=
  quot_self φ _

/-- The element of a strand at a coupon. -/
theorem elem_eq (top : Bool) (c : Fin h.erase.coupons) (i : Fin (h.erase.size c)) :
    UprightGraph.elem (Γ := h.erase.toUpright) (top := top) (a := ⟨c, i⟩) φ (h.couponTrack hg τ c)
        (h.track hg ρ (h.erase.legStrand top ⟨c, i⟩)) =
      UprightGraph.elem (Γ := Γ.toUpright) (top := top) (a := ⟨(Γ.keep D c).1, i⟩) φ
        (τ (Γ.keep D c).1) (ρ (Γ.legStrand top ⟨(Γ.keep D c).1, i⟩)) *
          h.refinement.arcElem hg φ (h.refinement.arc_leg top c i) (ρ _) (h.track hg ρ _) :=
  ((h.refinement.elem_mul_arcElem hg φ top c i (τ _) (h.couponTrack hg τ c) (ρ _)
    (h.track hg ρ _)).trans ((congrArg (· * _) (h.couponElem_couponTrack hg τ φ c)).trans
      (one_mul _))).symm

end Tracks

section Coarsen

variable {Δ : UprightGraph V} {j : V.W → W.W} (F : Γ.toUpright.Refinement Δ j)
  (hD : D ∉ range F.coupon) {g₀ : C(↥Δ.supportᶜ, X)} (hg₀ : UprightGraph.Refinement.Agree j g g₀)
  (hg₁ : UprightGraph.Refinement.Agree j g₁ g₀) {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G)

theorem arcElem_mul {r' : Γ.Strand} {r₁ : h.erase.Strand} {r : Δ.Arc}
    (hr : h.refinement.arc r' = r₁) (hr₁ : (h.coarsen F hD).arc r₁ = r) (hr' : F.arc r' = r)
    (ρ' : Path.Homotopic.Quotient x (g (Γ.toUpright.front r' 1)))
    (ρ₁ : Path.Homotopic.Quotient x (g₁ (h.erase.toUpright.front r₁ 1)))
    (ρ : Path.Homotopic.Quotient x (g₀ (Δ.front r 1))) :
    h.refinement.arcElem hg φ hr ρ' ρ₁ * (h.coarsen F hD).arcElem hg₁ φ hr₁ ρ₁ ρ =
      F.arcElem hg₀ φ hr' ρ' ρ :=
  (UprightGraph.Refinement.arcElem_mul hg hg₁ hg₀ φ hr hr₁ ρ' ρ₁ ρ).trans
    (congrArg (between φ ρ' · ρ) (UprightGraph.Refinement.arcClass_unique _ F hg₀ _ hr'))

/-- The elements of the strands are kept. -/
theorem arcElem_oldStrand (ρ : ∀ r, Path.Homotopic.Quotient x (g (Γ.toUpright.front r 1)))
    (r : h.erase.Strand) {r₀ : Δ.Arc} (hr : F.arc (h.oldStrand r) = r₀)
    (ρ₀ : Path.Homotopic.Quotient x (g₀ (Δ.front r₀ 1))) :
    F.arcElem hg₀ φ hr (ρ (h.oldStrand r)) ρ₀ =
      (h.coarsen F hD).arcElem hg₁ φ hr (h.track hg ρ r) ρ₀ :=
  (h.arcElem_mul hg F hD hg₀ hg₁ φ (h.arc_oldStrand r) hr hr _ _ _).symm.trans
    ((congrArg (· * _) (h.arcElem_track hg ρ φ r)).trans (one_mul _))

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {S : BraidedGCrossed k G C} {φ hg₀} {u : Γ.toUpright.Colouring φ g S}
  {u₀ : Δ.Colouring φ g₀ S} (κ : F.ColouringIso hg₀ u u₀)

/-- The colours of the strands of the graph without the coupon. -/
def strandIso (r : h.erase.Strand) : u.colour (h.oldStrand r) ≅ (S.action.F
    ((h.coarsen F hD).arcElem hg₁ φ rfl (h.track hg u.track r) (u₀.track _))).obj
      (u₀.colour ((h.coarsen F hD).arc r)) :=
  κ.iso (h.oldStrand r) ≪≫
    (S.action.congrIso (h.arcElem_oldStrand hg F hD hg₀ hg₁ φ u.track r rfl _)).app _

/-- **The colouring of the graph without the coupon.** -/
def colouring : h.erase.toUpright.Colouring φ g₁ S :=
  (h.coarsen F hD).colouring hg₁ u₀ (h.track hg u.track) (h.couponTrack hg u.couponTrack)
    (h.strandIso hg F hD hg₁ κ)

/-- It is the colouring of the graph that is refined. -/
def colouringIso : (h.coarsen F hD).ColouringIso hg₁ (h.colouring hg F hD hg₁ κ) u₀ :=
  (h.coarsen F hD).colouringIso hg₁ u₀ _ _ _

/-- The labels at a coupon of the graph without the coupon `D`, with the old strands. -/
def label (u : Γ.toUpright.Colouring φ g S) (top : Bool) (a : h.erase.Arc) : G × Γ.Strand :=
  (UprightGraph.elem (Γ := h.erase.toUpright) (top := top) (a := a) φ
    (h.couponTrack hg u.couponTrack a.1) (h.track hg u.track (h.erase.legStrand top a)),
      h.oldStrand (h.erase.legStrand top a))

open UprightGraph.Refinement.ColouringIso in
theorem under_label (top : Bool) (c : Fin h.erase.coupons) (i : Fin (h.erase.size c)) :
    under (h.coarsen F hD) hg₁ (h.colouring hg F hD hg₁ κ) u₀
        ((h.colouring hg F hD hg₁ κ).label top ⟨c, i⟩) =
      under F hg₀ u u₀ (u.label top ⟨(Γ.keep D c).1, i⟩) := by
  refine under_eq (h.arc_oldStrand_legStrand F hD top c i) ?_
  exact (congrArg (· * _) (h.elem_eq hg u.track u.couponTrack φ top c i)).trans
    ((mul_assoc _ _ _).trans (congrArg (_ * ·) (h.arcElem_mul hg F hD hg₀ hg₁ φ _ _ rfl _ _ _)))

open UprightGraph.Refinement.ColouringIso in
theorem under_oldLabel (top : Bool) (a : h.erase.Arc) : under F hg₀ u u₀ (h.label hg u top a) =
    under (h.coarsen F hD) hg₁ (h.colouring hg F hD hg₁ κ) u₀
      ((h.colouring hg F hD hg₁ κ).label top a) :=
  congrArg (fun b : G => ((h.label hg u top a).1 * b, F.arc (h.label hg u top a).2))
    (h.arcElem_oldStrand hg F hD hg₀ hg₁ φ u.track (h.erase.legStrand top a) rfl _)

/-- The isomorphism of the colours of a strand at a coupon. -/
theorem transfer_eq (top : Bool) (c : Fin h.erase.coupons) (i : Fin (h.erase.size c)) :
    κ.transfer (h.colouringIso hg F hD hg₁ κ) (h.under_label hg F hD hg₁ κ top c i) =
      κ.transfer κ ((h.under_oldLabel hg F hD hg₁ κ top ⟨c, i⟩).trans
        (h.under_label hg F hD hg₁ κ top c i)) := by
  have aux : ∀ {a b b' : G} {Y Z : C} (hb : b = b') (f : Y ≅ (S.action.F b).obj Z),
      S.action.compIso (a := a) rfl (Iso.refl _) (f ≪≫ (S.action.congrIso hb).app Z) =
        S.action.compIso rfl (Iso.refl _) f ≪≫
          eqToIso (congrArg (fun b => (S.action.F (a * b)).obj Z) hb) := by
    rintro a b _ Y Z rfl f
    refine (congrArg (S.action.compIso rfl _) (Iso.ext (Category.comp_id _))).trans ?_
    exact (Iso.trans_refl _).symm
  have key : (h.colouringIso hg F hD hg₁ κ).underIso
      ((h.colouring hg F hD hg₁ κ).label top ⟨c, i⟩) = κ.underIso (h.label hg u top ⟨c, i⟩) ≪≫
        eqToIso (congrArg u₀.labelObj (h.under_oldLabel hg F hD hg₁ κ top ⟨c, i⟩)) := aux _ _
  exact (congrArg (· ≪≫ _) key).trans ((Iso.trans_assoc _ _ _).trans (congrArg (_ ≪≫ ·)
    ((Iso.trans_assoc _ _ _).symm.trans (congrArg (· ≪≫ _) (eqToIso_trans _ _)))))

open UprightGraph.Refinement.ColouringIso in
include h hg hD hg₁ κ in
theorem under_old (top : Bool) (c : Fin h.erase.coupons) (i : Fin (h.erase.size c)) :
    under F hg₀ u u₀ (h.label hg u top ⟨c, i⟩) =
      under F hg₀ u u₀ (u.label top ⟨(Γ.keep D c).1, i⟩) :=
  (h.under_oldLabel hg F hD hg₁ κ top ⟨c, i⟩).trans (h.under_label hg F hD hg₁ κ top c i)

/-- **The morphisms of the coupons that are kept.** -/
theorem hom_comp (c : Fin h.erase.coupons) : (h.colouring hg F hD hg₁ κ).hom c ≫
    (tensorIso (𝟭 C) (Y := fun i => u.labelObj (u.label true ⟨(Γ.keep D c).1, i⟩)) rfl fun i =>
      κ.transfer κ (h.under_old hg F hD hg₁ κ true c i)).hom =
    (tensorIso (𝟭 C) (Y := fun i => u.labelObj (u.label false ⟨(Γ.keep D c).1, i⟩)) rfl fun i =>
      κ.transfer κ (h.under_old hg F hD hg₁ κ false c i)).hom ≫ u.hom (Γ.keep D c).1 := by
  have key := κ.hom_comp_baseIso (h.colouringIso hg F hD hg₁ κ) (c₁ := c) (c := (Γ.keep D c).1) rfl
    (fun top i => h.under_label hg F hD hg₁ κ top c i) ?_
  · have e := fun top => congrArg (tensorIso (𝟭 C)
      (Y := fun i => u.labelObj (u.label top ⟨(Γ.keep D c).1, i⟩)) rfl)
        (funext (h.transfer_eq hg F hD hg₁ κ top c))
    exact (congrArg (fun f => _ ≫ f.hom) (e true)).symm.trans
      (key.trans (congrArg (fun f => f.hom ≫ _) (e false)))
  by_cases hc : c ∈ range fun c => (Γ.keep D).symm ⟨F.coupon c, fun hc => hD ⟨c, hc⟩⟩
  · obtain ⟨c₀, rfl⟩ := hc
    exact .inl ⟨c₀, rfl, (congrArg Subtype.val ((Γ.keep D).apply_symm_apply
      ⟨F.coupon c₀, fun hc => hD ⟨c₀, hc⟩⟩)).symm⟩
  · exact .inr ⟨hc, h.keep_notMem F hD hc⟩

end Coarsen

end CutGraph.IsErasable

end FurtherTheorems.GraphHQFT

end
