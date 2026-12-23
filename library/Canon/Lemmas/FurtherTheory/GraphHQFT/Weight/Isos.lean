/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ImageTrack
import Canon.Lemmas.FurtherTheory.GraphHQFT.Weight

/-!
# A weight that sees the colours of coupons

A coupon without arcs is coloured by an endomorphism of the unit, which may be an isomorphism.

## Main definitions

* `FurtherTheory.GraphHQFT.Weight.isos`: the weight that is `0` for the coupons without arcs whose
  colour is no isomorphism, and `1` for all others.
-/

open Set CategoryTheory MonoidalCategory TensorCat

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C]

/-- Morphisms that correspond along isomorphisms are isomorphisms together. -/
theorem isIso_iff_of_comp_eq {A A' B B' : C} {f : A ⟶ B} {f' : A' ⟶ B'} (e : A ≅ A') (e' : B ≅ B')
    (h : f ≫ e'.hom = e.hom ≫ f') : IsIso f ↔ IsIso f' := by
  rw [← isIso_comp_right_iff f e'.hom, h, isIso_comp_left_iff]

variable [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G}

/-- The functors by which a group acts reflect isomorphisms. -/
theorem isIso_iff_of_comp_action {A A' B B' : C} {f : A ⟶ B} {f' : A' ⟶ B'} {a : G}
    (e : A ≅ (S.action.F a).obj A') (e' : B ≅ (S.action.F a).obj B')
    (h : f ≫ e'.hom = e.hom ≫ (S.action.F a).map f') : IsIso f ↔ IsIso f' :=
  (isIso_iff_of_comp_eq e e' h).trans
    ⟨fun _ => isIso_of_reflects_iso f' (S.action.F a), fun _ => inferInstance⟩

variable [RightRigidCategory C]

/-- If a coupon is coloured by an isomorphism along one track, then along all. -/
theorem Colouring.isIso_hom_iff {P : GGraph X x} (u : Colouring S φ P) {p q : P.Point}
    {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)) (γ' : P.Track q (.inr c)) :
    IsIso (u.hom γ) ↔ IsIso (u.hom γ') := by
  refine isIso_iff_of_comp_action _ _ (u.hom_natural (γ.trans γ'.symm) γ' γ ?_ _ rfl)
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

/-- The coupon `c` has arcs or an isomorphism as its colour. -/
def ColouredXGraph.IsSound (P : ColouredXGraph S φ) (c : Fin P.graph.coupons) : Prop :=
  (∀ top, P.graph.legs c top = []) → ∀ (p : P.Point) (γ : P.Track p (.inr c)),
    IsIso (P.colouring.hom γ)

/-- Coupons without arcs whose colours correspond along some tracks. -/
theorem ColouredXGraph.isSound_congr {P Q : ColouredXGraph S φ} {c : Fin P.graph.coupons}
    {c' : Fin Q.graph.coupons} (hl : ∀ top, Q.graph.legs c' top = [] ↔ P.graph.legs c top = [])
    (h : (∀ top, P.graph.legs c top = []) → ∃ (p : P.Point) (q : Q.Point) (γ : P.Track p (.inr c))
      (γ' : Q.Track q (.inr c')), IsIso (Q.colouring.hom γ') ↔ IsIso (P.colouring.hom γ)) :
    Q.IsSound c' ↔ P.IsSound c := by
  refine imp_congr_ctx (forall_congr' hl) fun hc => ?_
  obtain ⟨p, q, γ, γ', h⟩ := h hc
  exact ⟨fun H _ δ => (P.colouring.isIso_hom_iff γ δ).1 (h.1 (H _ γ')),
    fun H _ δ => (Q.colouring.isIso_hom_iff γ' δ).1 (h.2 (H _ γ))⟩

/-- A map into a larger graph keeps the value of the map to `X` at the parallel copy of a coupon. -/
theorem GGraph.IsPart.copy_eq {P Q : GGraph X x} {g : P.mapClass.Rep} {h : Q.mapClass.Rep}
    {j : P.space.W → Q.space.W} {arc : Fin P.graph.arcs → Fin Q.graph.arcs}
    {coupon : Fin P.graph.coupons → Fin Q.graph.coupons} (F : IsPart g h j arc coupon)
    (c : Fin P.graph.coupons) :
    g.1.1 (P.graph.copy (.inr c)) = h.1.1 (Q.graph.copy (.inr (coupon c))) :=
  (F.2.2.2 _ _ (F.2.1 c ⟨RibbonGraph.centre.2.1, RibbonGraph.centre.2.2, by norm_num⟩)).symm

open Classical in
variable (S φ) in
/-- The number `1` for the coupons that have arcs or an isomorphism as their colour, and `0` for the
others. -/
def Weight.isos : Weight S φ where
  toFun P c := if P.IsSound c then 1 else 0
  map_iso {P Q} f c := by
    refine if_congr (ColouredXGraph.isSound_congr (fun top => by simp [f.legs_eq]) fun hc => ?_)
      rfl rfl
    obtain ⟨p, ⟨γ⟩⟩ := P.exists_track (.inr c)
    have hp : f.toDiffeomorph p.1 ∈ boundaryPoints Q.space ∪ Q.points := by
      rw [← f.image_boundaryPoints, ← f.image_points, ← image_union]
      exact mem_image_of_mem _ p.2
    obtain ⟨γ', h⟩ := f.exists_mapsTrack (q := ⟨f.mapCompl p.1, hp⟩) rfl γ
    have hc' : ∀ top, Q.graph.legs (f.coupon c) top = [] := fun top => by simp [f.legs_eq, hc]
    refine ⟨p, _, γ, γ', isIso_iff_of_comp_eq _ _ (f.hom_comp γ γ' h fun top i => ?_).symm⟩
    exact absurd i.2 (by simp [hc'])
  map_stabilise P Γ J h c := by
    cases c with
    | none => exact if_pos fun hc => absurd ((J.legs_false).symm.trans (hc false)) (by simp)
    | some c =>
      refine if_congr (ColouredXGraph.isSound_congr (fun top => by
        rw [J.legs_eq, List.map_eq_nil_iff]; rfl) fun _ => ?_) rfl rfl
      obtain ⟨p, ⟨γ⟩⟩ := (P.stabilise J h).exists_track (.inr (J.coupon (some c)))
      refine ⟨GGraph.oldPoint J h p, p, GGraph.couponTrack J h γ, γ, ?_⟩
      refine (congrArg IsIso (P.colouring.stabiliseHom_some J h γ)).to_iff.trans ?_
      rw [isIso_comp_left_iff, isIso_comp_right_iff]
  map_conjugateOn P κ D c := by
    refine if_congr (ColouredXGraph.isSound_congr (fun _ => .rfl) fun _ => ?_) rfl rfl
    obtain ⟨p, ⟨γ⟩⟩ := P.exists_track (.inr c)
    refine ⟨p, p, γ, γ, ?_⟩
    let a := (conjugationMap φ κ).2
    have h : IsIso ((P.colouring.conjugate a).hom (p := p) γ) ↔ IsIso (P.colouring.hom γ) := by
      refine isIso_iff_of_comp_action (P.colouring.conjugateBase a γ false)
        (P.colouring.conjugateBase a γ true) ?_
      simp [Colouring.conjugate]
    have key : ∀ {m : Bool → HQFT.BasedMap.HomotopyClass X x ↥P.graph.supportᶜ
        (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points))}
        (v : ∀ b, Colouring S φ { P.toXGraph with mapClass := m b }),
        (∀ b, IsIso ((v b).hom (p := p) γ) ↔ IsIso (P.colouring.hom γ)) →
          (IsIso ((Colouring.piecewise D v).hom (p := p) γ) ↔ IsIso (P.colouring.hom γ)) :=
      fun _ H => H (GGraph.side D p)
    refine key (m := fun b => bif b then (P.toXGraph.conjugate a).mapClass else P.mapClass)
      (fun
        | true => P.colouring.conjugate a
        | false => P.colouring) fun b => ?_
    cases b
    exacts [.rfl, h]
  map_part {P Q _ _} F c := by
    refine if_congr (ColouredXGraph.isSound_congr (fun top => by simp [F.isPart.legs_eq])
      fun _ => ?_) rfl rfl
    obtain ⟨p, ⟨γ⟩⟩ := P.exists_track (.inr c)
    obtain ⟨q, ⟨γ'⟩⟩ := Q.exists_track (.inr (F.coupon c))
    exact ⟨p, q, γ, γ', isIso_iff_of_comp_action _ _ (F.hom_eq γ' γ _ ⟨F.isPart.copy_eq c, rfl⟩)⟩
  map_gluing h a := if_pos fun hc =>
    absurd ((h.junction a).legs_bottom.symm.trans (hc false)) (by simp)

end FurtherTheory.GraphHQFT

end
