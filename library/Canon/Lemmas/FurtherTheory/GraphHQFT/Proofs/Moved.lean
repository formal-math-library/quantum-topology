/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.Regroup.Moved
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.Twins
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Sphere.BandValue
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.PushBack
import Canon.Lemmas.FurtherTheory.GraphHQFT.Regauge
import Canon.Lemmas.TensorCat.CategoryGroupAction

/-!
# Colourings read along other tracks

Two colourings of one graph with one map are the same up to the choice of the tracks if their
tracks differ by elements of the group, the colours are moved by these elements and the morphisms
of the coupons correspond.  A surgery presentation for one colouring gives one for the other, on
the same drawing and with the same value.

## Main definitions

* `FurtherTheory.GraphHQFT.IsMoved`: a colouring is another one read along other tracks.

## Main results

* `FurtherTheory.GraphHQFT.IsMoved.presentation`, `value_presentation`: the surgery presentations
  are those of the given colouring, with the same value.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.SurgeryHQFT HQFT
open FieldTheoryResults FieldTheoryResults.SurgeryHQFT ShortProofs.SurgeryHQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {W : HQFT.Cobordism.{0} 2} {Γ : SurgeryHQFT.RibbonGraph W} {g : C(↥Γ.supportᶜ, X)}

/-- The colouring `u'` is the colouring `u` **read along other tracks**: the tracks of the arcs
differ by the elements `b`, those of the coupons by `ξ`, the colours are the old ones moved by `b`,
up to the isomorphisms `κ`, and the morphisms of the coupons are the old ones moved by `ξ`. -/
structure IsMoved (u u' : SurgeryHQFT.Colouring S φ Γ g) (b : Γ.Arc → G) (ξ : Fin Γ.coupons → G)
    (κ : ∀ a, u'.colour a ≅ (S.action.F (b a)).obj (u.colour a)) : Prop where
  arc_eq : ∀ a, φ (FundamentalGroup.Concat.mk ((u'.arcTrack a).trans (u.arcTrack a).symm)) = b a
  coupon_eq : ∀ c,
    φ (FundamentalGroup.Concat.mk ((u'.couponTrack c).trans (u.couponTrack c).symm)) = ξ c
  hom_eq : ∀ c, ∃ (hin : u'.inputs c = ((u.inputs c).map (moveLabel (ξ c))).map (gaugeLabel b))
    (hout : u'.outputs c = ((u.outputs c).map (moveLabel (ξ c))).map (gaugeLabel b)),
    u'.hom c ≫ (gaugeRowIsoOf S κ hout).hom =
      (gaugeRowIsoOf S κ hin).hom ≫ movedHom S u.colour (ξ c) (u.hom c)

section Rows

variable {ι : Type} {b : ι → G} {V V' : ι → C} (κ : ∀ a, V' a ≅ (S.action.F (b a)).obj (V a))

/-- Morphisms of rows that correspond still do so when they are moved. -/
theorem movedHom_gaugeRowIsoOf (s : G) {r t r' t' : List (G × ι)} (hr : r' = r.map (gaugeLabel b))
    (ht : t' = t.map (gaugeLabel b))
    (hr₂ : r'.map (moveLabel s) = (r.map (moveLabel s)).map (gaugeLabel b))
    (ht₂ : t'.map (moveLabel s) = (t.map (moveLabel s)).map (gaugeLabel b))
    (f : rowObj S V r ⟶ rowObj S V t) (f' : rowObj S V' r' ⟶ rowObj S V' t')
    (h : f' ≫ (gaugeRowIsoOf S κ ht).hom = (gaugeRowIsoOf S κ hr).hom ≫ f) :
    movedHom S V' s f' ≫ (gaugeRowIsoOf S κ ht₂).hom =
      (gaugeRowIsoOf S κ hr₂).hom ≫ movedHom S V s f := by
  subst hr ht
  have hg : ∀ (q : List (G × ι))
      (hq : (q.map (gaugeLabel b)).map (moveLabel s) = (q.map (moveLabel s)).map (gaugeLabel b)),
      (gaugeRowIsoOf S κ hq).hom ≫ (rowMoveIso S V s q).hom =
        (rowMoveIso S V' s (q.map (gaugeLabel b))).hom ≫
          (S.action.F s).map (gaugeRowIsoOf S κ (r' := q.map (gaugeLabel b)) rfl).hom :=
    fun q hq => by
      have h := rowMoveIso_gauge S κ s q
      simpa [gaugeRowIsoOf] using h
  have ht' : (rowMoveIso S V' s (t.map (gaugeLabel b))).inv ≫ (gaugeRowIsoOf S κ ht₂).hom =
      (S.action.F s).map (gaugeRowIsoOf S κ (r' := t.map (gaugeLabel b)) rfl).hom ≫
        (rowMoveIso S V s t).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact hg t ht₂
  simp only [movedHom, Category.assoc]
  rw [ht', ← Functor.map_comp_assoc, h, Functor.map_comp_assoc, reassoc_of% hg r hr₂]

/-- Renamed rows of moved labels are moved rows. -/
theorem map_gaugeLabel_rename {ι' : Type} (e : ι' → ι) (r : List (G × ι')) :
    (r.map (gaugeLabel fun a => b (e a))).map (Prod.map id e) =
      (r.map (Prod.map id e)).map (gaugeLabel b) := by
  simp [Function.comp_def, gaugeLabel]

/-- The objects of renamed rows of moved labels. -/
theorem gaugeRowIso_rename {ι' : Type} (e : ι' → ι) : ∀ r : List (G × ι'),
    eqToHom (congrArg (rowObj S V') (map_gaugeLabel_rename e r)) ≫
        (gaugeRowIso S κ (r.map (Prod.map id e))).hom ≫ eqToHom (rowObj_map S V e r) =
      eqToHom (rowObj_map S V' e (r.map (gaugeLabel fun a => b (e a)))) ≫
        (gaugeRowIso S (fun a => κ (e a)) r).hom
  | [] => (Category.id_comp _).trans ((Category.id_comp _).trans (Category.id_comp _).symm)
  | a :: r => by
    have ih := gaugeRowIso_rename e r
    have key : ∀ {A A' R R' T T' U : C} (m : A ⟶ A') (f : R' ⟶ T) (f' : U ⟶ T') (h : R = R')
        (h' : T = T') (h'' : R = U) (k : A ⊗ R = A ⊗ R') (k' : A' ⊗ T = A' ⊗ T')
        (k'' : A ⊗ R = A ⊗ U), eqToHom h ≫ f ≫ eqToHom h' = eqToHom h'' ≫ f' →
        eqToHom k ≫ (m ⊗ₘ f) ≫ eqToHom k' = eqToHom k'' ≫ (m ⊗ₘ f') := by
      rintro A A' R _ T _ _ m f f' rfl rfl rfl k k' k'' h
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
      rw [h]
    exact key _ _ _ (congrArg (rowObj S V') (map_gaugeLabel_rename e r)) (rowObj_map S V e r)
      (rowObj_map S V' e (r.map (gaugeLabel fun a => b (e a)))) _ _ _ ih

/-- The comparisons of renamed rows. -/
theorem heq_gaugeRowIsoOf_rename {ι' : Type} (e : ι' → ι) {R R' : List (G × ι)}
    {r r' : List (G × ι')} (hR' : R' = r'.map (Prod.map id e)) (hR : R = r.map (Prod.map id e))
    (h : R' = R.map (gaugeLabel b)) (h' : r' = r.map (gaugeLabel fun a => b (e a))) :
    HEq (gaugeRowIsoOf S κ h).hom (gaugeRowIsoOf S (fun a => κ (e a)) h').hom := by
  subst hR' hR h'
  have key := gaugeRowIso_rename κ e r
  have hX : HEq (gaugeRowIsoOf S κ h).hom
      (eqToHom (congrArg (rowObj S V') (map_gaugeLabel_rename e r)) ≫
        (gaugeRowIso S κ (r.map (Prod.map id e))).hom ≫ eqToHom (rowObj_map S V e r)) := by
    simp [gaugeRowIsoOf]
  refine hX.trans ((heq_of_eq key).trans ?_)
  simp [gaugeRowIsoOf]

/-- Moving twice is moving by the product, along the comparisons of the rows. -/
theorem movedHom_gaugeRowIsoOf_mul {s m t : G} (hs : s * m = t) {r q r' q' : List (G × ι)}
    (hr : r' = (r.map (moveLabel m)).map (gaugeLabel b))
    (hq : q' = (q.map (moveLabel m)).map (gaugeLabel b))
    (hr₂ : r'.map (moveLabel s) = (r.map (moveLabel t)).map (gaugeLabel b))
    (hq₂ : q'.map (moveLabel s) = (q.map (moveLabel t)).map (gaugeLabel b))
    (f : rowObj S V r ⟶ rowObj S V q) (f' : rowObj S V' r' ⟶ rowObj S V' q')
    (h : f' ≫ (gaugeRowIsoOf S κ hq).hom = (gaugeRowIsoOf S κ hr).hom ≫ movedHom S V m f) :
    movedHom S V' s f' ≫ (gaugeRowIsoOf S κ hq₂).hom =
      (gaugeRowIsoOf S κ hr₂).hom ≫ movedHom S V t f := by
  subst hs
  have hm : ∀ l : List (G × ι),
      (l.map (moveLabel m)).map (moveLabel s) = l.map (moveLabel (s * m)) :=
    FieldTheoryResults.CouponWeights.map_moveLabel_map_moveLabel s m
  have h₁ := movedHom_gaugeRowIsoOf κ s hr hq (by rw [hr₂, hm]) (by rw [hq₂, hm]) _ f' h
  have h₂ : movedHom S V s (movedHom S V m f) = _ :=
    FieldTheoryResults.CouponWeights.rowMoveIso_map_mul S V s m f
  have hg : ∀ {l l₂ l' : List (G × ι)} (e : l = l₂) (h : l' = l.map (gaugeLabel b))
      (h₂ : l' = l₂.map (gaugeLabel b)),
      (gaugeRowIsoOf S κ h).hom ≫ eqToHom (congrArg (rowObj S V) e) =
        (gaugeRowIsoOf S κ h₂).hom := by
    rintro l _ l' rfl h _
    simp
  rw [h₂] at h₁
  rw [← hg (hm q) (by rw [hq₂, hm]) hq₂, reassoc_of% h₁, ← hg (hm r) (by rw [hr₂, hm]) hr₂]
  simp [movedHom]

end Rows

section Classes

variable [PathConnectedSpace X] {u u' : SurgeryHQFT.Colouring S φ Γ g} {b : Γ.Arc → G}
  {ξ : Fin Γ.coupons → G}
  (hb : ∀ a, φ (FundamentalGroup.Concat.mk ((u'.arcTrack a).trans (u.arcTrack a).symm)) = b a)
  (hξ : ∀ c,
    φ (FundamentalGroup.Concat.mk ((u'.couponTrack c).trans (u.couponTrack c).symm)) = ξ c)

include hb in
/-- The degrees along the other tracks. -/
theorem degree_of_tracks (a : Γ.Arc) : u'.degree a = b a * u.degree a * (b a)⁻¹ := by
  obtain ⟨γ, hγ⟩ := exists_tethers (x := x)
  rw [← trackDegree_colouring u' γ hγ, ← trackDegree_colouring u γ hγ, trackDegree_eq g _ γ hγ,
    trackDegree_eq g _ γ hγ, ← hb, pathClass_of_loop φ γ hγ, pathClass_trans, pathClass_symm]
  group

include hb hξ in
/-- The labels of the inputs along the other tracks. -/
theorem inputs_of_tracks (c : Fin Γ.coupons) :
    u'.inputs c = ((u.inputs c).map (moveLabel (ξ c))).map (gaugeLabel b) := by
  obtain ⟨γ, hγ⟩ := exists_tethers (x := x)
  rw [SurgeryHQFT.Colouring.inputs, SurgeryHQFT.Colouring.inputs, List.map_ofFn, List.map_ofFn]
  refine congrArg List.ofFn (funext fun i => Prod.ext ?_ rfl)
  show u'.inElem c i = ξ c * u.inElem c i * (b ⟨c, i⟩)⁻¹
  rw [← trackIn_colouring u' γ hγ, ← trackIn_colouring u γ hγ, trackIn_eq g _ _ γ hγ,
    trackIn_eq g _ _ γ hγ, ← hb, ← hξ, pathClass_of_loop φ γ hγ, pathClass_of_loop φ γ hγ,
    pathClass_trans, pathClass_trans, pathClass_symm, pathClass_symm]
  group

include hb hξ in
/-- The labels of the outputs along the other tracks. -/
theorem outputs_of_tracks (c : Fin Γ.coupons) :
    u'.outputs c = ((u.outputs c).map (moveLabel (ξ c))).map (gaugeLabel b) := by
  obtain ⟨γ, hγ⟩ := exists_tethers (x := x)
  rw [SurgeryHQFT.Colouring.outputs, SurgeryHQFT.Colouring.outputs, List.map_ofFn, List.map_ofFn]
  refine congrArg List.ofFn (funext fun j => Prod.ext ?_ rfl)
  show u'.outElem c j = ξ c * u.outElem c j * (b (Γ.perm.symm ⟨c, j⟩))⁻¹
  rw [← trackOut_colouring u' γ hγ, ← trackOut_colouring u γ hγ, trackOut_eq g _ _ γ hγ c j rfl,
    trackOut_eq g _ _ γ hγ c j rfl, ← hb, ← hξ, pathClass_of_loop φ γ hγ,
    pathClass_of_loop φ γ hγ, pathClass_trans, pathClass_trans, pathClass_symm, pathClass_symm]
  group

end Classes

/-- The slots of the coupons do not depend on the colouring. -/
theorem firstSlot_withColouring (P : Filling S φ) (u : SurgeryHQFT.Colouring S φ P.graph P.map)
    {α : Type*} :
    ∀ (L : List (Fin P.graph.coupons ⊕ α)) (c : Fin P.graph.coupons),
      (withColouring P u).firstSlot L c = P.firstSlot L c
  | [], _ => rfl
  | .inl c' :: r, c =>
    congrArg (fun t => if c' = c then 0 else P.graph.size c' + t) (firstSlot_withColouring P u r c)
  | .inr _ :: r, c => congrArg (1 + ·) (firstSlot_withColouring P u r c)

namespace IsMoved

variable [PathConnectedSpace X] {P : Filling S φ} {u : SurgeryHQFT.Colouring S φ P.graph P.map}
  {b : P.graph.Arc → G} {ξ : Fin P.graph.coupons → G}
  {κ : ∀ a, u.colour a ≅ (S.action.F (b a)).obj (P.colouring.colour a)}
  (h : IsMoved P.colouring u b ξ κ) {l : ℕ}

/-- The moving elements in a drawing: those of the arcs, and one on the link. -/
def drawnMove (b : P.graph.Arc → G) (l : ℕ) : P.graph.Arc ⊕ Fin l → G :=
  Sum.elim b fun _ => 1

include h in
/-- The drawn inputs along the other tracks. -/
theorem drawnInputs_eq (s : Fin P.graph.coupons → G) (c : Fin P.graph.coupons) :
    ((withColouring P u).drawnInputs (l := l) c).map (moveLabel (s c * (ξ c)⁻¹)) =
      ((P.drawnInputs c).map (moveLabel (s c))).map (gaugeLabel (drawnMove b l)) := by
  show ((u.inputs c).map _).map _ = _
  rw [inputs_of_tracks h.arc_eq h.coupon_eq]
  simp [Filling.drawnInputs, Function.comp_def, moveLabel, gaugeLabel, drawnMove, mul_assoc]

include h in
/-- The drawn outputs along the other tracks. -/
theorem drawnOutputs_eq (s : Fin P.graph.coupons → G) (c : Fin P.graph.coupons) :
    ((withColouring P u).drawnOutputs (l := l) c).map (moveLabel (s c * (ξ c)⁻¹)) =
      ((P.drawnOutputs c).map (moveLabel (s c))).map (gaugeLabel (drawnMove b l)) := by
  show ((u.outputs c).map _).map _ = _
  rw [outputs_of_tracks h.arc_eq h.coupon_eq]
  simp [Filling.drawnOutputs, Function.comp_def, moveLabel, gaugeLabel, drawnMove, mul_assoc]

include h in
/-- The degrees in a drawing along the other tracks. -/
theorem drawnDegree_eq (d : Fin l → G) (a : P.graph.Arc ⊕ Fin l) :
    Sum.elim u.degree d a =
      drawnMove b l a * Sum.elim P.colouring.degree d a * (drawnMove b l a)⁻¹ := by
  rcases a with a | c
  · exact degree_of_tracks h.arc_eq a
  · simp [drawnMove]

variable (Q : SurgeryHQFT.SurgeryPresentation P)

/-- **The presentation along the other tracks**, on the same drawing. -/
def presentation : SurgeryHQFT.SurgeryPresentation (withColouring P u) where
  slots := Q.slots
  components := Q.components
  word := Q.word
  segments := Q.segments.map (Sum.map id (gaugeLabel (drawnMove b Q.components)))
  segments_perm := by
    have hs : (Q.segments.map (Sum.map id (gaugeLabel (drawnMove b Q.components)))).filterMap
        Sum.getLeft? = Q.segments.filterMap Sum.getLeft? := by
      rw [List.filterMap_map]
      congr 1
      funext a
      cases a <;> rfl
    exact hs ▸ Q.segments_perm
  shift c := Q.shift c * (ξ c)⁻¹
  linkDegree := Q.linkDegree
  length_eq := by
    rw [layerTop_gauge (h.drawnInputs_eq Q.shift), List.length_map, Q.length_eq]
  row_eq := wordRow_layer_gauge (h.drawnDegree_eq Q.linkDegree) (h.drawnInputs_eq Q.shift)
    (h.drawnOutputs_eq Q.shift) Q.row_eq
  slot := Q.slot
  slot_eq a := by rw [firstSlot_withColouring, firstSlot_map_passing, Q.slot_eq]
  turns := Q.turns
  turns_pos := Q.turns_pos
  turns_end := Q.turns_end
  turns_between := Q.turns_between
  componentSlot := Q.componentSlot
  componentSlot_label c := by
    obtain ⟨t, ht⟩ := Q.componentSlot_label c
    exact ⟨t * 1⁻¹, by rw [layerTop_gauge (h.drawnInputs_eq Q.shift), List.getElem?_map, ht]; rfl⟩
  componentSlot_unique := Q.componentSlot_unique
  cover := Q.cover
  link := Q.link
  link_eq := Q.link_eq
  tube := Q.tube
  framing_eq := Q.framing_eq
  surgery := Q.surgery
  isSurgeryMap := Q.isSurgeryMap
  coupon_eq c q hq := by
    rw [firstSlot_withColouring, firstSlot_map_passing]; exact Q.coupon_eq c q hq
  arc_eq := Q.arc_eq
  viewed := Q.viewed
  homotopy := Q.homotopy
  viewed_high := Q.viewed_high
  meridian i := by
    obtain ⟨p, a, ha, hp, e⟩ := Q.meridian i
    exact ⟨p, gaugeLabel (drawnMove b Q.components) a,
      by rw [layerTop_gauge (h.drawnInputs_eq Q.shift), List.getElem?_map, ha]; rfl, hp,
      e.trans (strandDegree_gaugeLabel (h.drawnDegree_eq Q.linkDegree) a).symm⟩
  shift_eq c := by
    obtain ⟨p, hp, e⟩ := Q.shift_eq c
    refine ⟨p, by simpa only [firstSlot_withColouring, firstSlot_map_passing] using hp, ?_⟩
    obtain ⟨γ, hγ⟩ := exists_tethers (x := x)
    rw [← e, ← h.coupon_eq]
    simp only [pathClass_of_loop φ γ hγ, pathClass_trans, pathClass_symm]
    group

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- The colours of a drawing along the other tracks. -/
def drawnIso (N : G → ℕ) (R : ∀ a, Fin (N a) → C) (l : ∀ c, Fin (N (Q.linkDegree c))) :
    ∀ a, (h.presentation Q).drawnColour N R l a ≅
      (S.action.F (drawnMove b Q.components a)).obj (Q.drawnColour N R l a)
  | .inl a => κ a
  | .inr _ => (S.action.unitIso.app _).symm

/-- **The presentation along the other tracks has the same value.** -/
theorem value_presentation (D : k) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
    (hR : ∀ a i, S.grading.component a (R a i)) :
    (h.presentation Q).value D N R hR = Q.value D N R hR := by
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun l _ => congrArg (_ * ·) ?_)
  refine couponBraidTrace_gauge S (h.drawnIso Q N R l) (h.drawnDegree_eq Q.linkDegree) _ _
    (h.drawnInputs_eq Q.shift) (h.drawnOutputs_eq Q.shift) _ _ (fun c => ?_) _ _ _ _
  obtain ⟨hin, hout, hc⟩ := h.hom_eq c
  have hl : ∀ r : List (G × P.graph.Arc), ((r.map (moveLabel (ξ c))).map (gaugeLabel b)).map
      (moveLabel (Q.shift c * (ξ c)⁻¹)) = (r.map (moveLabel (Q.shift c))).map (gaugeLabel b) :=
    fun r => by simp [Function.comp_def, moveLabel, gaugeLabel, mul_assoc]
  have base := movedHom_gaugeRowIsoOf_mul κ (inv_mul_cancel_right (Q.shift c) (ξ c)) hin hout
    (by rw [hin, hl]) (by rw [hout, hl]) _ _ hc
  have hmap : ∀ (s : G) (r : List (G × P.graph.Arc)),
      (r.map (Prod.map id (Sum.inl : _ → _ ⊕ Fin Q.components))).map (moveLabel s) =
        (r.map (moveLabel s)).map (Prod.map id Sum.inl) := fun s r => by
    simp [Function.comp_def, moveLabel]
  have key : ∀ {A A' B B' E E' F F' : C} (_ : A = A') (_ : B = B') (_ : E = E') (_ : F = F')
      {p : A ⟶ B} {p' : A' ⟶ B'} {q : B ⟶ F} {q' : B' ⟶ F'} {r : A ⟶ E} {r' : A' ⟶ E'}
      {t : E ⟶ F} {t' : E' ⟶ F'}, HEq p p' → HEq q q' → HEq r r' → HEq t t' →
      p' ≫ q' = r' ≫ t' → p ≫ q = r ≫ t := by
    rintro A _ B _ E _ F _ rfl rfl rfl rfl p p' q q' r r' t t' hp hq hr ht h
    rw [eq_of_heq hp, eq_of_heq hq, eq_of_heq hr, eq_of_heq ht, h]
  have hobj : ∀ (V : P.graph.Arc ⊕ Fin Q.components → C) (s : G) (r : List (G × P.graph.Arc)),
      rowObj S V ((r.map (Prod.map id Sum.inl)).map (moveLabel s)) =
        rowObj S (fun a => V (.inl a)) (r.map (moveLabel s)) := fun V s r =>
    (congrArg (rowObj S V) (hmap s r)).trans (rowObj_map S V Sum.inl _)
  have hconj : ∀ {A B A' B' : C} (h : A = A') (h' : B' = B) (f : A' ⟶ B'),
      HEq (eqToHom h ≫ f ≫ eqToHom h') f := by
    rintro A B _ _ rfl rfl f
    simp
  refine key (hobj _ _ _) (hobj _ _ _) (hobj _ _ _) (hobj _ _ _) ?_ ?_ ?_ ?_ base
  · refine heq_movedMap S _ Sum.inl (fun _ => rfl) _ (u.inputs c) (u.outputs c) rfl rfl _ _ ?_
    exact hconj _ _ _
  · exact heq_gaugeRowIsoOf_rename (h.drawnIso Q N R l) Sum.inl (hmap _ _) (hmap _ _) _ _
  · exact heq_gaugeRowIsoOf_rename (h.drawnIso Q N R l) Sum.inl (hmap _ _) (hmap _ _) _ _
  · refine heq_movedMap S _ Sum.inl (fun _ => rfl) _ (P.colouring.inputs c) (P.colouring.outputs c)
      rfl rfl _ _ ?_
    exact hconj _ _ _

end IsMoved

end FurtherTheory.GraphHQFT

end
