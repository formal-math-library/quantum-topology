/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Weight.Isos
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Tied.CouponScalar

/-!
# The scalars of the coupons without arcs

A coupon without arcs is coloured by an endomorphism of the unit object.  A function on these
endomorphisms that is invariant under the action of the group gives a weight of coloured graphs.

## Main definitions

* `FurtherTheory.GraphHQFT.Weight.lone`: this weight.
-/

open Set CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

section Unit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism between products of no objects as an endomorphism of the unit object. -/
def unitHom {m n : ℕ} {A : Fin m → C} {B : Fin n → C} (hm : m = 0) (hn : n = 0)
    (f : tensorObj A ⟶ tensorObj B) : 𝟙_ C ⟶ 𝟙_ C :=
  eqToHom (tensorObj_eq_unit hm A).symm ≫ f ≫ eqToHom (tensorObj_eq_unit hn B)

theorem unitHom_eqToHom {m n m' n' : ℕ} {A : Fin m → C} {B : Fin n → C} {A' : Fin m' → C}
    {B' : Fin n' → C} (hm : m = 0) (hn : n = 0) (hm' : m' = 0) (hn' : n' = 0)
    (hA : tensorObj A = tensorObj A') (hB : tensorObj B' = tensorObj B)
    (f : tensorObj A' ⟶ tensorObj B') :
    unitHom hm hn (eqToHom hA ≫ f ≫ eqToHom hB) = unitHom hm' hn' f := by
  simp [unitHom]

/-- Morphisms between products of no objects that correspond along a functor. -/
theorem unitHom_eq (F : C ⥤ C) [F.Monoidal] {m n m' n' : ℕ} {A : Fin m → C} {B : Fin n → C}
    {A' : Fin m' → C} {B' : Fin n' → C} (hm : m = 0) (hn : n = 0) (hm' : m' = 0) (hn' : n' = 0)
    {f : tensorObj A ⟶ tensorObj B} {f' : tensorObj A' ⟶ tensorObj B'} (h : m = m') (h' : n = n')
    {e : ∀ i, A i ≅ F.obj (A' (i.cast h))} {e' : ∀ i, B i ≅ F.obj (B' (i.cast h'))}
    (H : f ≫ (tensorIso F h' e').hom = (tensorIso F h e).hom ≫ F.map f') :
    unitHom hm hn f = ε F ≫ F.map (unitHom hm' hn' f') ≫ η F := by
  subst hm hn hm' hn'
  have key : ∀ f f' : 𝟙_ C ⟶ 𝟙_ C, f ≫ ε F = ε F ≫ F.map f' →
      𝟙 _ ≫ f ≫ 𝟙 _ = ε F ≫ F.map (𝟙 _ ≫ f' ≫ 𝟙 _) ≫ η F := fun f f' h => by
    rw [Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id, ← reassoc_of% h,
      Functor.Monoidal.ε_η, Category.comp_id]
  exact key f f' H

end Unit

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The colour of a coupon without arcs, as an endomorphism of the unit object. -/
def Colouring.loneHom {P : GGraph X x} (u : Colouring S φ P) {p : P.Point} {c : Fin P.graph.coupons}
    (γ : P.Track p (.inr c)) (hc : P.graph.IsLone c) : 𝟙_ C ⟶ 𝟙_ C :=
  unitHom (congrArg List.length (hc false)) (congrArg List.length (hc true)) (u.hom γ)

variable {t : (𝟙_ C ⟶ 𝟙_ C) → k}

/-- An invariant function has the same value along all tracks. -/
theorem Colouring.apply_loneHom
    (ht : ∀ a f, t (ε (S.action.F a) ≫ (S.action.F a).map f ≫ η _) = t f) {P : GGraph X x}
    (u : Colouring S φ P) {p q : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c))
    (γ' : P.Track q (.inr c)) (hc : P.graph.IsLone c) :
    t (u.loneHom γ hc) = t (u.loneHom γ' hc) := by
  have h : (γ.trans γ'.symm).trans γ' = γ := by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  exact (congrArg t (unitHom_eq _ _ _ _ _ rfl rfl (u.hom_natural (γ.trans γ'.symm) γ' γ h _ rfl)
    )).trans (ht _ _)

open Classical in
variable (t) in
/-- The value of a function at the colour of a coupon without arcs, and `1` for other coupons. -/
def ColouredXGraph.loneValue (P : ColouredXGraph S φ) (c : Fin P.graph.coupons) : k :=
  if hc : P.graph.IsLone c then
    t (P.colouring.loneHom (P.exists_track (.inr c)).choose_spec.some hc) else 1

section Congr

variable (ht : ∀ a f, t (ε (S.action.F a) ≫ (S.action.F a).map f ≫ η _) = t f)

include ht

/-- The value along any track. -/
theorem ColouredXGraph.loneValue_eq {P : ColouredXGraph S φ} {c : Fin P.graph.coupons}
    (hc : P.graph.IsLone c) {p : P.Point} (γ : P.Track p (.inr c)) :
    P.loneValue t c = t (P.colouring.loneHom γ hc) :=
  (dif_pos hc).trans (P.colouring.apply_loneHom ht _ γ hc)

/-- Coupons whose colours correspond along some tracks. -/
theorem ColouredXGraph.loneValue_congr {P Q : ColouredXGraph S φ} {c : Fin P.graph.coupons}
    {c' : Fin Q.graph.coupons} (hl : Q.graph.IsLone c' ↔ P.graph.IsLone c)
    (h : ∀ (hc : P.graph.IsLone c) (hc' : Q.graph.IsLone c'), ∃ (p : P.Point) (q : Q.Point)
      (γ : P.Track p (.inr c)) (γ' : Q.Track q (.inr c')),
        t (Q.colouring.loneHom γ' hc') = t (P.colouring.loneHom γ hc)) :
    Q.loneValue t c' = P.loneValue t c := by
  by_cases hc : P.graph.IsLone c
  · obtain ⟨p, q, γ, γ', h⟩ := h hc (hl.2 hc)
    rw [loneValue_eq ht hc γ, loneValue_eq ht (hl.2 hc) γ', h]
  · rw [loneValue, loneValue, dif_neg hc, dif_neg (mt hl.1 hc)]

end Congr

variable (φ) in
/-- **The weight of the coupons without arcs** given by a function on the endomorphisms of the unit
object that is invariant under the action of the group. -/
def Weight.lone (ht : ∀ a f, t (ε (S.action.F a) ≫ (S.action.F a).map f ≫ η _) = t f) :
    Weight S φ where
  toFun P := P.loneValue t
  map_iso {P Q} f c := by
    refine ColouredXGraph.loneValue_congr ht (by simp [RibbonGraph.IsLone, f.legs_eq])
      fun hc hc' => ?_
    obtain ⟨p, ⟨γ⟩⟩ := P.exists_track (.inr c)
    have hp : f.toDiffeomorph p.1 ∈ boundaryPoints Q.space ∪ Q.points := by
      rw [← f.image_boundaryPoints, ← f.image_points, ← image_union]
      exact mem_image_of_mem _ p.2
    obtain ⟨γ', h⟩ := f.exists_mapsTrack (q := ⟨f.mapCompl p.1, hp⟩) rfl γ
    refine ⟨p, _, γ, γ', ?_⟩
    have H := f.hom_comp γ γ' h fun top i => absurd i.2 (by simp [hc' top])
    refine congrArg t ((unitHom_eq (𝟭 C) (congrArg List.length (hc' false))
      (congrArg List.length (hc' true)) (congrArg List.length (hc false))
      (congrArg List.length (hc true)) _ _ H.symm).trans ?_)
    exact (Category.id_comp _).trans (Category.comp_id _)
  map_stabilise P Γ J h c := by
    cases c with
    | none => exact dif_neg fun hc => absurd ((J.legs_false).symm.trans (hc false)) (by simp)
    | some c =>
      refine ColouredXGraph.loneValue_congr ht (forall_congr' fun top => by
        rw [J.legs_eq, List.map_eq_nil_iff]; rfl) fun hc hc' => ?_
      obtain ⟨p, ⟨γ⟩⟩ := (P.stabilise J h).exists_track (.inr (J.coupon (some c)))
      refine ⟨GGraph.oldPoint J h p, p, GGraph.couponTrack J h γ, γ, congrArg t ?_⟩
      exact (congrArg (unitHom _ _) (P.colouring.stabiliseHom_some J h γ)).trans
        (unitHom_eqToHom _ _ _ _ _ _ _)
  map_conjugateOn P κ D c := by
    refine ColouredXGraph.loneValue_congr ht .rfl fun hc _ => ?_
    obtain ⟨p, ⟨γ⟩⟩ := P.exists_track (.inr c)
    refine ⟨p, p, γ, γ, ?_⟩
    let a := (conjugationMap φ κ).2
    have h : t ((P.colouring.conjugate a).loneHom (p := p) γ hc) =
        t (P.colouring.loneHom (p := p) γ hc) := by
      have H : (P.colouring.conjugate a).hom (p := p) γ ≫ (P.colouring.conjugateBase a γ true).hom =
          (P.colouring.conjugateBase a γ false).hom ≫
            (S.action.F _).map (P.colouring.hom γ) := by
        simp [Colouring.conjugate]
      exact (congrArg t (unitHom_eq _ _ _ _ _ rfl rfl H)).trans (ht _ _)
    have key : ∀ {m : Bool → HQFT.BasedMap.HomotopyClass X x ↥P.graph.supportᶜ
        (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points))}
        (v : ∀ b, Colouring S φ { P.toXGraph with mapClass := m b }),
        (∀ b, t ((v b).loneHom (p := p) γ hc) = t (P.colouring.loneHom γ hc)) →
          t ((Colouring.piecewise D v).loneHom (p := p) γ hc) = t (P.colouring.loneHom γ hc) :=
      fun _ H => H (GGraph.side D p)
    refine key (m := fun b => bif b then (P.toXGraph.conjugate a).mapClass else P.mapClass)
      (fun
        | true => P.colouring.conjugate a
        | false => P.colouring) fun b => ?_
    cases b
    exacts [rfl, h]
  map_part {P Q _ _} F c := by
    refine ColouredXGraph.loneValue_congr ht (by simp [RibbonGraph.IsLone, F.isPart.legs_eq])
      fun hc hc' => ?_
    obtain ⟨p, ⟨γ⟩⟩ := P.exists_track (.inr c)
    obtain ⟨q, ⟨γ'⟩⟩ := Q.exists_track (.inr (F.coupon c))
    exact ⟨p, q, γ, γ', (congrArg t (unitHom_eq _ _ _ _ _ _ _
      (F.hom_eq γ' γ _ ⟨F.isPart.copy_eq c, rfl⟩))).trans (ht _ _)⟩
  map_gluing h a := dif_neg fun hc =>
    absurd ((h.junction a).legs_bottom.symm.trans (hc false)) (by simp)

section Centre

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [RightRigidCategory D] [PivotalCategoryB D]
  [IsAdditiveSpherical k D] {γ : Grading G D} (S : BraidedGCrossed k G γ.GCentre)

/-- The scalar of an endomorphism of the unit object of the centre. -/
def unitScalar (γ : Grading G D) (f : 𝟙_ γ.GCentre ⟶ 𝟙_ γ.GCentre) : k :=
  StateSum.sphericalTrace k (𝟙_ D) (ε (Grading.GCentre.forget γ) ≫
    (Grading.GCentre.forget γ).map f ≫ η (Grading.GCentre.forget γ))

/-- The action of the group keeps the endomorphisms of the unit object. -/
theorem map_unit_eq (a : G) (f : 𝟙_ γ.GCentre ⟶ 𝟙_ γ.GCentre) :
    ε (S.action.F a) ≫ (S.action.F a).map f ≫ η (S.action.F a) = f := by
  obtain ⟨c, hc⟩ := (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := D)).2 f.f
  obtain rfl : c • 𝟙 (𝟙_ γ.GCentre) = f := RelativeCenter.Hom.ext hc
  rw [S.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Functor.Monoidal.ε_η]

/-- **The weight of the coupons without arcs** in the centre: the scalars of their colours. -/
def Weight.scalar [RightRigidCategory γ.GCentre] (φ : FundamentalGroup.Concat X x ≃* G) :
    Weight S φ :=
  .lone φ (t := unitScalar γ) fun a f => congrArg (unitScalar γ) (map_unit_eq S a f)

/-- The weight of a coloured graph is the product of the scalars of its coupons without arcs, along
any tracks. -/
theorem Weight.total_scalar [RightRigidCategory γ.GCentre] {φ : FundamentalGroup.Concat X x ≃* G}
    (P : ColouredXGraph S φ) {p : Fin P.graph.coupons → P.Point} (τ : ∀ c, P.Track (p c) (.inr c)) :
    (Weight.scalar S φ).total P = ∏ᶠ c : {c // P.graph.IsLone c},
      unitScalar γ (P.colouring.loneHom (τ c) c.2) := by
  classical
  have h₁ (c : {c // ¬P.graph.IsLone c}) : P.loneValue (unitScalar γ) c = 1 := dif_neg c.2
  refine (Fintype.prod_subtype_mul_prod_subtype P.graph.IsLone
    (P.loneValue (unitScalar γ))).symm.trans ?_
  rw [Fintype.prod_congr _ _ h₁, Finset.prod_const_one, mul_one, finprod_eq_prod_of_fintype]
  exact Fintype.prod_congr _ _ fun c => ColouredXGraph.loneValue_eq (fun a f =>
    congrArg (unitScalar γ) (map_unit_eq S a f)) c.2 (τ c)

end Centre

end FurtherTheory.GraphHQFT

end
