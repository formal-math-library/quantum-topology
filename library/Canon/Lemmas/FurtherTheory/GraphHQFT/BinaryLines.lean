/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing
import Canon.FurtherTheory.GraphHQFT.SurgeryPresentation
import Canon.Lemmas.FurtherTheory.GraphHQFT.Complement
import Canon.Lemmas.FurtherTheory.GraphHQFT.Lines
import Canon.Lemmas.FurtherTheory.GraphHQFT.UprightLabels

/-!
# Lines over the field with two elements

Over a field with one unit all isomorphisms of lines have the scalar `1`.  So a coupon of a
`G`-graph that is coloured by the lines of a group has the same scalar along all tracks.  The
product of these scalars is multiplicative, and every drawing of the graph has this value.

## Main definitions

* `FurtherTheory.GraphHQFT.couponScalar`: the scalar of a coupon.
* `FurtherTheory.GraphHQFT.couponProduct`: the product of these scalars.

## Main results

* `FurtherTheory.GraphHQFT.couponProduct_union`: the product is multiplicative.
* `FurtherTheory.GraphHQFT.endScalar_graphValue_eq_couponProduct`: it is the value of a drawing.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT

universe w w' v'

noncomputable section

namespace FurtherTheory.GraphHQFT

attribute [local instance] linesPivotal

variable {k : Type w} [Field k] {G : Type w'} [Group G]

section Braid

variable {ι : Type} {d : ι → G} {V : ι → PointedSkel k G}
  (hV : ∀ i, (conjLines k G).grading.component (d i) (V i))

/-- Crossings of lines have the scalar `1`. -/
theorem crossHom_val : ∀ (i : ℕ) (e : Bool) (r : List (G × ι)),
    (crossHom (conjLines k G) d V hV i e r).1 = 1
  | 0, true, [] | 0, true, [_] | 0, false, [] | 0, false, [_] | _ + 1, _, [] => rfl
  | 0, true, a :: b :: r => by
    change (1 : k) * (1 * 1 * 1) = 1
    simp
  | 0, false, a :: b :: r => by
    have h : (crossHom (conjLines k G) d V hV 0 false (a :: b :: r)).1 = 1 * (_ * 1 * 1 * 1) := rfl
    rw [h, PointedSkel.eqToHom_val]
    simp
  | i + 1, e, _ :: r => crossHom_val i e r

/-- Braids of lines have the scalar `1`. -/
theorem wordHom_val {n : ℕ} : ∀ (w : List (Fin (n - 1) × Bool)) (r : List (G × ι)),
    (wordHom (conjLines k G) d V hV w r).1 = 1
  | [], _ => rfl
  | _ :: w, r => (congrArg₂ (· * ·) (wordHom_val w r) (crossHom_val hV _ _ _)).trans (one_mul 1)

end Braid

/-- A product over the boxes of a page that has each of them once. -/
theorem prod_map_page {α κ : Type*} [Fintype κ] {page : List (κ ⊕ α)}
    (h : (page.filterMap Sum.getLeft?).Nodup) (h' : ∀ c, .inl c ∈ page) (f : κ → k) :
    (page.map (Sum.elim f fun _ => 1)).prod = ∏ c, f c := by
  classical
  have e : ∀ p : List (κ ⊕ α), (p.map (Sum.elim f fun _ => 1)).prod =
      ((p.filterMap Sum.getLeft?).map f).prod := fun p => by
    induction p with
    | nil => rfl
    | cons a p ih => cases a <;> simp [ih, List.filterMap_cons]
  rw [e, ← List.prod_toFinset f h]
  exact Finset.prod_congr (Finset.eq_univ_of_forall fun c => by
    rw [List.mem_toFinset, List.mem_filterMap]
    exact ⟨_, h' c, rfl⟩) fun _ _ => rfl

variable [Subsingleton kˣ]

omit [Group G] in
/-- Over a field with one unit an isomorphism of lines has the scalar `1`. -/
theorem val_eq_one_of_isIso {Y Z : PointedSkel k G} (f : Y ⟶ Z) [IsIso f] : f.1 = 1 := by
  have h : f.1 * (inv f).1 = 1 := congrArg Subtype.val (IsIso.hom_inv_id f)
  have h' : (inv f).1 * f.1 = 1 := congrArg Subtype.val (IsIso.inv_hom_id f)
  exact congrArg Units.val (Subsingleton.elim (⟨f.1, (inv f).1, h, h'⟩ : kˣ) 1)

section Page

variable {ι : Type} {d : ι → G} {V : ι → PointedSkel k G} {κ : Type*}
  {inputs outputs : κ → List (G × ι)}
  (f : ∀ c, rowObj (conjLines k G) V (inputs c) ⟶ rowObj (conjLines k G) V (outputs c))

/-- The scalar of a page is the product of those of its boxes. -/
theorem pageHom_val : ∀ page, (pageHom f page).1 =
    (page.map (Sum.elim (fun c => (f c).1) fun _ => 1)).prod
  | [] => rfl
  | .inl c :: r => by
    have h : (pageHom f (.inl c :: r)).1 = _ * ((f c).1 * (pageHom f r).1 * _) := rfl
    rw [h, val_eq_one_of_isIso (Iso.hom _), val_eq_one_of_isIso (Iso.inv _), pageHom_val r]
    simp
  | .inr a :: r => by
    have h : (pageHom f (.inr a :: r)).1 = (pageHom f r).1 := rfl
    rw [h, pageHom_val r]
    simp

/-- The scalar of a braid with boxes is the product of those of its boxes. -/
theorem couponBraidHom_val (hV : ∀ i, (conjLines k G).grading.component (d i) (V i)) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (page) (label : Fin n → G × ι) (h h') :
    (couponBraidHom hV f w page label h h').1 =
      (page.map (Sum.elim (fun c => (f c).1) fun _ => 1)).prod := by
  have e : (couponBraidHom hV f w page label h h').1 = _ * ((pageHom f page).1 * (_ * _)) := rfl
  rw [e, PointedSkel.eqToHom_val, PointedSkel.eqToHom_val, wordHom_val, pageHom_val]
  simp

end Page

variable {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}
  {P Q : ColouredXGraph (conjLines k G) φ}

/-- The scalar of a coupon along one track that reaches it. If `k` has one unit, it is the same
along all tracks (`val_hom_eq`); over another field it depends on the track. -/
def couponScalar (P : ColouredXGraph (conjLines k G) φ) (c : Fin P.graph.coupons) : k :=
  (P.colouring.hom (P.exists_track (.inr c)).choose_spec.some).1

/-- The colours of a coupon along all tracks have its scalar. -/
theorem val_hom_eq {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)) :
    (P.colouring.hom γ).1 = couponScalar P c := by
  have h := congrArg Subtype.val (P.colouring.hom_natural
    (γ.trans (P.exists_track (.inr c)).choose_spec.some.symm) _ γ
    (by rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]) _ rfl)
  rwa [PointedSkel.comp_val, PointedSkel.comp_val, val_eq_one_of_isIso (Iso.hom _),
    val_eq_one_of_isIso (Iso.hom _), mul_one, one_mul] at h

/-- The coupons of a part keep their scalars. -/
theorem couponScalar_coupon {h : Q.mapClass.Rep} {j : P.space.W → Q.space.W} (F : P.Part Q h j)
    (c : Fin P.graph.coupons) : couponScalar Q (F.coupon c) = couponScalar P c := by
  have h := congrArg Subtype.val (F.hom_eq (Q.exists_track (.inr (F.coupon c))).choose_spec.some
    (P.exists_track (.inr c)).choose_spec.some _ ⟨(F.isPart.2.2.2 _ _ (F.isPart.2.1 c
      ⟨RibbonGraph.centre.2.1, RibbonGraph.centre.2.2, by norm_num⟩)).symm, rfl⟩)
  rwa [PointedSkel.comp_val, PointedSkel.comp_val, val_eq_one_of_isIso (Iso.hom _),
    val_eq_one_of_isIso (Iso.hom _), mul_one, one_mul] at h

/-- The product of the scalars of the coupons. -/
def couponProduct (P : ColouredXGraph (conjLines k G) φ) : k :=
  ∏ c, couponScalar P c

variable {L L' L'' M M' M'' : ColouredSurface (conjLines k G) φ}

/-- A cobordism without graph that is glued on does not change the product. -/
theorem couponProduct_eq_of_composite {W : XCobordism.{0} X x 2} {M N : XManifold.{0} X x 2} {f e}
    {P : ColouredCobordism L (.ofXManifold _ φ M)} {Q : ColouredCobordism L (.ofXManifold _ φ N)}
    (h : P.Composite (.ofXCobordism (conjLines k G) φ W f e) Q) :
    couponProduct Q.toColouredXGraph = couponProduct P.toColouredXGraph := by
  have : IsEmpty (ColouredSurface.ofXManifold (conjLines k G) φ M).marks := ⟨fun a => a.2⟩
  have : Fintype (ColouredSurface.ofXManifold (conjLines k G) φ M).marks := .ofIsEmpty
  have : IsEmpty (Fin (ColouredCobordism.ofXCobordism (conjLines k G) φ W f e).graph.coupons) :=
    inferInstanceAs (IsEmpty (Fin 0))
  refine (h.bijective_coupon.prod_comp (couponScalar _)).symm.trans ?_
  simp [couponScalar_coupon h.part₀, couponProduct]

/-- The product of a disjoint union is the product of both. -/
theorem couponProduct_union {D₀ : L.DisjointUnion L' L''} {D₁ : M.DisjointUnion M' M''}
    {P : ColouredCobordism L M} {P' : ColouredCobordism L' M'} {Q : ColouredCobordism L'' M''}
    (h : ColouredCobordism.DisjointUnion D₀ D₁ P P' Q) : couponProduct Q.toColouredXGraph =
      couponProduct P.toColouredXGraph * couponProduct P'.toColouredXGraph := by
  refine (h.bijective_coupon.prod_comp (couponScalar _)).symm.trans ?_
  simp [couponScalar_coupon h.part₀, couponScalar_coupon h.part₁, couponProduct]

/-- **The value of a drawing** of an upright graph is the product of the scalars of its coupons. -/
theorem endScalar_graphValue_eq_couponProduct (hP : P.graph.IsUpright)
    {Q : SurgeryPresentation P.toXGraph} (D : Q.Drawing φ) (V : Fin Q.components → PointedSkel k G)
    (hS : (conjLines k G).IsGRibbon) (hV) :
    endScalar k (Q.graphValue D V hS hV) = couponProduct P := by
  have := hP.isEmpty_turn
  have : Fintype P.graph.Turn := .ofIsEmpty
  refine (scalarTrace_line _).trans ((couponBraidHom_val _ _ _ _ _ _ _).trans ?_)
  rw [prod_map_page D.nodup_page D.mem_page, Fintype.prod_sum_type, Fintype.prod_sum_type,
    Finset.univ_eq_empty (α := P.graph.Turn), Finset.prod_empty, mul_one]
  have h : ∀ i, (D.boxHom V (.inr i)).1 = 1 := fun _ => rfl
  simp only [h, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr rfl fun c _ => ?_
  have h : (D.boxHom V (.inl (.inl c))).1 = _ * ((P.colouring.hom (D.tracks (.inr c)).2).1 * _) :=
    rfl
  rw [h, val_eq_one_of_isIso (Iso.hom _), val_eq_one_of_isIso (Iso.inv _), one_mul, mul_one,
    val_hom_eq]

end FurtherTheory.GraphHQFT

end
