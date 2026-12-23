/-
The plugs of the coupons of a ribbon diagram, for letters with the same dualities.
-/
import Canon.Lemmas.Autonomous.ListTensorCongr
import Canon.Lemmas.FurtherNotions.KirbyValue.Redirect
import Canon.Lemmas.RibbonGraph.EvalLaws.RelabelCut

/-!
# Plugs and letters with the same dualities

The morphism that puts the coupons of a ribbon diagram in at the feet of a cut diagram depends on
the signed colours of the ribbons only through their objects and the dualities between these.

## Main definitions

* `FurtherNotions.KirbyValue.IsAlike`: two signed colours have the same objects and dualities.

## Main results

* `FurtherNotions.KirbyValue.plugInsert_redirect_heq`: the morphisms that put in the coupons.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Autonomous
open TangleB.RibbonCat (signedObj)

universe v u

noncomputable section

namespace FurtherNotions.KirbyValue

variable {V : Type u} [Category.{v} V]

/-- Isomorphisms between equal objects are equal if their morphisms are. -/
theorem iso_heq {P P' Q Q' : V} (hP : P = P') (hQ : Q = Q') {i : P ≅ Q} {i' : P' ≅ Q'}
    (h : HEq i.hom i'.hom) : HEq i i' := by
  subst hP hQ
  rw [Iso.ext (eq_of_heq h)]

/-- The morphisms given by two equalities between equal objects are equal. -/
theorem eqToHom_heq {P P' Q Q' : V} (hP : P = P') (hQ : Q = Q') {h : P = Q} {h' : P' = Q'} :
    HEq (eqToHom h) (eqToHom h') := by
  subst hP hQ
  rfl

/-- If two isomorphisms between equal objects have equal morphisms, then their inverses are equal.
-/
theorem inv_heq {P P' Q Q' : V} (hP : P = P') (hQ : Q = Q') {i : P ≅ Q} {i' : P' ≅ Q'}
    (h : HEq i.hom i'.hom) : HEq i.inv i'.inv := by
  subst hP hQ
  rw [Iso.ext (eq_of_heq h)]

variable [MonoidalCategory V]

/-- The comparison of the two tensor products of a list depends only on the objects in the list. -/
theorem tensorListIso_hom_heq {S S' : Type*} {o : S → V} {o' : S' → V} {l : List S} {l' : List S'}
    (h : l.map o = l'.map o') : HEq (tensorListIso o l).hom (tensorListIso o' l').hom := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons y l' => simp at h
  | cons x l ih =>
    cases l' with
    | nil => simp at h
    | cons y l' =>
      simp only [List.map_cons, List.cons.injEq] at h
      have h₁ : listObj o l = listObj o' l' := listObj_eq_of_map_eq h.2
      rw [tensorListIso_cons_hom, tensorListIso_cons_hom]
      refine heq_comp (congrArg₂ (fun a b => tensorList (a :: b)) h.1 h.2) (by rw [h.1, h.2])
        (congrArg₂ _ h.1 h₁) ?_ (whiskerLeft_heq h.1 (congrArg _ h.2) h₁ (ih h.2))
      rw [h.1, h.2]

variable [BraidedCategory V] [RightRigidCategory V]

/-- Two signed colours have the same objects and dualities. -/
structure IsAlike (θ : 𝟭 V ≅ 𝟭 V) (x y : V × Bool) : Prop where
  obj_eq : signedObj x = signedObj y
  flip_eq : signedObj (x.1, !x.2) = signedObj (y.1, !y.2)
  pairing_heq : HEq (letterPairing θ x) (letterPairing θ y)

variable {θ : 𝟭 V ≅ 𝟭 V} {w w' z z' : List (V × Bool)}

/-- Words of signed colours that are alike letter by letter have the same objects. -/
theorem map_signedObj_eq (h : List.Forall₂ (IsAlike θ) w w') :
    w.map signedObj = w'.map signedObj := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, h.obj_eq, ih]

/-- The opposite words of words that are alike have the same objects. -/
theorem map_signedObj_flipWord_eq (h : List.Forall₂ (IsAlike θ) w w') :
    (flipWord w).map signedObj = (flipWord w').map signedObj := by
  induction h with
  | nil => rfl
  | @cons x y w w' h _ ih =>
    change signedObj (x.1, !x.2) :: (flipWord w).map signedObj =
      signedObj (y.1, !y.2) :: (flipWord w').map signedObj
    rw [h.flip_eq, ih]

omit [BraidedCategory V] in
/-- The isomorphism that splits off the last letter of a reversed word depends only on the objects
of the letters. -/
theorem listObjReverseCons_heq {x y : V × Bool} (hx : signedObj x = signedObj y)
    (h : w.map signedObj = w'.map signedObj) :
    HEq (listObjReverseCons x w) (listObjReverseCons y w') := by
  have h₁ : w.reverse.map signedObj = w'.reverse.map signedObj := by
    rw [List.map_reverse, List.map_reverse, h]
  have h₂ : listObj signedObj w.reverse = listObj signedObj w'.reverse := listObj_eq_of_map_eq h₁
  have h₃ : [x].map signedObj = [y].map signedObj := congrArg (fun a => [a]) hx
  have h₄ : listObj signedObj (w.reverse ++ [x]) = listObj signedObj (w'.reverse ++ [y]) :=
    listObj_eq_of_map_eq (by rw [List.map_append, List.map_append, h₁, h₃])
  have h₅ : listObj signedObj (x :: w).reverse = listObj signedObj (y :: w').reverse := by
    rw [List.reverse_cons, List.reverse_cons, h₄]
  have h₆ {P P' : V} (h : P = P') : HEq (ρ_ P).hom (ρ_ P').hom := by
    subst h
    rfl
  exact iso_heq h₅ (congrArg₂ _ h₂ hx) (heq_comp h₅ h₄ (congrArg₂ _ h₂ hx)
    (eqToHom_heq (h := congrArg _ List.reverse_cons) (h' := congrArg _ List.reverse_cons) h₅ h₄)
    (heq_comp h₄ (congrArg₂ _ h₂ (listObj_eq_of_map_eq h₃)) (congrArg₂ _ h₂ hx)
      (appIso_hom_heq h₁ h₃) (whiskerLeft_heq h₂ (listObj_eq_of_map_eq h₃) hx (h₆ hx))))

/-- The pairing of a reversed word with the opposite word is the same for words that are alike. -/
theorem wordPairing_heq (h : List.Forall₂ (IsAlike θ) w w') :
    HEq (wordPairing θ w) (wordPairing θ w') := by
  induction h with
  | nil => rfl
  | @cons x y w w' h hw ih =>
    have key {L L' P P' S S' Q Q' T T' : V} (hL : L = L') (hP : P = P') (hS : S = S') (hQ : Q = Q')
        (hT : T = T') {i : L ≅ P ⊗ S} {i' : L' ≅ P' ⊗ S'} (hi : HEq i i') {a : ExactPairing P Q}
        {a' : ExactPairing P' Q'} (ha : HEq a a') {b : ExactPairing S T} {b' : ExactPairing S' T'}
        (hb : HEq b b') : HEq (exactPairingCongrLeft (X' := P ⊗ S) (Y := T ⊗ Q) i)
          (exactPairingCongrLeft (X' := P' ⊗ S') (Y := T' ⊗ Q') i') := by
      subst hL hP hS hQ hT hi ha hb
      rfl
    have h₁ := map_signedObj_eq hw
    exact key (listObj_eq_of_map_eq (by
      rw [List.map_reverse, List.map_reverse, List.map_cons, List.map_cons, h.obj_eq, h₁]))
      (listObj_eq_of_map_eq (by rw [List.map_reverse, List.map_reverse, h₁])) h.obj_eq
      (listObj_eq_of_map_eq (map_signedObj_flipWord_eq hw)) h.flip_eq
      (listObjReverseCons_heq h.obj_eq h₁) ih h.pairing_heq

/-- The morphism from the unit object that is made from a morphism `g` is the same for words that
are alike. -/
theorem plugOfHom_heq (h : List.Forall₂ (IsAlike θ) w w') (h' : List.Forall₂ (IsAlike θ) z z')
    {P Q P' Q' : V} {g : P ⟶ Q} {g' : P' ⟶ Q'} (hP : P = P') (hQ : Q = Q') (hg : HEq g g')
    (e₀ : tensorList ((flipWord w).map signedObj) = P) (e₁ : Q = tensorList (z.map signedObj))
    (e₀' : tensorList ((flipWord w').map signedObj) = P')
    (e₁' : Q' = tensorList (z'.map signedObj)) :
    HEq (plugOfHom θ w z g e₀ e₁) (plugOfHom θ w' z' g' e₀' e₁') := by
  have h₁ : w.reverse.map signedObj = w'.reverse.map signedObj := by
    rw [List.map_reverse, List.map_reverse, map_signedObj_eq h]
  have h₂ := map_signedObj_eq h'
  have h₃ := map_signedObj_flipWord_eq h
  have hc {L L' R R' : V} (hL : L = L') (hR : R = R') {a : ExactPairing L R}
      {a' : ExactPairing L' R'} (ha : HEq a a') : HEq a.coevaluation' a'.coevaluation' := by
    subst hL hR ha
    rfl
  have h₄ : listObj signedObj (w.reverse ++ z) = listObj signedObj (w'.reverse ++ z') :=
    listObj_eq_of_map_eq (by rw [List.map_append, List.map_append, h₁, h₂])
  refine heq_comp rfl (congrArg₂ _ (listObj_eq_of_map_eq h₁) (listObj_eq_of_map_eq h₃)) h₄
    (hc (listObj_eq_of_map_eq h₁) (listObj_eq_of_map_eq h₃) (wordPairing_heq h)) ?_
  refine heq_comp (congrArg₂ _ (listObj_eq_of_map_eq h₁) (listObj_eq_of_map_eq h₃))
    (congrArg₂ _ (listObj_eq_of_map_eq h₁) (listObj_eq_of_map_eq h₂)) h₄ ?_ (appIso_inv_heq h₁ h₂)
  refine whiskerLeft_heq (listObj_eq_of_map_eq h₁) (listObj_eq_of_map_eq h₃)
    (listObj_eq_of_map_eq h₂) ?_
  refine heq_comp (listObj_eq_of_map_eq h₃) (congrArg _ h₃) (listObj_eq_of_map_eq h₂)
    (inv_heq (congrArg _ h₃) (listObj_eq_of_map_eq h₃) (tensorListIso_hom_heq h₃)) ?_
  refine heq_comp (congrArg _ h₃) hP (listObj_eq_of_map_eq h₂) (eqToHom_heq (congrArg _ h₃) hP) ?_
  refine heq_comp hP hQ (listObj_eq_of_map_eq h₂) hg ?_
  exact heq_comp hQ (congrArg _ h₂) (listObj_eq_of_map_eq h₂) (eqToHom_heq hQ (congrArg _ h₂))
    (tensorListIso_hom_heq h₂)

section Redirect

variable {X : V} {A B A' A'' : Boundary V} {D : Diagram A B} {d : Fin D.graph.ribbons → Bool}
  (hX : Xᘁ = X) (hD : ∀ r, D.colouring.ribbon r = X)
  (hd : ∀ b, D.graph.IsFree b → d b.1 = D.graph.dir b.1) (hα : ∀ b b', IsAlike θ (X, b) (X, b'))

include hα

/-- At the bases of a coupon the words of the diagram with other directions and of the given diagram
are alike. -/
theorem baseWord_redirect (c : Fin D.graph.coupons) (top : Bool) :
    List.Forall₂ (IsAlike θ) ((redirect D d hX hD hd).baseWord c top) (D.baseWord c top) := by
  refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 ?_))
  intro b _
  rw [hD]
  exact hα _ _

/-- The plugs of a coupon in the diagram with other directions and in the given diagram are equal.
-/
theorem plug_redirect_heq (c : Fin D.graph.coupons) :
    HEq ((redirect D d hX hD hd).plug θ c) (D.plug θ c) := by
  have h₁ := (baseColour_eq hX { D.graph with dir := d } hD c false).trans
    (baseColour_eq hX D.graph hD c false).symm
  have h₂ := (baseColour_eq hX { D.graph with dir := d } hD c true).trans
    (baseColour_eq hX D.graph hD c true).symm
  have h₃ : HEq ((redirect D d hX hD hd).colouring.coupon c) (D.colouring.coupon c) :=
    (eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl)
  exact plugOfHom_heq (baseWord_redirect hX hD hd hα c false) (baseWord_redirect hX hD hd hα c true)
    h₁ h₂ h₃ _ _ _ _

/-- The feet of a coupon have the same objects in the diagram with other directions. -/
theorem map_footWord_redirect (c : Fin D.graph.coupons) :
    ((redirect D d hX hD hd).footWord c).map signedObj = (D.footWord c).map signedObj := by
  unfold Diagram.footWord
  rw [List.map_append, List.map_append, List.map_reverse, List.map_reverse,
    map_signedObj_eq (baseWord_redirect hX hD hd hα c false),
    map_signedObj_eq (baseWord_redirect hX hD hd hα c true)]

/-- The feet of a list of coupons have the same objects in the diagram with other directions. -/
theorem map_footWords_redirect (σ : List (Fin D.graph.coupons)) :
    ((redirect D d hX hD hd).footWords σ).map signedObj = (D.footWords σ).map signedObj := by
  induction σ with
  | nil => rfl
  | cons c σ ih =>
    unfold Diagram.footWords
    rw [List.map_append, List.map_append, ih, map_footWord_redirect hX hD hd hα]

/-- The plugs of a list of coupons in the diagram with other directions and in the given diagram are
equal. -/
theorem plugs_redirect_heq (σ : List (Fin D.graph.coupons)) :
    HEq ((redirect D d hX hD hd).plugs ((redirect D d hX hD hd).plug θ) σ)
      (D.plugs (D.plug θ) σ) := by
  induction σ with
  | nil => rfl
  | cons c σ ih =>
    have h₁ := map_footWord_redirect hX hD hd hα c
    have h₂ := map_footWords_redirect hX hD hd hα σ
    have h₃ := listObj_eq_of_map_eq (map_footWords_redirect hX hD hd hα (c :: σ))
    refine heq_comp rfl rfl h₃ HEq.rfl (heq_comp rfl
      (congrArg₂ _ (listObj_eq_of_map_eq h₁) (listObj_eq_of_map_eq h₂)) h₃ ?_
      (appIso_inv_heq h₁ h₂))
    exact tensorHom_heq rfl (listObj_eq_of_map_eq h₁) rfl (listObj_eq_of_map_eq h₂)
      (plug_redirect_heq hX hD hd hα c) ih

/-- The boundaries of both cut diagrams, with the feet of the coupons, have the same objects. -/
theorem map_colWord_redirect {σ : List (Fin D.graph.coupons)}
    (hw : A'.colWord = A.colWord ++ (redirect D d hX hD hd).footWords σ)
    (hw' : A''.colWord = A.colWord ++ D.footWords σ) :
    A'.colWord.map signedObj = A''.colWord.map signedObj := by
  rw [hw, hw', List.map_append, List.map_append, map_footWords_redirect hX hD hd hα σ]

/-- The tensor products of the objects at the boundaries of both cut diagrams are equal. -/
theorem evalObj_redirect {σ : List (Fin D.graph.coupons)}
    (hw : A'.colWord = A.colWord ++ (redirect D d hX hD hd).footWords σ)
    (hw' : A''.colWord = A.colWord ++ D.footWords σ) : A'.evalObj = A''.evalObj := by
  rw [Boundary.evalObj, Boundary.evalObj, A'.map_ptObj_pointList, A''.map_ptObj_pointList,
    map_colWord_redirect hX hD hd hα hw hw']

/-- **The morphisms that put in the coupons** do not see the directions of the ribbons. -/
theorem plugInsert_redirect_heq (σ : List (Fin D.graph.coupons))
    (hw : A'.colWord = A.colWord ++ (redirect D d hX hD hd).footWords σ)
    (hw' : A''.colWord = A.colWord ++ D.footWords σ) :
    HEq ((redirect D d hX hD hd).plugInsert ((redirect D d hX hD hd).plug θ) σ hw)
      (D.plugInsert (D.plug θ) σ hw') := by
  have h₁ := map_footWords_redirect hX hD hd hα σ
  have h₂ := map_colWord_redirect hX hD hd hα hw hw'
  have h₃ : listObj signedObj A'.colWord = listObj signedObj A''.colWord := listObj_eq_of_map_eq h₂
  have h₄ := evalObj_redirect hX hD hd hα hw hw'
  have h₅ := congrArg (listObj signedObj A.colWord ⊗ ·) (listObj_eq_of_map_eq h₁)
  have h₆ : listObj signedObj (A.colWord ++ (redirect D d hX hD hd).footWords σ) =
      listObj signedObj (A.colWord ++ D.footWords σ) :=
    listObj_eq_of_map_eq (by rw [List.map_append, List.map_append, h₁])
  refine heq_comp rfl rfl h₄ HEq.rfl (heq_comp rfl rfl h₄ HEq.rfl (heq_comp rfl h₅ h₄
    (whiskerLeft_heq rfl rfl (listObj_eq_of_map_eq h₁) (plugs_redirect_heq hX hD hd hα σ))
    (heq_comp h₅ h₆ h₄ (appIso_inv_heq rfl h₁) (heq_comp h₆ h₃ h₄ ?_ ?_))))
  · exact eqToHom_heq (h := congrArg _ hw.symm) (h' := congrArg _ hw'.symm) h₆ h₃
  · exact inv_heq h₄ h₃ (heq_comp h₄ (congrArg _ h₂) h₃
      (eqToHom_heq (h := congrArg _ A'.map_ptObj_pointList)
        (h' := congrArg _ A''.map_ptObj_pointList) h₄ (congrArg _ h₂)) (tensorListIso_hom_heq h₂))

end Redirect

end FurtherNotions.KirbyValue

end
