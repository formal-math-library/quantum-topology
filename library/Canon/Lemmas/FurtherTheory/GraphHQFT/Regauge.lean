/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.FieldTheoryResults.SurgeryHQFT.CouponBraid

/-!
# Closed braids with coupons and moved colours

The colour of a label may be moved by a group element if the elements in front of the label are
divided by it: the strands keep their degrees and their objects, up to the isomorphisms of the
action.  So the invariant of a closed braid with coupons stays the same.

## Main definitions

* `FurtherTheory.GraphHQFT.gaugeLabel`, `gaugeIso`, `gaugeRowIso`: moved labels, their objects and
  the objects of rows.

## Main results

* `FurtherTheory.GraphHQFT.couponBraidTrace_gauge`: the invariant for moved colours.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT
open FieldTheoryResults.SurgeryHQFT
open CategoryTheory.PivotalCategoryB (scalarTrace scalarTrace_comp_comm)

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {G : Type w'} [Group G] {ι : Type} (b : ι → G)

/-- The label whose colour is moved by the element `b` of its name. -/
def gaugeLabel (s : G × ι) : G × ι :=
  (s.1 * (b s.2)⁻¹, s.2)

variable {d d' : ι → G} {b}

/-- Moved labels have the same degrees. -/
theorem strandDegree_gaugeLabel (hd : ∀ a, d' a = b a * d a * (b a)⁻¹) (s : G × ι) :
    strandDegree d' (gaugeLabel b s) = strandDegree d s := by
  simp [strandDegree, gaugeLabel, hd, mul_assoc]

/-- A crossing of moved labels. -/
theorem crossRow_gauge (hd : ∀ a, d' a = b a * d a * (b a)⁻¹) : ∀ (i : ℕ) (e : Bool)
    (r : List (G × ι)),
    crossRow d' i e (r.map (gaugeLabel b)) = (crossRow d i e r).map (gaugeLabel b)
  | 0, true, [] => rfl
  | 0, false, [] => rfl
  | 0, true, [_] => rfl
  | 0, false, [_] => rfl
  | 0, true, a :: c :: r => by
    simp only [List.map_cons, crossRow, strandDegree_gaugeLabel hd]
    simp [gaugeLabel, mul_assoc]
  | 0, false, a :: c :: r => by
    simp only [List.map_cons, crossRow, strandDegree_gaugeLabel hd]
    simp [gaugeLabel, mul_assoc]
  | _ + 1, _, [] => rfl
  | i + 1, e, a :: r => congrArg (_ :: ·) (crossRow_gauge hd i e r)

/-- A braid word on moved labels. -/
theorem wordRow_gauge (hd : ∀ a, d' a = b a * d a * (b a)⁻¹) {n : ℕ} :
    ∀ (w : List (Fin (n - 1) × Bool)) (r : List (G × ι)),
      wordRow d' w (r.map (gaugeLabel b)) = (wordRow d w r).map (gaugeLabel b)
  | [], _ => rfl
  | a :: w, r => by rw [wordRow, wordRow_gauge hd w, crossRow_gauge hd, wordRow]

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (S : BraidedGCrossed k G C)

/-- The object moved by `g` after `c` is the one moved by their product. -/
def gaugeIso {g c t : G} (h : g * c = t) {X Y : C} (κ : Y ≅ (S.action.F c).obj X) :
    (S.action.F g).obj Y ≅ (S.action.F t).obj X :=
  (S.action.F g).mapIso κ ≪≫ (S.action.γ g c).app X ≪≫
    eqToIso (congrArg (fun m => (S.action.F m).obj X) h)

/-- Moving further. -/
theorem map_gaugeIso (l : G) {g c t : G} (h : g * c = t) {m : G} (hm : m * c = l * t)
    (hl : l * g = m) {X Y : C} (κ : Y ≅ (S.action.F c).obj X) :
    (S.action.F l).map (gaugeIso S h κ).hom ≫ (S.action.γ l t).hom.app X =
      (S.action.γ l g).hom.app Y ≫ eqToHom (congrArg (fun m => (S.action.F m).obj Y) hl) ≫
        (gaugeIso S hm κ).hom := by
  subst h hl
  have hγ := (S.action.γ l g).hom.naturality κ.hom
  have ha := S.action.assoc l g c X
  simp only [gaugeIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, eqToIso.hom, eqToHom_refl,
    Category.comp_id, Category.id_comp, Functor.map_comp, Category.assoc]
  rw [← reassoc_of% hγ, reassoc_of% ha]
  simp

/-- The crossed braiding is natural in both arguments at once. -/
theorem tensor_braiding (g : G) {X X' Y Y' : C} (hX : S.grading.component g X)
    (hX' : S.grading.component g X') (x : X ⟶ X') (y : Y ⟶ Y') :
    (x ⊗ₘ y) ≫ (S.braiding g X' hX' Y').hom =
      (S.braiding g X hX Y).hom ≫ ((S.action.F g).map y ⊗ₘ x) := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc,
    S.braiding_naturality_left g hX hX' x Y', ← Category.assoc, S.braiding_naturality_right,
    Category.assoc, ← MonoidalCategory.tensorHom_def]

/-- The crossed braiding of moved objects. -/
theorem braiding_gaugeIso {g g' l l' c m m' : G} (e : g' = g) (hl : l' * c = l)
    (hm' : g' * l' = m') (hm : m' * c = m) (hgl : g * l = m) {X X' Y Y' : C}
    (hX : S.grading.component g X) (hX' : S.grading.component g' X') (x : X' ⟶ X)
    (κ : Y' ≅ (S.action.F c).obj Y) :
    ((S.braiding g' X' hX' ((S.action.F l').obj Y')).hom ≫ (S.action.γ g' l').hom.app Y' ▷ X') ≫
        ((eqToHom (congrArg (fun m => (S.action.F m).obj Y') hm') ≫ (gaugeIso S hm κ).hom) ⊗ₘ x) =
      ((x ⊗ₘ (gaugeIso S hl κ).hom) ≫ (S.braiding g X hX ((S.action.F l).obj Y)).hom ≫
        (S.action.γ g l).hom.app Y ▷ X) ≫
          eqToHom (congrArg (fun m => (S.action.F m).obj Y) hgl) ▷ X := by
  subst e hgl
  have hn := tensor_braiding S g' hX' hX x (gaugeIso S hl κ).hom
  have hc := map_gaugeIso S g' hl hm hm' κ
  simp only [eqToHom_refl, id_whiskerRight, Category.comp_id]
  rw [reassoc_of% hn, ← tensorHom_id, ← tensorHom_id, Category.assoc,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hc]
  simp

variable {V V' : ι → C} (κ : ∀ a, V' a ≅ (S.action.F (b a)).obj (V a))

/-- The object of a row of moved labels is that of the row. -/
def gaugeRowIso : ∀ r : List (G × ι), rowObj S V' (r.map (gaugeLabel b)) ≅ rowObj S V r
  | [] => Iso.refl _
  | a :: r => tensorIso (gaugeIso S (inv_mul_cancel_right a.1 (b a.2)) (κ a.2)) (gaugeRowIso r)

/-- Equal rows have equal comparisons. -/
theorem eqToHom_gaugeRowIso {r r' : List (G × ι)} (h : r = r') :
    eqToHom (congrArg (fun r => rowObj S V' (r.map (gaugeLabel b))) h) ≫ (gaugeRowIso S κ r').hom =
      (gaugeRowIso S κ r).hom ≫ eqToHom (congrArg (rowObj S V) h) := by
  subst h
  simp

/-- The first label of a row under an equality of its element. -/
theorem eqToHom_rowObj_cons {m m' : G} (e : m = m') (a : ι) (r : List (G × ι)) :
    eqToHom (congrArg (fun m => rowObj S V ((m, a) :: r)) e) =
      eqToHom (congrArg (fun m => (S.action.F m).obj (V a)) e) ▷ rowObj S V r := by
  subst e
  exact (id_whiskerRight _ _).symm

variable (hd : ∀ a, d' a = b a * d a * (b a)⁻¹) (hV : ∀ a, S.grading.component (d a) (V a))
  (hV' : ∀ a, S.grading.component (d' a) (V' a))

omit [Preadditive C] in
/-- A square of pairs next to a third factor. -/
theorem beside_square {A B A' B' P Q P' Q' R R' : C} {M : A ⊗ B ⟶ P ⊗ Q} {M' : A' ⊗ B' ⟶ P' ⊗ Q'}
    {u : P ⟶ P'} {v : Q ⟶ Q'} {x : A ⟶ A'} {y : B ⟶ B'} (z : R ⟶ R')
    (h : M ≫ (u ⊗ₘ v) = (x ⊗ₘ y) ≫ M') :
    ((α_ A B R).inv ≫ M ▷ R ≫ (α_ P Q R).hom) ≫ (u ⊗ₘ v ⊗ₘ z) =
      (x ⊗ₘ y ⊗ₘ z) ≫ (α_ A' B' R').inv ≫ M' ▷ R' ≫ (α_ P' Q' R').hom := by
  simp only [Category.assoc, ← associator_naturality, associator_inv_naturality_assoc]
  simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, h, Category.id_comp,
    Category.comp_id]

/-- The inverse crossed braiding of moved objects. -/
theorem braiding_inv_gaugeIso {g g' l l' l₀ c m m' : G} (e : g' = g) (hl : l₀ * c = l)
    (h₀ : l' = l₀) (hm' : m' = g' * l') (hm : m' * c = m) (hgl : m = g * l) {X X' Y Y' : C}
    (hX : S.grading.component g X) (hX' : S.grading.component g' X') (x : X' ⟶ X)
    (κ : Y' ≅ (S.action.F c).obj Y) :
    ((eqToHom (congrArg (fun m => (S.action.F m).obj Y') hm') ≫
          (S.action.γ g' l').inv.app Y') ▷ X' ≫
        (S.braiding g' X' hX' ((S.action.F l').obj Y')).inv) ≫
          (x ⊗ₘ (eqToHom (congrArg (fun m => (S.action.F m).obj Y') h₀) ≫ (gaugeIso S hl κ).hom)) =
      ((gaugeIso S hm κ).hom ⊗ₘ x) ≫
        (eqToHom (congrArg (fun m => (S.action.F m).obj Y) hgl) ≫
          (S.action.γ g l).inv.app Y) ▷ X ≫
            (S.braiding g X hX ((S.action.F l).obj Y)).inv := by
  subst h₀ e hm' hgl
  have h := braiding_gaugeIso S rfl hl rfl hm rfl hX hX' x κ
  have key : ∀ {A B P Q A' B' : C} (β' : A ≅ B ⊗ A') (γ' : B ≅ B') {P' Q' : C} (β : P ≅ Q ⊗ P')
      (γ : Q ≅ Q') (p : B' ⊗ A' ⟶ Q' ⊗ P') (q : A ⟶ P),
      (β'.hom ≫ γ'.hom ▷ A') ≫ p = (q ≫ β.hom ≫ γ.hom ▷ P') →
      (γ'.inv ▷ A' ≫ β'.inv) ≫ q = p ≫ γ.inv ▷ P' ≫ β.inv := by
    intro A B P Q A' B' β' γ' P' Q' β γ p q h
    have h₁ : (β'.hom ≫ γ'.hom ▷ A') ≫ (γ'.inv ▷ A' ≫ β'.inv) ≫ q = q := by simp
    have h₂ : (β'.hom ≫ γ'.hom ▷ A') ≫ p ≫ γ.inv ▷ P' ≫ β.inv = q := by
      rw [← Category.assoc, h]
      simp
    exact (cancel_epi (β'.hom ≫ γ'.hom ▷ A')).1 (h₁.trans h₂.symm)
  simp only [eqToHom_refl, Category.id_comp, id_whiskerRight, Category.comp_id] at h ⊢
  exact key _ ((S.action.γ g' l').app Y') _ ((S.action.γ g' l).app Y) _ _ h

/-- A crossing of moved labels. -/
theorem crossHom_gauge : ∀ (i : ℕ) (e : Bool) (r : List (G × ι)),
    crossHom S d' V' hV' i e (r.map (gaugeLabel b)) ≫
        eqToHom (congrArg (rowObj S V') (crossRow_gauge hd i e r)) ≫
          (gaugeRowIso S κ (crossRow d i e r)).hom =
      (gaugeRowIso S κ r).hom ≫ crossHom S d V hV i e r
  | 0, true, [] => (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _).symm)
  | 0, true, [_] => (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _).symm)
  | 0, false, [] => (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _).symm)
  | 0, false, [_] =>
    (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _).symm)
  | _ + 1, _, [] => (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _).symm)
  | i + 1, t, a :: r => by
    have ih := crossHom_gauge i t r
    have he : eqToHom (congrArg (rowObj S V') (crossRow_gauge hd (i + 1) t (a :: r))) =
        (S.action.F (a.1 * (b a.2)⁻¹)).obj (V' a.2) ◁
          eqToHom (congrArg (rowObj S V') (crossRow_gauge hd i t r)) :=
      (whiskerLeft_eqToHom _ _).symm
    rw [he]
    have key : ∀ {A A' B B' B'' E : C} (x : A ⟶ A') (f : B ⟶ B') (e : B' ⟶ B'') (y : B'' ⟶ E)
        {F : C} (y' : B ⟶ F) (f' : F ⟶ E), f ≫ e ≫ y = y' ≫ f' →
        A ◁ f ≫ A ◁ e ≫ (x ⊗ₘ y) = (x ⊗ₘ y') ≫ A' ◁ f' := by
      intro A A' B B' B'' E x f e y F y' f' h
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h,
        ← id_tensorHom, tensorHom_comp_tensorHom]
      simp
    exact key _ _ _ _ _ _ ih
  | 0, true, a :: c :: r => by
    have e : strandDegree d' (gaugeLabel b a) * (c.1 * (b c.2)⁻¹) =
        strandDegree d a * c.1 * (b c.2)⁻¹ := by
      rw [strandDegree_gaugeLabel hd, mul_assoc]
    have he : eqToHom (congrArg (rowObj S V') (crossRow_gauge hd 0 true (a :: c :: r))) =
        eqToHom (congrArg (fun m => (S.action.F m).obj (V' c.2)) e) ▷
          rowObj S V' (gaugeLabel b a :: r.map (gaugeLabel b)) :=
      eqToHom_rowObj_cons S e c.2 (gaugeLabel b a :: r.map (gaugeLabel b))
    have hb := braiding_gaugeIso S (strandDegree_gaugeLabel hd a)
      (inv_mul_cancel_right c.1 (b c.2)) e (inv_mul_cancel_right (strandDegree d a * c.1) (b c.2))
      rfl (S.map_component a.1 (d a.2) _ (hV a.2))
      (S.map_component (gaugeLabel b a).1 (d' a.2) _ (hV' a.2))
      (gaugeIso S (inv_mul_cancel_right a.1 (b a.2)) (κ a.2)).hom (κ c.2)
    rw [eqToHom_refl, id_whiskerRight, Category.comp_id] at hb
    refine Eq.trans (congrArg (_ ≫ ·) ?_) (beside_square (C := C) (gaugeRowIso S κ r).hom hb)
    rw [he]
    have key : ∀ {A A' A'' B B' : C} (x : A ⟶ A') (y : A' ⟶ A'') (z : B ⟶ B'),
        x ▷ B ≫ (y ⊗ₘ z) = ((x ≫ y) ⊗ₘ z) := by
      intro A A' A'' B B' x y z
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    exact key _ _ _
  | 0, false, a :: c :: r => by
    have hc := strandDegree_gaugeLabel hd c
    have e : (strandDegree d' (gaugeLabel b c))⁻¹ * (a.1 * (b a.2)⁻¹) =
        (strandDegree d c)⁻¹ * a.1 * (b a.2)⁻¹ := by
      rw [hc, mul_assoc]
    have he : eqToHom (congrArg (rowObj S V') (crossRow_gauge hd 0 false (a :: c :: r))) =
        (S.action.F (gaugeLabel b c).1).obj (V' c.2) ◁
          eqToHom (congrArg (fun m => (S.action.F m).obj (V' a.2)) e) ▷
            rowObj S V' (r.map (gaugeLabel b)) :=
      (whiskerLeft_eqToHom _ _).symm.trans
        (congrArg (_ ◁ ·) (eqToHom_rowObj_cons S e a.2 (r.map (gaugeLabel b))))
    have hb := braiding_inv_gaugeIso S hc
      (inv_mul_cancel_right ((strandDegree d c)⁻¹ * a.1) (b a.2)) e
      (mul_inv_cancel_left (strandDegree d' (gaugeLabel b c)) (a.1 * (b a.2)⁻¹)).symm
      (inv_mul_cancel_right a.1 (b a.2)) (mul_inv_cancel_left (strandDegree d c) a.1).symm
      (S.map_component c.1 (d c.2) _ (hV c.2))
      (S.map_component (gaugeLabel b c).1 (d' c.2) _ (hV' c.2))
      (gaugeIso S (inv_mul_cancel_right c.1 (b c.2)) (κ c.2)).hom (κ a.2)
    refine Eq.trans (congrArg (_ ≫ ·) ?_) (beside_square (C := C) (gaugeRowIso S κ r).hom hb)
    rw [he]
    have key : ∀ {E E' A A' A'' B B' : C} (u : E ⟶ E') (x : A ⟶ A') (y : A' ⟶ A'') (z : B ⟶ B'),
        E ◁ x ▷ B ≫ (u ⊗ₘ y ⊗ₘ z) = (u ⊗ₘ (x ≫ y) ⊗ₘ z) := by
      intro E E' A A' A'' B B' u x y z
      rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        Category.id_comp, Category.id_comp]
    exact key _ _ _ _

/-- A braid word on moved labels. -/
theorem wordHom_gauge {n : ℕ} : ∀ (w : List (Fin (n - 1) × Bool)) (r : List (G × ι)),
    wordHom S d' V' hV' w (r.map (gaugeLabel b)) ≫
        eqToHom (congrArg (rowObj S V') (wordRow_gauge hd w r)) ≫
          (gaugeRowIso S κ (wordRow d w r)).hom =
      (gaugeRowIso S κ r).hom ≫ wordHom S d V hV w r
  | [], _ => (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _).symm)
  | a :: w, r => by
    have ih := wordHom_gauge w r
    have hc := crossHom_gauge S κ hd hV hV' a.1.val a.2 (wordRow d w r)
    have key : ∀ {r' : List (G × ι)} (e : wordRow d' w (r.map (gaugeLabel b)) = r')
        (e' : crossRow d' a.1.val a.2 (wordRow d' w (r.map (gaugeLabel b))) =
          crossRow d' a.1.val a.2 r'),
        crossHom S d' V' hV' a.1.val a.2 (wordRow d' w (r.map (gaugeLabel b))) ≫
            eqToHom (congrArg (rowObj S V') e') =
          eqToHom (congrArg (rowObj S V') e) ≫ crossHom S d' V' hV' a.1.val a.2 r' := by
      rintro _ rfl _
      simp
    have hk := key (wordRow_gauge hd w r) (congrArg _ (wordRow_gauge hd w r))
    have e : crossRow d' a.1.val a.2 (wordRow d' w (r.map (gaugeLabel b))) =
        (crossRow d a.1.val a.2 (wordRow d w r)).map (gaugeLabel b) := wordRow_gauge hd (a :: w) r
    show (wordHom S d' V' hV' w (r.map (gaugeLabel b)) ≫ crossHom S d' V' hV' a.1.val a.2 _) ≫
        eqToHom (congrArg (rowObj S V') e) ≫
          (gaugeRowIso S κ (crossRow d a.1.val a.2 (wordRow d w r))).hom =
      (gaugeRowIso S κ r).hom ≫ wordHom S d V hV w r ≫ crossHom S d V hV a.1.val a.2 _
    rw [← reassoc_of% ih, ← hc, ← reassoc_of% hk]
    simp

/-- Moved labels of two rows side by side. -/
theorem rowAppendIso_gauge : ∀ r r' : List (G × ι),
    eqToHom (congrArg (rowObj S V') (List.map_append (f := gaugeLabel b) (l₁ := r) (l₂ := r')).symm) ≫
        (gaugeRowIso S κ (r ++ r')).hom ≫ (rowAppendIso S V r r').hom =
      (rowAppendIso S V' (r.map (gaugeLabel b)) (r'.map (gaugeLabel b))).hom ≫
        ((gaugeRowIso S κ r).hom ⊗ₘ (gaugeRowIso S κ r').hom)
  | [], r' => by
    have key : ∀ {A B : C} (f : A ⟶ B), 𝟙 A ≫ f ≫ (λ_ B).symm.hom = (λ_ A).symm.hom ≫ (𝟙 _ ⊗ₘ f) := by
      simp
    exact key _
  | a :: r, r' => by
    have ih := rowAppendIso_gauge r r'
    have key : ∀ {A A' B B' B'' P P' Q Q' : C} (m : A' ⟶ A) (e : B' = B'') (x : B'' ⟶ B)
        (i : B ⟶ P ⊗ Q) (i' : B' ⟶ P' ⊗ Q') (p : P' ⟶ P) (q : Q' ⟶ Q) (e' : A' ⊗ B' = A' ⊗ B''),
        eqToHom e ≫ x ≫ i = i' ≫ (p ⊗ₘ q) →
        eqToHom e' ≫ (m ⊗ₘ x) ≫ A ◁ i ≫ (α_ A P Q).inv =
          (A' ◁ i' ≫ (α_ A' P' Q').inv) ≫ ((m ⊗ₘ p) ⊗ₘ q) := by
      rintro A A' B B' _ P P' Q Q' m rfl x i i' p q e' h
      rw [eqToHom_refl, Category.id_comp] at h ⊢
      rw [Category.assoc, ← associator_inv_naturality, ← id_tensorHom, ← id_tensorHom,
        tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, h]
      simp
    exact key _ (congrArg (rowObj S V') List.map_append.symm) _ _ _ _ _ _ ih

/-- Moved labels of a row moved by `g`. -/
theorem map_gaugeLabel_moveLabel (g : G) (r : List (G × ι)) :
    (r.map (gaugeLabel b)).map (moveLabel g) = (r.map (moveLabel g)).map (gaugeLabel b) := by
  simp [Function.comp_def, gaugeLabel, moveLabel, mul_assoc]

/-- The objects of moved labels of a row moved by `g`. -/
theorem rowMoveIso_gauge (g : G) : ∀ r : List (G × ι),
    eqToHom (congrArg (rowObj S V') (map_gaugeLabel_moveLabel g r)) ≫
        (gaugeRowIso S κ (r.map (moveLabel g))).hom ≫ (rowMoveIso S V g r).hom =
      (rowMoveIso S V' g (r.map (gaugeLabel b))).hom ≫ (S.action.F g).map (gaugeRowIso S κ r).hom
  | [] => by
    have key : ∀ {A B : C} (f : A ⟶ (S.action.F g).obj B),
        𝟙 A ≫ 𝟙 A ≫ f = f ≫ (S.action.F g).map (𝟙 B) := by simp
    exact key _
  | a :: r => by
    have ih := rowMoveIso_gauge g r
    have hm := map_gaugeIso S g (inv_mul_cancel_right a.1 (b a.2))
      (inv_mul_cancel_right (g * a.1) (b a.2)) (mul_assoc g a.1 (b a.2)⁻¹).symm (κ a.2)
    have hm' : eqToHom (congrArg (fun m => (S.action.F m).obj (V' a.2))
          (mul_assoc g a.1 (b a.2)⁻¹).symm) ≫
            (gaugeIso S (inv_mul_cancel_right (g * a.1) (b a.2)) (κ a.2)).hom ≫
              (S.action.γ g a.1).inv.app (V a.2) =
        (S.action.γ g (a.1 * (b a.2)⁻¹)).inv.app (V' a.2) ≫
          (S.action.F g).map (gaugeIso S (inv_mul_cancel_right a.1 (b a.2)) (κ a.2)).hom := by
      rw [← cancel_mono ((S.action.γ g a.1).hom.app (V a.2)),
        ← cancel_epi ((S.action.γ g (a.1 * (b a.2)⁻¹)).hom.app (V' a.2))]
      simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, Iso.hom_inv_id_app_assoc]
      exact hm.symm
    have key : ∀ {A A' R R' A₁ R₁ P P' Q Q' : C} (eA : A = A') (eR : R = R') (x : A' ⟶ A₁)
        (y : R' ⟶ R₁) (i : A₁ ⟶ (S.action.F g).obj P) (j : R₁ ⟶ (S.action.F g).obj Q)
        (i' : A ⟶ (S.action.F g).obj P') (j' : R ⟶ (S.action.F g).obj Q') (p : P' ⟶ P)
        (q : Q' ⟶ Q) (e : A ⊗ R = A' ⊗ R'),
        eqToHom eA ≫ x ≫ i = i' ≫ (S.action.F g).map p →
        eqToHom eR ≫ y ≫ j = j' ≫ (S.action.F g).map q →
        eqToHom e ≫ (x ⊗ₘ y) ≫ (i ⊗ₘ j) ≫ Functor.LaxMonoidal.μ (S.action.F g) P Q =
          ((i' ⊗ₘ j') ≫ Functor.LaxMonoidal.μ (S.action.F g) P' Q') ≫
            (S.action.F g).map (p ⊗ₘ q) := by
      rintro A _ R _ A₁ R₁ P P' Q Q' rfl rfl x y i j i' j' p q e h h'
      rw [eqToHom_refl, Category.id_comp] at h h' ⊢
      rw [Category.assoc, ← Functor.LaxMonoidal.μ_natural, tensorHom_comp_tensorHom_assoc,
        tensorHom_comp_tensorHom_assoc, h, h']
    exact key _ (congrArg (rowObj S V') (map_gaugeLabel_moveLabel g r)) _ _ _ _ _ _ _ _ _ hm' ih

section Layer

variable {m : ℕ} {inputs outputs inputs' outputs' : Fin m → List (G × ι)} {shift shift' : Fin m → G}

/-- The row of a level of coupons with moved labels, above or below the coupons. -/
theorem layerTop_gauge
    (h : ∀ c, (inputs' c).map (moveLabel (shift' c)) =
      ((inputs c).map (moveLabel (shift c))).map (gaugeLabel b)) :
    ∀ segs : List (Fin m ⊕ (G × ι)),
      layerTop inputs' shift' (segs.map (Sum.map id (gaugeLabel b))) =
        (layerTop inputs shift segs).map (gaugeLabel b)
  | [] => rfl
  | .inl c :: r => by
    simp only [List.map_cons, Sum.map_inl, id_eq, layerTop, List.map_append, layerTop_gauge h r, h]
  | .inr _ :: r => by
    simp only [List.map_cons, Sum.map_inr, layerTop, List.map_append, List.map_nil,
      layerTop_gauge h r]

/-- The row below a level of coupons is that above it for the outputs. -/
theorem layerBottom_eq_layerTop (outputs : Fin m → List (G × ι)) (shift : Fin m → G) :
    ∀ segs : List (Fin m ⊕ (G × ι)), layerBottom outputs shift segs = layerTop outputs shift segs
  | [] => rfl
  | .inl _ :: r => congrArg (_ ++ ·) (layerBottom_eq_layerTop outputs shift r)
  | .inr _ :: r => congrArg (_ ++ ·) (layerBottom_eq_layerTop outputs shift r)

/-- The row below a level of coupons with moved labels. -/
theorem layerBottom_gauge
    (h : ∀ c, (outputs' c).map (moveLabel (shift' c)) =
      ((outputs c).map (moveLabel (shift c))).map (gaugeLabel b))
    (segs : List (Fin m ⊕ (G × ι))) :
    layerBottom outputs' shift' (segs.map (Sum.map id (gaugeLabel b))) =
      (layerBottom outputs shift segs).map (gaugeLabel b) := by
  rw [layerBottom_eq_layerTop, layerBottom_eq_layerTop, layerTop_gauge h]

/-- The morphism of a coupon moved by its element. -/
def movedHom (V : ι → C) (g : G) {r r' : List (G × ι)} (f : rowObj S V r ⟶ rowObj S V r') :
    rowObj S V (r.map (moveLabel g)) ⟶ rowObj S V (r'.map (moveLabel g)) :=
  (rowMoveIso S V g r).hom ≫ (S.action.F g).map f ≫ (rowMoveIso S V g r').inv

/-- The comparison of a row that is one of moved labels. -/
def gaugeRowIsoOf {r r' : List (G × ι)} (h : r' = r.map (gaugeLabel b)) :
    rowObj S V' r' ≅ rowObj S V r :=
  eqToIso (congrArg (rowObj S V') h) ≪≫ gaugeRowIso S κ r

/-- Two rows side by side that are rows of moved labels. -/
theorem rowAppendIso_gaugeOf {r₁ r₂ r₁' r₂' : List (G × ι)} (h₁ : r₁' = r₁.map (gaugeLabel b))
    (h₂ : r₂' = r₂.map (gaugeLabel b)) (h : r₁' ++ r₂' = (r₁ ++ r₂).map (gaugeLabel b)) :
    (gaugeRowIsoOf S κ h).hom ≫ (rowAppendIso S V r₁ r₂).hom =
      (rowAppendIso S V' r₁' r₂').hom ≫
        ((gaugeRowIsoOf S κ h₁).hom ⊗ₘ (gaugeRowIsoOf S κ h₂).hom) := by
  subst h₁ h₂
  simpa [gaugeRowIsoOf] using rowAppendIso_gauge S κ r₁ r₂

/-- A level of coupons with moved labels. -/
theorem layerHom_gauge
    (hin : ∀ c, (inputs' c).map (moveLabel (shift' c)) =
      ((inputs c).map (moveLabel (shift c))).map (gaugeLabel b))
    (hout : ∀ c, (outputs' c).map (moveLabel (shift' c)) =
      ((outputs c).map (moveLabel (shift c))).map (gaugeLabel b))
    (f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c))
    (f' : ∀ c, rowObj S V' (inputs' c) ⟶ rowObj S V' (outputs' c))
    (hf : ∀ c, movedHom S V' (shift' c) (f' c) ≫ (gaugeRowIsoOf S κ (hout c)).hom =
      (gaugeRowIsoOf S κ (hin c)).hom ≫ movedHom S V (shift c) (f c)) :
    ∀ segs : List (Fin m ⊕ (G × ι)),
      layerHom S V' inputs' outputs' shift' f' (segs.map (Sum.map id (gaugeLabel b))) ≫
          (gaugeRowIsoOf S κ (layerBottom_gauge hout segs)).hom =
        (gaugeRowIsoOf S κ (layerTop_gauge hin segs)).hom ≫
          layerHom S V inputs outputs shift f segs
  | [] => (Category.id_comp _).trans (Category.comp_id _).symm
  | .inl c :: r => by
    have ih := layerHom_gauge hin hout f f' hf r
    have ha := rowAppendIso_gaugeOf S κ (hin c) (layerTop_gauge hin r)
      (layerTop_gauge hin (.inl c :: r))
    have hb := rowAppendIso_gaugeOf S κ (hout c) (layerBottom_gauge hout r)
      (layerBottom_gauge hout (.inl c :: r))
    have key : ∀ {T T' A A' B B' U U' E E' F F' : C} (t : T' ⟶ T) (u : U' ⟶ U) (i : T ⟶ A ⊗ B)
        (i' : T' ⟶ A' ⊗ B') (j : U ≅ E ⊗ F) (j' : U' ≅ E' ⊗ F') (a : A' ⟶ A) (y : B' ⟶ B)
        (e : E' ⟶ E) (z : F' ⟶ F) (f : A ⟶ E) (f' : A' ⟶ E') (l : B ⟶ F) (l' : B' ⟶ F'),
        t ≫ i = i' ≫ (a ⊗ₘ y) → u ≫ j.hom = j'.hom ≫ (e ⊗ₘ z) → f' ≫ e = a ≫ f →
        l' ≫ z = y ≫ l →
        (i' ≫ (f' ⊗ₘ l') ≫ j'.inv) ≫ u = t ≫ i ≫ (f ⊗ₘ l) ≫ j.inv := by
      intro T T' A A' B B' U U' E E' F F' t u i i' j j' a y e z f f' l l' h₁ h₂ h₃ h₄
      rw [reassoc_of% h₁, tensorHom_comp_tensorHom_assoc, ← h₃, ← h₄,
        ← tensorHom_comp_tensorHom_assoc]
      simp only [Category.assoc]
      refine congrArg (_ ≫ _ ≫ ·) ?_
      rw [Iso.inv_comp_eq, ← Category.assoc, ← h₂]
      simp
    exact key _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb (hf c) ih
  | .inr a :: r => by
    have ih := layerHom_gauge hin hout f f' hf r
    have ha := rowAppendIso_gaugeOf S κ (r₁ := [a]) rfl (layerTop_gauge hin r)
      (layerTop_gauge hin (.inr a :: r))
    have hb := rowAppendIso_gaugeOf S κ (r₁ := [a]) rfl (layerBottom_gauge hout r)
      (layerBottom_gauge hout (.inr a :: r))
    have key : ∀ {T T' A A' B B' U U' F F' : C} (t : T' ⟶ T) (u : U' ⟶ U) (i : T ⟶ A ⊗ B)
        (i' : T' ⟶ A' ⊗ B') (j : U ≅ A ⊗ F) (j' : U' ≅ A' ⊗ F') (a : A' ⟶ A) (y : B' ⟶ B)
        (z : F' ⟶ F) (l : B ⟶ F) (l' : B' ⟶ F'),
        t ≫ i = i' ≫ (a ⊗ₘ y) → u ≫ j.hom = j'.hom ≫ (a ⊗ₘ z) → l' ≫ z = y ≫ l →
        (i' ≫ (𝟙 A' ⊗ₘ l') ≫ j'.inv) ≫ u = t ≫ i ≫ (𝟙 A ⊗ₘ l) ≫ j.inv := by
      intro T T' A A' B B' U U' F F' t u i i' j j' a y z l l' h₁ h₂ h₄
      rw [reassoc_of% h₁, tensorHom_comp_tensorHom_assoc, Category.comp_id, ← h₄]
      simp only [Category.assoc]
      refine congrArg (_ ≫ ·) ?_
      rw [← Category.id_comp a, ← tensorHom_comp_tensorHom_assoc]
      refine congrArg (_ ≫ ·) ?_
      rw [Iso.inv_comp_eq, ← Category.assoc, ← h₂]
      simp
    exact key _ _ _ _ _ _ _ _ _ _ _ ha hb ih

/-- The word of a braid between levels of coupons with moved labels. -/
theorem wordRow_layer_gauge (hd : ∀ a, d' a = b a * d a * (b a)⁻¹)
    (hin : ∀ c, (inputs' c).map (moveLabel (shift' c)) =
      ((inputs c).map (moveLabel (shift c))).map (gaugeLabel b))
    (hout : ∀ c, (outputs' c).map (moveLabel (shift' c)) =
      ((outputs c).map (moveLabel (shift c))).map (gaugeLabel b))
    {n : ℕ} {w : List (Fin (n - 1) × Bool)} {segs : List (Fin m ⊕ (G × ι))}
    (h : wordRow d w (layerBottom outputs shift segs) = layerTop inputs shift segs) :
    wordRow d' w (layerBottom outputs' shift' (segs.map (Sum.map id (gaugeLabel b)))) =
      layerTop inputs' shift' (segs.map (Sum.map id (gaugeLabel b))) := by
  rw [layerBottom_gauge hout, wordRow_gauge hd, h, layerTop_gauge hin]

variable [RightRigidCategory C] [PivotalCategoryB C]

include hd in
/-- **The invariant of a closed braid with coupons does not change when the colours are moved** and
the labels are divided by the moving elements. -/
theorem couponBraidTrace_gauge
    (hin : ∀ c, (inputs' c).map (moveLabel (shift' c)) =
      ((inputs c).map (moveLabel (shift c))).map (gaugeLabel b))
    (hout : ∀ c, (outputs' c).map (moveLabel (shift' c)) =
      ((outputs c).map (moveLabel (shift c))).map (gaugeLabel b))
    (f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c))
    (f' : ∀ c, rowObj S V' (inputs' c) ⟶ rowObj S V' (outputs' c))
    (hf : ∀ c, movedHom S V' (shift' c) (f' c) ≫ (gaugeRowIsoOf S κ (hout c)).hom =
      (gaugeRowIsoOf S κ (hin c)).hom ≫ movedHom S V (shift c) (f c))
    {n : ℕ} (w : List (Fin (n - 1) × Bool)) (segs : List (Fin m ⊕ (G × ι)))
    (h : wordRow d w (layerBottom outputs shift segs) = layerTop inputs shift segs)
    (h' : wordRow d' w (layerBottom outputs' shift' (segs.map (Sum.map id (gaugeLabel b)))) =
      layerTop inputs' shift' (segs.map (Sum.map id (gaugeLabel b)))) :
    couponBraidTrace S V' inputs' outputs' shift' f' d' hV' w
        (segs.map (Sum.map id (gaugeLabel b))) h' =
      couponBraidTrace S V inputs outputs shift f d hV w segs h := by
  have hl := layerHom_gauge S κ hin hout f f' hf segs
  have hw : ∀ {r' : List (G × ι)} (e : r' = (layerBottom outputs shift segs).map (gaugeLabel b))
      {t' : List (G × ι)} (e' : wordRow d' w r' = t')
      (e'' : t' = (layerTop inputs shift segs).map (gaugeLabel b)),
      (wordHom S d' V' hV' w r' ≫ eqToHom (congrArg (rowObj S V') e')) ≫
          (gaugeRowIsoOf S κ e'').hom =
        (gaugeRowIsoOf S κ e).hom ≫ wordHom S d V hV w _ ≫
          eqToHom (congrArg (rowObj S V) h) := by
    rintro _ rfl _ rfl e''
    have h₁ := wordHom_gauge S κ hd hV hV' w (layerBottom outputs shift segs)
    have h₂ := eqToHom_gaugeRowIso S κ h
    simp only [gaugeRowIsoOf, Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.id_comp,
      Category.comp_id]
    rw [← reassoc_of% h₁, ← h₂]
    simp
  have hT := hw (layerBottom_gauge hout segs) h' (layerTop_gauge hin segs)
  have hc : ∀ {A A' B B' : C} (a : A' ≅ A) (t : B' ⟶ B) (x : A' ⟶ B') (y : B' ⟶ A') (z : A ⟶ B)
      (u : B ⟶ A), x ≫ t = a.hom ≫ z → y ≫ a.hom = t ≫ u →
      scalarTrace k (x ≫ y) = scalarTrace k (z ≫ u) := by
    intro A A' B B' a t x y z u h₁ h₂
    have h₃ : x ≫ y = a.hom ≫ (z ≫ u) ≫ a.inv := by
      rw [Category.assoc, ← reassoc_of% h₁, ← reassoc_of% h₂, Iso.hom_inv_id, Category.comp_id]
    rw [h₃, scalarTrace_comp_comm, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [couponBraidTrace, couponBraidTrace, ← Category.assoc, ← Category.assoc (wordHom S d V hV w _)]
  exact hc _ _ _ _ _ _ hT hl

end Layer

end FurtherTheory.GraphHQFT

end
