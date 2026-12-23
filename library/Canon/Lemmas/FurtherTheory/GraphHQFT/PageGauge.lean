/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.CouponBraid
import Canon.Lemmas.FurtherTheory.GraphHQFT.Regauge

/-!
# Coloured braids with coupons and moved colours

The colours of the labels of a braid with a page of coupons may be moved by elements of the group if
the elements of the labels are divided by them.  The morphism that is drawn stays the same up to the
isomorphisms of the rows, and so does its trace.

## Main results

* `FurtherTheory.GraphHQFT.pageHom_gauge`: the coupons on a page.
* `FurtherTheory.GraphHQFT.leftTrace_couponBraidHom_gauge`: the trace of the braid.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT
open FieldTheoryResults.SurgeryHQFT (rowAppendIso)
open CategoryTheory.PivotalCategoryB (leftTrace leftTrace_comp_comm)

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {G : Type w'} [Group G] {ι : Type} {b : ι → G} {κ : Type*}

/-- The labels of a page with moved labels. -/
theorem pageLabels_gauge {l l' : κ → List (G × ι)} (h : ∀ c, l' c = (l c).map (gaugeLabel b)) :
    ∀ page : List (κ ⊕ (G × ι)), pageLabels l' (page.map (Sum.map id (gaugeLabel b))) =
      (pageLabels l page).map (gaugeLabel b)
  | [] => rfl
  | .inl c :: r => (congrArg₂ (· ++ ·) (h c) (pageLabels_gauge h r)).trans List.map_append.symm
  | .inr _ :: r => congrArg (_ :: ·) (pageLabels_gauge h r)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (S : BraidedGCrossed k G C) {V V' : ι → C}
  (e : ∀ a, V' a ≅ (S.action.F (b a)).obj (V a))
  {inputs outputs inputs' outputs' : κ → List (G × ι)}

/-- The first label of a row of moved labels. -/
theorem gaugeRowIsoOf_cons (a : G × ι) {r r' : List (G × ι)} (h : r' = r.map (gaugeLabel b))
    (h' : gaugeLabel b a :: r' = (a :: r).map (gaugeLabel b)) :
    (gaugeRowIsoOf S e h').hom =
      ((gaugeIso S (inv_mul_cancel_right a.1 (b a.2)) (e a.2)).hom ⊗ₘ
        (gaugeRowIsoOf S e h).hom) := by
  subst h
  simp only [gaugeRowIsoOf, Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.id_comp]
  rfl

/-- The coupons on a page with moved labels. -/
theorem pageHom_gauge (hi : ∀ c, inputs' c = (inputs c).map (gaugeLabel b))
    (ho : ∀ c, outputs' c = (outputs c).map (gaugeLabel b))
    (f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c))
    (f' : ∀ c, rowObj S V' (inputs' c) ⟶ rowObj S V' (outputs' c))
    (hf : ∀ c, f' c ≫ (gaugeRowIsoOf S e (ho c)).hom = (gaugeRowIsoOf S e (hi c)).hom ≫ f c) :
    ∀ page : List (κ ⊕ (G × ι)),
      pageHom f' (page.map (Sum.map id (gaugeLabel b))) ≫
          (gaugeRowIsoOf S e (pageLabels_gauge ho page)).hom =
        (gaugeRowIsoOf S e (pageLabels_gauge hi page)).hom ≫ pageHom f page
  | [] => (Category.id_comp _).trans (Category.comp_id _).symm
  | .inl c :: r => by
    have ih := pageHom_gauge hi ho f f' hf r
    have ha := rowAppendIso_gaugeOf S e (hi c) (pageLabels_gauge hi r)
      (pageLabels_gauge hi (.inl c :: r))
    have hb := rowAppendIso_gaugeOf S e (ho c) (pageLabels_gauge ho r)
      (pageLabels_gauge ho (.inl c :: r))
    have key : ∀ {T T' A A' B B' U U' E E' F F' : C} (t : T' ⟶ T) (u : U' ⟶ U) (i : T ⟶ A ⊗ B)
        (i' : T' ⟶ A' ⊗ B') (j : U ≅ E ⊗ F) (j' : U' ≅ E' ⊗ F') (a : A' ⟶ A) (y : B' ⟶ B)
        (d : E' ⟶ E) (z : F' ⟶ F) (f : A ⟶ E) (f' : A' ⟶ E') (l : B ⟶ F) (l' : B' ⟶ F'),
        t ≫ i = i' ≫ (a ⊗ₘ y) → u ≫ j.hom = j'.hom ≫ (d ⊗ₘ z) → f' ≫ d = a ≫ f →
        l' ≫ z = y ≫ l →
        (i' ≫ (f' ⊗ₘ l') ≫ j'.inv) ≫ u = t ≫ i ≫ (f ⊗ₘ l) ≫ j.inv := by
      intro T T' A A' B B' U U' E E' F F' t u i i' j j' a y d z f f' l l' h₁ h₂ h₃ h₄
      have h : j'.inv ≫ u = (d ⊗ₘ z) ≫ j.inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, ← h₂, Category.assoc, Iso.hom_inv_id,
          Category.comp_id]
      rw [reassoc_of% h₁, tensorHom_comp_tensorHom_assoc, ← h₃, ← h₄,
        ← tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc, h]
    exact key _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb (hf c) ih
  | .inr a :: r => by
    have ih := pageHom_gauge hi ho f f' hf r
    have hi' := gaugeRowIsoOf_cons S e a (pageLabels_gauge hi r) (pageLabels_gauge hi (.inr a :: r))
    have ho' := gaugeRowIsoOf_cons S e a (pageLabels_gauge ho r) (pageLabels_gauge ho (.inr a :: r))
    have key : ∀ {A A' B B' D D' : C} (x : A' ⟶ A) (l : B ⟶ D) (l' : B' ⟶ D') (y : B' ⟶ B)
        (z : D' ⟶ D), l' ≫ z = y ≫ l → A' ◁ l' ≫ (x ⊗ₘ z) = (x ⊗ₘ y) ≫ A ◁ l := by
      intro A A' B B' D D' x l l' y z h
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h,
        Category.id_comp, Category.comp_id]
    exact (congrArg (_ ≫ ·) ho').trans ((key _ _ _ _ _ ih).trans (congrArg (· ≫ _) hi'.symm))

/-- Equal rows have equal comparisons. -/
theorem eqToHom_gaugeRowIsoOf {r₁ r₂ r₁' r₂' : List (G × ι)} (h' : r₁' = r₂') (h : r₁ = r₂)
    (h₁ : r₁' = r₁.map (gaugeLabel b)) (h₂ : r₂' = r₂.map (gaugeLabel b)) :
    eqToHom (congrArg (rowObj S V') h') ≫ (gaugeRowIsoOf S e h₂).hom =
      (gaugeRowIsoOf S e h₁).hom ≫ eqToHom (congrArg (rowObj S V) h) := by
  subst h h'
  simp

/-- The braid on moved labels. -/
theorem wordHom_gaugeOf {d d' : ι → G} (hd : ∀ a, d' a = b a * d a * (b a)⁻¹)
    (hV : ∀ a, S.grading.component (d a) (V a)) (hV' : ∀ a, S.grading.component (d' a) (V' a))
    {n : ℕ} (w : List (Fin (n - 1) × Bool)) {r r' : List (G × ι)} (h : r' = r.map (gaugeLabel b))
    (hw : wordRow d' w r' = (wordRow d w r).map (gaugeLabel b)) :
    wordHom S d' V' hV' w r' ≫ (gaugeRowIsoOf S e hw).hom =
      (gaugeRowIsoOf S e h).hom ≫ wordHom S d V hV w r := by
  subst h
  refine (wordHom_gauge S e hd hV hV' w r).trans ?_
  simp [gaugeRowIsoOf]

variable [RightRigidCategory C] [PivotalCategoryB C] {S}

/-- **The trace of a coloured braid with coupons stays the same** when the colours are moved and the
labels are divided by the moving elements. -/
theorem leftTrace_couponBraidHom_gauge {d d' : ι → G} (hd : ∀ a, d' a = b a * d a * (b a)⁻¹)
    (hV : ∀ a, S.grading.component (d a) (V a)) (hV' : ∀ a, S.grading.component (d' a) (V' a))
    (hi : ∀ c, inputs' c = (inputs c).map (gaugeLabel b))
    (ho : ∀ c, outputs' c = (outputs c).map (gaugeLabel b))
    (f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c))
    (f' : ∀ c, rowObj S V' (inputs' c) ⟶ rowObj S V' (outputs' c))
    (hf : ∀ c, f' c ≫ (gaugeRowIsoOf S e (ho c)).hom = (gaugeRowIsoOf S e (hi c)).hom ≫ f c)
    {n : ℕ} (w : List (Fin (n - 1) × Bool)) (page : List (κ ⊕ (G × ι)))
    (label label' : Fin n → G × ι)
    (h h' h₁ h₁') :
    leftTrace (couponBraidHom hV' f' w (page.map (Sum.map id (gaugeLabel b))) label' h₁ h₁') =
      leftTrace (couponBraidHom hV f w page label h h') := by
  have hp := pageLabels_gauge hi page
  have hp' := pageLabels_gauge ho page
  have hl : List.ofFn label' = (List.ofFn label).map (gaugeLabel b) := by rw [← h₁, hp, h]
  have hw : wordRow d' w (pageLabels outputs' (page.map (Sum.map id (gaugeLabel b)))) =
      (wordRow d w (pageLabels outputs page)).map (gaugeLabel b) := by rw [hp', wordRow_gauge hd]
  have sq : ∀ {A₀ A₁ A₂ A₃ A₄ B₀ B₁ B₂ B₃ B₄ : C} {p₀ : A₀ ⟶ A₁} {p₁ : A₁ ⟶ A₂} {p₂ : A₂ ⟶ A₃}
      {p₃ : A₃ ⟶ A₄} {q₀ : B₀ ⟶ B₁} {q₁ : B₁ ⟶ B₂} {q₂ : B₂ ⟶ B₃} {q₃ : B₃ ⟶ B₄} {v₀ : A₀ ⟶ B₀}
      {v₁ : A₁ ⟶ B₁} {v₂ : A₂ ⟶ B₂} {v₃ : A₃ ⟶ B₃} {v₄ : A₄ ⟶ B₄}, p₀ ≫ v₁ = v₀ ≫ q₀ →
      p₁ ≫ v₂ = v₁ ≫ q₁ → p₂ ≫ v₃ = v₂ ≫ q₂ → p₃ ≫ v₄ = v₃ ≫ q₃ →
      (p₀ ≫ p₁ ≫ p₂ ≫ p₃) ≫ v₄ = v₀ ≫ q₀ ≫ q₁ ≫ q₂ ≫ q₃ := by
    intro A₀ A₁ A₂ A₃ A₄ B₀ B₁ B₂ B₃ B₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ v₀ v₁ v₂ v₃ v₄ h₀ h₁ h₂ h₃
    simp only [Category.assoc]
    rw [h₃, reassoc_of% h₂, reassoc_of% h₁, reassoc_of% h₀]
  have key : couponBraidHom hV' f' w (page.map (Sum.map id (gaugeLabel b))) label' h₁ h₁' ≫
      (gaugeRowIsoOf S e hl).hom =
        (gaugeRowIsoOf S e hl).hom ≫ couponBraidHom hV f w page label h h' :=
    sq (eqToHom_gaugeRowIsoOf S e h₁.symm h.symm hl hp) (pageHom_gauge S e hi ho f f' hf page)
      (wordHom_gaugeOf S e hd hV hV' w hp' hw) (eqToHom_gaugeRowIsoOf S e h₁' h' hw hl)
  rw [← Iso.eq_comp_inv, Category.assoc] at key
  rw [key, leftTrace_comp_comm, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end FurtherTheory.GraphHQFT

end
