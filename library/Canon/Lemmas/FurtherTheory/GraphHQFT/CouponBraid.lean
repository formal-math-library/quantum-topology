/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.CouponBraid
import Canon.Lemmas.TensorCat.GroupAction
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# The trace of a coloured braid with coupons

* `FurtherTheory.GraphHQFT.rowMoveIso_one`: moving a row by the neutral element.
* `FurtherTheory.GraphHQFT.scalarTrace_couponBraidHom`: the trace of a coloured braid with coupons
  is the invariant of its closure.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT
open FieldTheoryResults.SurgeryHQFT (layerTop layerBottom layerHom couponBraidTrace moveLabel rowMoveIso
  rowAppendIso)

universe w w' v u

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C} {ι : Type}
  {V : ι → C}

/-- Labels moved by the neutral element. -/
theorem map_moveLabel_one (r : List (G × ι)) : r.map (moveLabel 1) = r := by
  have h : (moveLabel 1 : G × ι → G × ι) = id := funext fun a => Prod.ext (one_mul _) rfl
  rw [h, List.map_id]

variable (V) in
/-- Moving a row by the neutral element is the unit of the action. -/
theorem rowMoveIso_one : ∀ r : List (G × ι), (rowMoveIso S V 1 r).hom =
    eqToHom (congrArg (rowObj S V) (map_moveLabel_one r)) ≫ S.action.unitIso.inv.app (rowObj S V r)
  | [] => (Iso.eq_comp_inv (S.action.unitIso.app (𝟙_ C))).2
      (NatTrans.IsMonoidal.unit (τ := S.action.unitIso.hom))
  | a :: r => by
    have h := (NatTrans.IsMonoidal.tensor (τ := S.action.unitIso.hom)
      ((S.action.F a.1).obj (V a.2)) (rowObj S V r)).trans (Category.comp_id _)
    have ha : ((S.action.γ 1 a.1).app (V a.2)).symm.hom ≫
        S.action.unitIso.hom.app ((S.action.F a.1).obj (V a.2)) =
          eqToHom (congrArg (fun g => (S.action.F g).obj (V a.2)) (one_mul a.1)) := by
      rw [S.action.unitIso_hom_app_F]
      exact Iso.inv_hom_id_assoc ((S.action.γ 1 a.1).app (V a.2)) _
    have key : ∀ {A A' B B' D E M : C} (e : A = D) (e' : B = E) (e'' : A ⊗ B = D ⊗ E)
        {f : A ⟶ A'} {g : B ⟶ B'} {m : A' ⊗ B' ⟶ M} {t : M ⟶ D ⊗ E} {s : A' ⟶ D} {s' : B' ⟶ E}
        (_ : m ≫ t = s ⊗ₘ s') (_ : f ≫ s = eqToHom e) (_ : g ≫ s' = eqToHom e'),
          ((f ⊗ₘ g) ≫ m) ≫ t = eqToHom e'' := by
      rintro A A' B B' _ _ _ rfl rfl _ f g m t s s' h hf hg
      rw [Category.assoc, h, tensorHom_comp_tensorHom, hf, hg]
      simp
    exact (Iso.eq_comp_inv (S.action.unitIso.app _)).2 (key _ _ _ h ha
      ((Iso.eq_comp_inv (S.action.unitIso.app _)).1 (rowMoveIso_one r)))

variable {m : ℕ} {inputs outputs : Fin m → List (G × ι)}
  (f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c))

/-- The row of the inputs on a page of coupons that are not moved. -/
theorem layerTop_one : ∀ page, layerTop inputs (fun _ => 1) page = pageLabels inputs page
  | [] => rfl
  | .inl c :: r => congrArg₂ (· ++ ·) (map_moveLabel_one (inputs c)) (layerTop_one r)
  | .inr _ :: r => congrArg (_ ++ ·) (layerTop_one r)

/-- The row of the outputs on a page of coupons that are not moved. -/
theorem layerBottom_one : ∀ page, layerBottom outputs (fun _ => 1) page = pageLabels outputs page
  | [] => rfl
  | .inl c :: r => congrArg₂ (· ++ ·) (map_moveLabel_one (outputs c)) (layerBottom_one r)
  | .inr _ :: r => congrArg (_ ++ ·) (layerBottom_one r)

/-- The morphism of a page of coupons that are not moved. -/
theorem layerHom_one : ∀ page, layerHom S V inputs outputs (fun _ => 1) f page =
    eqToHom (congrArg (rowObj S V) (layerTop_one page)) ≫ pageHom f page ≫
      eqToHom (congrArg (rowObj S V) (layerBottom_one page)).symm
  | [] => ((Category.id_comp _).trans (Category.comp_id _)).symm
  | .inl c :: r => by
    have key : ∀ {a a' b b' s s' t t' : List (G × ι)} (ha : a = a') (hb : b = b') (hs : s = s')
        (ht : t = t') {g : rowObj S V a' ⟶ rowObj S V b'} {g' : rowObj S V a ⟶ rowObj S V b}
        {l : rowObj S V s' ⟶ rowObj S V t'} {l' : rowObj S V s ⟶ rowObj S V t} (e e')
        (_ : g' = eqToHom (congrArg (rowObj S V) ha) ≫ g ≫ eqToHom (congrArg (rowObj S V) hb).symm)
        (_ : l' = eqToHom (congrArg (rowObj S V) hs) ≫ l ≫ eqToHom (congrArg (rowObj S V) ht).symm),
        (rowAppendIso S V a s).hom ≫ (g' ⊗ₘ l') ≫ (rowAppendIso S V b t).inv =
          eqToHom e ≫ ((rowAppendIso S V a' s').hom ≫ (g ⊗ₘ l) ≫ (rowAppendIso S V b' t').inv) ≫
            eqToHom e' := by
      rintro a _ b _ s _ t _ rfl rfl rfl rfl g _ l _ _ _ rfl rfl
      simp
    refine key (map_moveLabel_one (inputs c)) (map_moveLabel_one (outputs c)) (layerTop_one r)
      (layerBottom_one r) _ _ ?_ (layerHom_one r)
    have key : ∀ {A B A' B' D E : C} {i : A ≅ A'} {i' : B ≅ B'} {m : A' ⟶ B'} (u : A' ≅ D)
        (u' : B' ≅ E) {f : D ⟶ E} {e : A = D} {e' : B = E} (_ : i.hom = eqToHom e ≫ u.inv)
        (_ : i'.hom = eqToHom e' ≫ u'.inv) (_ : m ≫ u'.hom = u.hom ≫ f),
          i.hom ≫ m ≫ i'.inv = eqToHom e ≫ f ≫ eqToHom e'.symm := by
      rintro A B A' B' _ _ i i' m u u' f rfl rfl h h' hn
      obtain rfl : i = u.symm := Iso.ext (h.trans (Category.id_comp _))
      obtain rfl : i' = u'.symm := Iso.ext (h'.trans (Category.id_comp _))
      simp [hn]
    exact key (S.action.unitIso.app _) (S.action.unitIso.app _) (rowMoveIso_one V (inputs c))
      (rowMoveIso_one V (outputs c)) (S.action.unitIso.hom.naturality (f c))
  | .inr a :: r => by
    have key : ∀ {s s' t t' : List (G × ι)} (hs : s = s') (ht : t = t')
        {l : rowObj S V s' ⟶ rowObj S V t'} {l' : rowObj S V s ⟶ rowObj S V t} (e e')
        (_ : l' = eqToHom (congrArg (rowObj S V) hs) ≫ l ≫ eqToHom (congrArg (rowObj S V) ht).symm),
        (rowAppendIso S V [a] s).hom ≫ (𝟙 _ ⊗ₘ l') ≫ (rowAppendIso S V [a] t).inv =
          eqToHom e ≫ ((S.action.F a.1).obj (V a.2) ◁ l) ≫ eqToHom e' := by
      have h : ∀ {X R T : C} (l : R ⟶ T),
          (X ◁ (λ_ R).inv ≫ (α_ X (𝟙_ C) R).inv) ≫ (𝟙 (X ⊗ 𝟙_ C) ⊗ₘ (𝟙 R ≫ l ≫ 𝟙 T)) ≫
            (α_ X (𝟙_ C) T).hom ≫ X ◁ (λ_ T).hom = 𝟙 (X ⊗ R) ≫ (X ◁ l) ≫ 𝟙 (X ⊗ T) := by
        simp
      rintro s _ t _ rfl rfl l _ _ _ rfl
      exact h l
    exact key (layerTop_one r) (layerBottom_one r) _ _ (layerHom_one r)

variable {d : ι → G} (hV : ∀ a, S.grading.component (d a) (V a)) [RightRigidCategory C]
  [PivotalCategoryB C]

/-- **The trace of a coloured braid with coupons** is the invariant of its closure. -/
theorem scalarTrace_couponBraidHom {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (page : List (Fin m ⊕ (G × ι))) (label : Fin n → G × ι)
    (h : pageLabels inputs page = List.ofFn label)
    (h' : wordRow d w (pageLabels outputs page) = List.ofFn label) (h'') :
    PivotalCategoryB.scalarTrace k (couponBraidHom hV f w page label h h') =
      couponBraidTrace S V inputs outputs (fun _ => 1) f d hV w page h'' := by
  have key : ∀ {r r' t t' l : List (G × ι)} (hr : r = r') (ht : t = t') (h : t' = l)
      (h' : wordRow d w r' = l) (h'' : wordRow d w r = t) (p : rowObj S V t' ⟶ rowObj S V r'),
      PivotalCategoryB.scalarTrace k (eqToHom (congrArg (rowObj S V) h.symm) ≫ p ≫
          wordHom S d V hV w r' ≫ eqToHom (congrArg (rowObj S V) h')) =
        PivotalCategoryB.scalarTrace k (wordHom S d V hV w r ≫ eqToHom (congrArg (rowObj S V) h'') ≫
          eqToHom (congrArg (rowObj S V) ht) ≫ p ≫ eqToHom (congrArg (rowObj S V) hr).symm) := by
    rintro r _ t _ _ rfl rfl rfl rfl _ p
    simpa using PivotalCategoryB.scalarTrace_comp_comm k p (wordHom S d V hV w r)
  refine (key (layerBottom_one page) (layerTop_one page) h h' h'' (pageHom f page)).trans ?_
  rw [couponBraidTrace, layerHom_one]

end FurtherTheory.GraphHQFT
