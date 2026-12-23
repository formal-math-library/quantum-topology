/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FieldTheoryResults.SurgeryHQFT.CouponBraid

/-!
# Closed braids with coupons whose labels have other names

The invariant of a closed braid with coupons does not depend on the names of its labels, only on
their group elements and colours.

## Main results

* `FurtherTheory.GraphHQFT.couponBraidTrace_rename`: the invariant with other names.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT FieldTheoryResults.SurgeryHQFT

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

section Heq

variable {C : Type u} [Category.{v} C]

theorem comp_heq {A B D A' B' D' : C} {f : A ⟶ B} {g : B ⟶ D} {f' : A' ⟶ B'} {g' : B' ⟶ D'}
    (hA : A = A') (hB : B = B') (hD : D = D') (hf : f ≍ f') (hg : g ≍ g') : f ≫ g ≍ f' ≫ g' := by
  subst hA hB hD hf hg
  rfl

theorem tensorHom_heq [MonoidalCategory C] {A B D E A' B' D' E' : C} {f : A ⟶ B} {g : D ⟶ E}
    {f' : A' ⟶ B'} {g' : D' ⟶ E'} (hA : A = A') (hB : B = B') (hD : D = D') (hE : E = E')
    (hf : f ≍ f') (hg : g ≍ g') : f ⊗ₘ g ≍ f' ⊗ₘ g' := by
  subst hA hB hD hE hf hg
  rfl

theorem iso_inv_heq {A B A' B' : C} {f : A ≅ B} {f' : A' ≅ B'} (hA : A = A') (hB : B = B')
    (hf : f ≍ f') : f.inv ≍ f'.inv := by
  subst hA hB hf
  rfl

theorem iso_hom_heq {A B A' B' : C} {f : A ≅ B} {f' : A' ≅ B'} (hA : A = A') (hB : B = B')
    (hf : f ≍ f') : f.hom ≍ f'.hom := by
  subst hA hB hf
  rfl

end Heq

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C) {ι ι' : Type}
  (f : ι → ι') (V : ι' → C)

/-- A crossing of labels with other names. -/
theorem crossRow_rename (d : ι' → G) : ∀ (i : ℕ) (e : Bool) (r : List (G × ι)),
    crossRow d i e (r.map (Prod.map id f)) = (crossRow (fun a => d (f a)) i e r).map (Prod.map id f)
  | 0, true, [] => rfl
  | 0, false, [] => rfl
  | 0, true, [_] => rfl
  | 0, false, [_] => rfl
  | 0, true, _ :: _ :: _ => rfl
  | 0, false, _ :: _ :: _ => rfl
  | _ + 1, _, [] => rfl
  | i + 1, e, _ :: r => congrArg (_ :: ·) (crossRow_rename d i e r)

/-- A braid word on labels with other names. -/
theorem wordRow_rename (d : ι' → G) {n : ℕ} : ∀ (w : List (Fin (n - 1) × Bool)) (r : List (G × ι)),
    wordRow d w (r.map (Prod.map id f)) = (wordRow (fun a => d (f a)) w r).map (Prod.map id f)
  | [], _ => rfl
  | a :: w, r => by rw [wordRow, wordRow_rename d w, crossRow_rename, wordRow]

section Word

variable (d : ι' → G) (hV : ∀ a, S.grading.component (d a) (V a))

/-- The morphism of a crossing of labels with other names. -/
theorem crossHom_rename : ∀ (i : ℕ) (e : Bool) (r : List (G × ι)),
    crossHom S d V hV i e (r.map (Prod.map id f)) ≍
      crossHom S (fun a => d (f a)) (fun a => V (f a)) (fun a => hV (f a)) i e r
  | 0, true, [] => .rfl
  | 0, false, [] => .rfl
  | 0, true, [_] => .rfl
  | 0, false, [_] => .rfl
  | 0, true, a :: b :: r => by
    have key : ∀ {A B A' B' : C} (M : A ⊗ B ⟶ A' ⊗ B') {R R' : C} (_ : R = R'),
        (α_ A B R).inv ≫ M ▷ R ≫ (α_ A' B' R).hom ≍
          (α_ A B R').inv ≫ M ▷ R' ≫ (α_ A' B' R').hom := by
      rintro A B A' B' M R _ rfl
      rfl
    exact key _ (rowObj_map S V f r)
  | 0, false, a :: b :: r => by
    have key : ∀ {A B A' B' : C} (M : A ⊗ B ⟶ A' ⊗ B') {R R' : C} (_ : R = R'),
        (α_ A B R).inv ≫ M ▷ R ≫ (α_ A' B' R).hom ≍
          (α_ A B R').inv ≫ M ▷ R' ≫ (α_ A' B' R').hom := by
      rintro A B A' B' M R _ rfl
      rfl
    exact key _ (rowObj_map S V f r)
  | _ + 1, _, [] => .rfl
  | i + 1, e, a :: r => by
    have key : ∀ (A : C) {R R' Q Q' : C} (_ : R = R') (_ : Q = Q') {x : R ⟶ Q} {x' : R' ⟶ Q'},
        x ≍ x' → A ◁ x ≍ A ◁ x' := by
      rintro A R _ Q _ rfl rfl x _ rfl
      rfl
    refine key _ (rowObj_map S V f r) ?_ (crossHom_rename i e r)
    rw [crossRow_rename]
    exact rowObj_map S V f _

/-- The morphism of a braid word on labels with other names. -/
theorem wordHom_rename {n : ℕ} : ∀ (w : List (Fin (n - 1) × Bool)) (r : List (G × ι)),
    wordHom S d V hV w (r.map (Prod.map id f)) ≍
      wordHom S (fun a => d (f a)) (fun a => V (f a)) (fun a => hV (f a)) w r
  | [], r => by
    have key : ∀ {R R' : C} (_ : R = R'), 𝟙 R ≍ 𝟙 R' := by
      rintro R _ rfl
      rfl
    exact key (rowObj_map S V f r)
  | a :: w, r => by
    have hr := wordRow_rename f d w r
    refine comp_heq (rowObj_map S V f r) ?_ ?_ (wordHom_rename w r) ?_
    · rw [hr]
      exact rowObj_map S V f _
    · show rowObj S V (crossRow d a.1.val a.2 (wordRow d w (r.map (Prod.map id f)))) = _
      rw [hr, crossRow_rename]
      exact rowObj_map S V f _
    · show crossHom S d V hV a.1.val a.2 (wordRow d w (r.map (Prod.map id f))) ≍ _
      rw [hr]
      exact crossHom_rename S f V d hV _ _ _

end Word

/-- Two rows side by side with other names. -/
theorem rowAppendIso_rename : ∀ r r' : List (G × ι),
    rowAppendIso S V (r.map (Prod.map id f)) (r'.map (Prod.map id f)) ≍
      rowAppendIso S (fun a => V (f a)) r r'
  | [], r' => by
    have key : ∀ {R R' : C} (_ : R = R'), (λ_ R).symm ≍ (λ_ R').symm := by
      rintro R _ rfl
      rfl
    exact key (rowObj_map S V f r')
  | a :: r, r' => by
    have key : ∀ (A : C) {R R' Q Q' T T' : C} (_ : R = R') (_ : Q = Q') (_ : T = T')
        {x : T ≅ R ⊗ Q} {x' : T' ≅ R' ⊗ Q'}, x ≍ x' →
        whiskerLeftIso A x ≪≫ (α_ A R Q).symm ≍ whiskerLeftIso A x' ≪≫ (α_ A R' Q').symm := by
      rintro A R _ Q _ T _ rfl rfl rfl x _ rfl
      rfl
    refine key _ (rowObj_map S V f r) (rowObj_map S V f r') ?_ (rowAppendIso_rename r r')
    show rowObj S V (r.map (Prod.map id f) ++ r'.map (Prod.map id f)) = _
    rw [← List.map_append]
    exact rowObj_map S V f (r ++ r')

/-- A moved row with other names. -/
theorem map_moveLabel_rename (g : G) (r : List (G × ι)) :
    (r.map (Prod.map id f)).map (moveLabel g) = (r.map (moveLabel g)).map (Prod.map id f) := by
  simp [Function.comp_def, moveLabel]

/-- The object of a moved row with other names. -/
theorem rowMoveIso_rename (g : G) : ∀ r : List (G × ι),
    rowMoveIso S V g (r.map (Prod.map id f)) ≍ rowMoveIso S (fun a => V (f a)) g r
  | [] => .rfl
  | a :: r => by
    have key : ∀ {A B : C} (m : A ≅ (S.action.F g).obj B) {R R' T T' : C} (_ : R = R') (_ : T = T')
        {x : T ≅ (S.action.F g).obj R} {x' : T' ≅ (S.action.F g).obj R'}, x ≍ x' →
        tensorIso m x ≪≫ Functor.Monoidal.μIso (S.action.F g) B R ≍
          tensorIso m x' ≪≫ Functor.Monoidal.μIso (S.action.F g) B R' := by
      rintro A B m R _ T _ rfl rfl x _ rfl
      rfl
    refine key _ (rowObj_map S V f r) ?_ (rowMoveIso_rename g r)
    rw [map_moveLabel_rename]
    exact rowObj_map S V f _

section Layer

variable {m : ℕ} {inputs outputs : Fin m → List (G × ι)} {shift : Fin m → G}

/-- The row above a level of coupons with other names. -/
theorem layerTop_rename : ∀ segs : List (Fin m ⊕ (G × ι)),
    layerTop (fun c => (inputs c).map (Prod.map id f)) shift
        (segs.map (Sum.map id (Prod.map id f))) =
      (layerTop inputs shift segs).map (Prod.map id f)
  | [] => rfl
  | .inl c :: r => by
    simp only [List.map_cons, Sum.map_inl, id_eq, layerTop, List.map_append, layerTop_rename r,
      map_moveLabel_rename]
  | .inr _ :: r => by
    simp only [List.map_cons, Sum.map_inr, layerTop, List.map_append, List.map_nil,
      layerTop_rename r]

/-- The row below a level of coupons with other names. -/
theorem layerBottom_rename : ∀ segs : List (Fin m ⊕ (G × ι)),
    layerBottom (fun c => (outputs c).map (Prod.map id f)) shift
        (segs.map (Sum.map id (Prod.map id f))) =
      (layerBottom outputs shift segs).map (Prod.map id f)
  | [] => rfl
  | .inl c :: r => by
    simp only [List.map_cons, Sum.map_inl, id_eq, layerBottom, List.map_append,
      layerBottom_rename r, map_moveLabel_rename]
  | .inr _ :: r => by
    simp only [List.map_cons, Sum.map_inr, layerBottom, List.map_append, List.map_nil,
      layerBottom_rename r]

variable {g : ∀ c, rowObj S (fun a => V (f a)) (inputs c) ⟶ rowObj S (fun a => V (f a)) (outputs c)}
  {g' : ∀ c, rowObj S V ((inputs c).map (Prod.map id f)) ⟶
    rowObj S V ((outputs c).map (Prod.map id f))}

/-- The morphism of a level of coupons with other names. -/
theorem layerHom_rename (hg : ∀ c, g' c ≍ g c) : ∀ segs : List (Fin m ⊕ (G × ι)),
    layerHom S V (fun c => (inputs c).map (Prod.map id f))
        (fun c => (outputs c).map (Prod.map id f)) shift g'
        (segs.map (Sum.map id (Prod.map id f))) ≍
      layerHom S (fun a => V (f a)) inputs outputs shift g segs
  | [] => .rfl
  | .inl c :: r => by
    have ht := layerTop_rename (inputs := inputs) (shift := shift) f r
    have hb := layerBottom_rename (outputs := outputs) (shift := shift) f r
    have hm := fun l : List (G × ι) => map_moveLabel_rename f (shift c) l
    have ho := fun l : List (G × ι) => rowObj_map S V f l
    have hF : ∀ {A A' : C} (_ : A = A'),
        (S.action.F (shift c)).obj A = (S.action.F (shift c)).obj A' := fun h => congrArg _ h
    have hmap : ∀ {A A' B B' : C} (_ : A = A') (_ : B = B') {x : A ⟶ B} {x' : A' ⟶ B'}, x ≍ x' →
        (S.action.F (shift c)).map x ≍ (S.action.F (shift c)).map x' := by
      rintro A _ B _ rfl rfl x _ rfl
      rfl
    have e : ∀ l : List (G × ι), rowObj S V ((l.map (Prod.map id f)).map (moveLabel (shift c))) =
        rowObj S (fun a => V (f a)) (l.map (moveLabel (shift c))) := fun l => by rw [hm, ho]
    have et : rowObj S V (layerTop (fun c => (inputs c).map (Prod.map id f)) shift
        (r.map (Sum.map id (Prod.map id f)))) =
        rowObj S (fun a => V (f a)) (layerTop inputs shift r) := by rw [ht, ho]
    have eb : rowObj S V (layerBottom (fun c => (outputs c).map (Prod.map id f)) shift
        (r.map (Sum.map id (Prod.map id f)))) =
        rowObj S (fun a => V (f a)) (layerBottom outputs shift r) := by rw [hb, ho]
    have at' : ∀ {l l' q : List (G × ι)} {q' : List (G × ι')} (_ : q' = q.map (Prod.map id f)),
        rowAppendIso S V ((l.map (Prod.map id f)).map (moveLabel (shift c))) q' ≍
          rowAppendIso S (fun a => V (f a)) (l.map (moveLabel (shift c))) q := by
      rintro l l' q _ rfl
      rw [hm]
      exact rowAppendIso_rename S f V _ _
    have ea : ∀ {l q : List (G × ι)} {q' : List (G × ι')} (_ : q' = q.map (Prod.map id f)),
        rowObj S V ((l.map (Prod.map id f)).map (moveLabel (shift c)) ++ q') =
          rowObj S (fun a => V (f a)) (l.map (moveLabel (shift c)) ++ q) := by
      rintro l q _ rfl
      rw [hm, ← List.map_append, ho]
    refine comp_heq (ea ht) (congrArg₂ _ (e _) et) (ea hb)
      (iso_hom_heq (ea ht) (congrArg₂ _ (e _) et) (at' (l' := []) ht)) ?_
    refine comp_heq (congrArg₂ _ (e _) et) (congrArg₂ _ (e _) eb) (ea hb) ?_
      (iso_inv_heq (ea hb) (congrArg₂ _ (e _) eb) (at' (l' := []) hb))
    refine tensorHom_heq (e _) (e _) et eb ?_ (layerHom_rename hg r)
    refine comp_heq (e _) (hF (ho _)) (e _)
      (iso_hom_heq (e _) (hF (ho _)) (rowMoveIso_rename S f V _ _)) ?_
    exact comp_heq (hF (ho _)) (hF (ho _)) (e _) (hmap (ho _) (ho _) (hg c))
      (iso_inv_heq (e _) (hF (ho _)) (rowMoveIso_rename S f V _ _))
  | .inr a :: r => by
    have ht := layerTop_rename (inputs := inputs) (shift := shift) f r
    have hb := layerBottom_rename (outputs := outputs) (shift := shift) f r
    have ho := fun l : List (G × ι) => rowObj_map S V f l
    have et : rowObj S V (layerTop (fun c => (inputs c).map (Prod.map id f)) shift
        (r.map (Sum.map id (Prod.map id f)))) =
        rowObj S (fun a => V (f a)) (layerTop inputs shift r) := by rw [ht, ho]
    have eb : rowObj S V (layerBottom (fun c => (outputs c).map (Prod.map id f)) shift
        (r.map (Sum.map id (Prod.map id f)))) =
        rowObj S (fun a => V (f a)) (layerBottom outputs shift r) := by rw [hb, ho]
    have at' : ∀ {q : List (G × ι)} {q' : List (G × ι')} (_ : q' = q.map (Prod.map id f)),
        rowAppendIso S V [Prod.map id f a] q' ≍ rowAppendIso S (fun a => V (f a)) [a] q := by
      rintro q _ rfl
      exact rowAppendIso_rename S f V [a] q
    have ea : ∀ {q : List (G × ι)} {q' : List (G × ι')} (_ : q' = q.map (Prod.map id f)),
        rowObj S V ([Prod.map id f a] ++ q') = rowObj S (fun a => V (f a)) ([a] ++ q) := by
      rintro q _ rfl
      exact ho (a :: q)
    have e : rowObj S V [Prod.map id f a] = rowObj S (fun a => V (f a)) [a] := rfl
    refine comp_heq (ea ht) (congrArg₂ _ e et) (ea hb)
      (iso_hom_heq (ea ht) (congrArg₂ _ e et) (at' ht)) ?_
    refine comp_heq (congrArg₂ _ e et) (congrArg₂ _ e eb) (ea hb) ?_
      (iso_inv_heq (ea hb) (congrArg₂ _ e eb) (at' hb))
    exact tensorHom_heq e e et eb .rfl (layerHom_rename hg r)

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- **The invariant of a closed braid with coupons does not depend on the names of its labels.** -/
theorem couponBraidTrace_rename (d : ι' → G) (hV : ∀ a, S.grading.component (d a) (V a))
    (hg : ∀ c, g' c ≍ g c) {n : ℕ} (w : List (Fin (n - 1) × Bool)) (segs : List (Fin m ⊕ (G × ι)))
    (h : wordRow (fun a => d (f a)) w (layerBottom outputs shift segs) = layerTop inputs shift segs)
    (h' : wordRow d w (layerBottom (fun c => (outputs c).map (Prod.map id f)) shift
        (segs.map (Sum.map id (Prod.map id f)))) =
      layerTop (fun c => (inputs c).map (Prod.map id f)) shift
        (segs.map (Sum.map id (Prod.map id f)))) :
    couponBraidTrace S V (fun c => (inputs c).map (Prod.map id f))
        (fun c => (outputs c).map (Prod.map id f)) shift g' d hV w
        (segs.map (Sum.map id (Prod.map id f))) h' =
      couponBraidTrace S (fun a => V (f a)) inputs outputs shift g (fun a => d (f a))
        (fun a => hV (f a)) w segs h := by
  have ht := layerTop_rename (inputs := inputs) (shift := shift) f segs
  have hb := layerBottom_rename (outputs := outputs) (shift := shift) f segs
  have et := (congrArg (rowObj S V) ht).trans (rowObj_map S V f (layerTop inputs shift segs))
  have eb := (congrArg (rowObj S V) hb).trans (rowObj_map S V f (layerBottom outputs shift segs))
  have hw : ∀ {q : List (G × ι')}, q = (layerBottom outputs shift segs).map (Prod.map id f) →
      wordHom S d V hV w q ≍ wordHom S (fun a => d (f a)) (fun a => V (f a)) (fun a => hV (f a)) w
        (layerBottom outputs shift segs) := by
    rintro _ rfl
    exact wordHom_rename S f V d hV w _
  have e : ∀ {A B A' B' : C} (p : A = B) (q : A' = B') (_ : A = A'), eqToHom p ≍ eqToHom q := by
    rintro A _ _ _ rfl rfl rfl
    rfl
  have key : ∀ {A A' : C} (_ : A = A') {x : A ⟶ A} {x' : A' ⟶ A'}, x ≍ x' →
      PivotalCategoryB.scalarTrace k x = PivotalCategoryB.scalarTrace k x' := by
    rintro A _ rfl x _ rfl
    rfl
  have ew := (congrArg (rowObj S V) h').trans (et.trans (congrArg (rowObj S _) h).symm)
  refine key eb (comp_heq eb ew eb (hw hb) (comp_heq ew et eb (e _ _ ew) ?_))
  exact layerHom_rename S f V hg segs

omit f V in
/-- The invariants of closed braids with coupons that differ in the names of the labels agree. -/
theorem couponBraidTrace_eq {ι ι' : Type} (f : ι → ι') {V : ι → C}
    {V' : ι' → C} (hV : ∀ a, V a = V' (f a)) {d : ι → G} {d' : ι' → G} (hd : ∀ a, d a = d' (f a))
    {q : ℕ} {inputs outputs : Fin q → List (G × ι)} {inputs' outputs' : Fin q → List (G × ι')}
    (hi : ∀ c, (inputs c).map (Prod.map id f) = inputs' c)
    (ho : ∀ c, (outputs c).map (Prod.map id f) = outputs' c) {shift : Fin q → G}
    {g : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c)}
    {g' : ∀ c, rowObj S V' (inputs' c) ⟶ rowObj S V' (outputs' c)} (hg : ∀ c, g' c ≍ g c)
    (hc : ∀ a, S.grading.component (d a) (V a)) (hc' : ∀ a, S.grading.component (d' a) (V' a))
    {n : ℕ} (w : List (Fin (n - 1) × Bool)) {segs : List (Fin q ⊕ (G × ι))}
    {segs' : List (Fin q ⊕ (G × ι'))} (hs : segs.map (Sum.map id (Prod.map id f)) = segs')
    (h : wordRow d w (layerBottom outputs shift segs) = layerTop inputs shift segs)
    (h' : wordRow d' w (layerBottom outputs' shift segs') = layerTop inputs' shift segs') :
    couponBraidTrace S V' inputs' outputs' shift g' d' hc' w segs' h' =
      couponBraidTrace S V inputs outputs shift g d hc w segs h := by
  obtain rfl : V = fun a => V' (f a) := funext hV
  obtain rfl : d = fun a => d' (f a) := funext hd
  obtain rfl : (fun c => (inputs c).map (Prod.map id f)) = inputs' := funext hi
  obtain rfl : (fun c => (outputs c).map (Prod.map id f)) = outputs' := funext ho
  subst hs
  exact couponBraidTrace_rename S f V' d' hc' hg w segs h h'

end Layer

end FurtherTheory.GraphHQFT

end
