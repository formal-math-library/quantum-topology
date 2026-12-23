/-
Drawings of graphs on the sphere, cut open at a strand of a row.
-/
import Canon.RelativeModular.Spherical.ModifiedSixJ

/-!
# Cutting a row of a drawing at a strand

A drawing of a coloured graph on the sphere is split by a row into two parts, which give an
endomorphism `E` of the object of the row. Cut open at a strand of the row, the graph is what `E`
becomes when the strands on the left of this strand are closed on the left and those on its right
on the right.

## Main results

* `GraphCut.cutRow_left`, `GraphCut.cutRow_right`: a part of the drawing on one side of the strand
  may be carried round, from above the row to below it.
* `GraphCut.cutRow_among`: the strands on both sides of a part of the row may be closed before the
  row is cut at a strand of this part.
* `GraphCut.close_comp_left`, `GraphCut.close_comp_right`: a part of the drawing between the
  strands that are closed.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe v u

namespace FurtherTheory.GraphCut

open PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The object of a row. -/
abbrev rowOf (a : List (C × Bool)) : C :=
  rowObj (endRow id a)

/-- The object of two rows side by side. -/
def joinIso (a b : List (C × Bool)) : rowOf (a ++ b) ≅ rowOf a ⊗ rowOf b :=
  eqToIso (congrArg rowObj List.map_append) ≪≫ rowAppend (endRow id a) (endRow id b)

/-- The object of a row with a first end. -/
def consIso (e : C × Bool) (a : List (C × Bool)) : rowOf (e :: a) ≅ signedEnd id e ⊗ rowOf a :=
  rowAppend [signedEnd id e] (endRow id a)

/-- The object of a row, as the product of the three parts at a strand. -/
def cutIso (b : List (C × Bool)) (e : C × Bool) (a : List (C × Bool)) :
    rowOf (b ++ e :: a) ≅ rowOf b ⊗ (signedEnd id e ⊗ rowOf a) :=
  joinIso b (e :: a) ≪≫ whiskerLeftIso _ (consIso e a)

omit [RightRigidCategory C] in
private theorem rowAppend_assoc_of_eq {a b c l m t : List C} (hl : l = a ++ b) (hm : m = b ++ c)
    (ht : t = l ++ c) (ht' : t = a ++ m) :
    (eqToHom (congrArg rowObj ht) ≫ (rowAppend l c).hom) ≫
        (eqToHom (congrArg rowObj hl) ≫ (rowAppend a b).hom) ▷ rowObj c =
      eqToHom (congrArg rowObj ht') ≫ (rowAppend a m).hom ≫
        rowObj a ◁ (eqToHom (congrArg rowObj hm) ≫ (rowAppend b c).hom) ≫ (α_ _ _ _).inv := by
  subst hl hm ht
  simpa using rowAppend_assoc a b c

/-- The isomorphisms of rows side by side are associative. -/
theorem joinIso_assoc (a b c : List (C × Bool)) :
    (joinIso (a ++ b) c).hom ≫ (joinIso a b).hom ▷ rowOf c =
      eqToHom (congrArg rowOf (List.append_assoc a b c)) ≫
        (joinIso a (b ++ c)).hom ≫ rowOf a ◁ (joinIso b c).hom ≫ (α_ _ _ _).inv := by
  have h := rowAppend_assoc_of_eq (List.map_append : endRow id (a ++ b) = _)
    (List.map_append : endRow id (b ++ c) = _) (List.map_append : endRow id (a ++ b ++ c) = _)
    (by simp)
  simpa [joinIso] using h

/-- A row of one end before another row. -/
theorem joinIso_singleton (e : C × Bool) (a : List (C × Bool)) : joinIso [e] a = consIso e a :=
  Iso.ext (Category.id_comp _)

/-- The first end of a row that has a second row on its right. -/
theorem consIso_append (e : C × Bool) (b c : List (C × Bool)) :
    (joinIso (e :: b) c).hom ≫ (consIso e b).hom ▷ rowOf c =
      (consIso e (b ++ c)).hom ≫ signedEnd id e ◁ (joinIso b c).hom ≫ (α_ _ _ _).inv := by
  have h := joinIso_assoc [e] b c
  rw [joinIso_singleton, joinIso_singleton] at h
  exact h.trans (Category.id_comp _)

/-- The three parts of a row at a strand when the part on the left consists of two rows. -/
theorem cutIso_append_left (p c : List (C × Bool)) (e : C × Bool) (a : List (C × Bool)) :
    cutIso (p ++ c) e a ≪≫ whiskerRightIso (joinIso p c) _ ≪≫ α_ _ _ _ =
      eqToIso (congrArg rowOf (List.append_assoc p c (e :: a))) ≪≫
        joinIso p (c ++ e :: a) ≪≫ whiskerLeftIso (rowOf p) (cutIso c e a) := by
  ext
  have h := joinIso_assoc p c (e :: a)
  simp only [cutIso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    eqToIso.hom, MonoidalCategory.whiskerLeft_comp]
  rw [whisker_exchange_assoc, reassoc_of% h]
  simp

/-- The three parts of a row at a strand when the part on the right consists of two rows. -/
theorem cutIso_append_right (b : List (C × Bool)) (e : C × Bool) (c q : List (C × Bool)) :
    cutIso b e (c ++ q) ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (joinIso c q)) =
      eqToIso (congrArg rowOf (List.append_assoc b (e :: c) q)).symm ≪≫
        joinIso (b ++ e :: c) q ≪≫ whiskerRightIso (cutIso b e c) (rowOf q) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ (α_ _ _ _) := by
  ext
  have h := joinIso_assoc b (e :: c) q
  have h' := congrArg (fun t => rowOf b ◁ t) (consIso_append e c q)
  simp only [MonoidalCategory.whiskerLeft_comp] at h'
  simp only [cutIso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    eqToIso.hom, comp_whiskerRight]
  rw [reassoc_of% h]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, whisker_assoc, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [reassoc_of% h']
  simp

variable [PivotalCategoryB C]

/-- An endomorphism of the object of a row, cut open at one strand. -/
def cutRow (b : List (C × Bool)) (e : C × Bool) (a : List (C × Bool))
    (E : rowOf (b ++ e :: a) ⟶ rowOf (b ++ e :: a)) : signedEnd id e ⟶ signedEnd id e :=
  ptrRight (rowOf a) (ptrLeft (rowOf b) ((cutIso b e a).inv ≫ E ≫ (cutIso b e a).hom))

/-- A morphism between rows with the strands `p` on its left closed. -/
def closeLeftRow (p : List (C × Bool)) {a a' : List (C × Bool)}
    (E : rowOf (p ++ a) ⟶ rowOf (p ++ a')) : rowOf a ⟶ rowOf a' :=
  ptrLeft (rowOf p) ((joinIso p a).inv ≫ E ≫ (joinIso p a').hom)

/-- A morphism between rows with the strands `q` on its right closed. -/
def closeRightRow (q : List (C × Bool)) {a a' : List (C × Bool)}
    (E : rowOf (a ++ q) ⟶ rowOf (a' ++ q)) : rowOf a ⟶ rowOf a' :=
  ptrRight (rowOf q) ((joinIso a q).inv ≫ E ≫ (joinIso a' q).hom)

/-- A left partial trace over isomorphic objects. -/
theorem ptrLeft_iso {X X' T T' : C} (j : X ≅ X') (f : X ⊗ T ⟶ X ⊗ T') :
    ptrLeft X f = ptrLeft X' (j.inv ▷ T ≫ f ≫ j.hom ▷ T') := by
  simpa using ptrLeft_cyclic X j.hom (j.inv ▷ T ≫ f)

/-- A right partial trace over isomorphic objects. -/
theorem ptrRight_iso {X X' T T' : C} (j : X ≅ X') (f : T ⊗ X ⟶ T' ⊗ X) :
    ptrRight X f = ptrRight X' (T ◁ j.inv ≫ f ≫ T' ◁ j.hom) := by
  simpa using ptrRight_cyclic X j.hom (T ◁ j.inv ≫ f)

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
private theorem conj_of_eq {R R' S : C} (i : R ≅ S) (i' : R' ≅ S) (t : R ≅ R') (h : i = t ≪≫ i')
    (E : R' ⟶ R') : i.inv ≫ (t.hom ≫ E ≫ t.inv) ≫ i.hom = i'.inv ≫ E ≫ i'.hom := by
  subst h
  simp

/-- The first strands of a row may be closed before the row is cut. -/
theorem cutRow_append_left (p c : List (C × Bool)) (e : C × Bool) (a : List (C × Bool))
    (E : rowOf (p ++ (c ++ e :: a)) ⟶ rowOf (p ++ (c ++ e :: a))) :
    cutRow (p ++ c) e a (eqToHom (congrArg rowOf (List.append_assoc p c (e :: a))) ≫ E ≫
        eqToHom (congrArg rowOf (List.append_assoc p c (e :: a)).symm)) =
      cutRow c e a (closeLeftRow p E) := by
  refine congrArg (ptrRight (rowOf a)) ?_
  rw [ptrLeft_iso (joinIso p c), ptrLeft_tensor]
  refine congrArg (ptrLeft (rowOf c)) ?_
  have h := conj_of_eq _ _ _ (cutIso_append_left p c e a) E
  simp only [Iso.trans_inv, Iso.trans_hom, whiskerRightIso_inv, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerLeftIso_hom, Category.assoc, eqToIso.hom, eqToIso.inv] at h ⊢
  rw [h, closeLeftRow, ← ptrLeft_comp_right, ← ptrLeft_comp_left]
  simp

/-- The last strands of a row may be closed before the row is cut. -/
theorem cutRow_append_right (b : List (C × Bool)) (e : C × Bool) (c q : List (C × Bool))
    (E : rowOf (b ++ e :: c ++ q) ⟶ rowOf (b ++ e :: c ++ q)) :
    cutRow b e (c ++ q) (eqToHom (congrArg rowOf (List.append_assoc b (e :: c) q)).symm ≫ E ≫
        eqToHom (congrArg rowOf (List.append_assoc b (e :: c) q))) =
      cutRow b e c (closeRightRow q E) := by
  rw [cutRow, ptrRight_iso (joinIso c q), ptrRight_tensor, cutRow]
  refine congrArg (ptrRight (rowOf c)) ?_
  have h := conj_of_eq _ _ _ (cutIso_append_right b e c q) E
  simp only [Iso.trans_inv, Iso.trans_hom, whiskerRightIso_inv, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerLeftIso_hom, Category.assoc, eqToIso.hom, eqToIso.inv] at h
  rw [← ptrLeft_comp_right, ← ptrLeft_comp_left, ← ptrLeft_comp_right, ← ptrLeft_comp_left,
    ← ptrLeft_ptrRight]
  refine congrArg (ptrLeft (rowOf b)) ?_
  rw [closeRightRow, ← ptrRight_comp_right, ← ptrRight_comp_left]
  refine congrArg (ptrRight (rowOf q)) ?_
  have h' := congrArg (fun t => (α_ (rowOf b) (signedEnd id e ⊗ rowOf c) (rowOf q)).hom ≫
    rowOf b ◁ (α_ (signedEnd id e) (rowOf c) (rowOf q)).hom ≫ t ≫
      rowOf b ◁ (α_ (signedEnd id e) (rowOf c) (rowOf q)).inv ≫
        (α_ (rowOf b) (signedEnd id e ⊗ rowOf c) (rowOf q)).inv) h
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id,
    ← MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_id,
    Category.id_comp] using h'

private theorem closeLeftRow_congr (p : List (C × Bool)) {a a' : List (C × Bool)} (h : a = a')
    (E : rowOf (p ++ a') ⟶ rowOf (p ++ a')) :
    closeLeftRow p (eqToHom (congrArg (fun t => rowOf (p ++ t)) h) ≫ E ≫
      eqToHom (congrArg (fun t => rowOf (p ++ t)) h.symm)) =
      eqToHom (congrArg rowOf h) ≫ closeLeftRow p E ≫ eqToHom (congrArg rowOf h.symm) := by
  subst h
  simp

/-- For a row that is cut at a strand of its middle part `c`, the strands on both sides of this
part may be closed before. -/
theorem cutRow_among {p c q b a : List (C × Bool)} {e : C × Bool} (hc : c = b ++ e :: a)
    (h : (p ++ b) ++ e :: (a ++ q) = p ++ (c ++ q))
    (E : rowOf (p ++ (c ++ q)) ⟶ rowOf (p ++ (c ++ q))) :
    cutRow (p ++ b) e (a ++ q) (eqToHom (congrArg rowOf h) ≫ E ≫ eqToHom (congrArg rowOf h.symm)) =
      cutRow b e a (eqToHom (congrArg rowOf hc.symm) ≫ closeRightRow q (closeLeftRow p E) ≫
        eqToHom (congrArg rowOf hc)) := by
  subst hc
  have h₁ := cutRow_append_left p b e (a ++ q)
    (eqToHom (congrArg (fun t => rowOf (p ++ t)) (List.append_assoc b (e :: a) q).symm) ≫ E ≫
      eqToHom (congrArg (fun t => rowOf (p ++ t)) (List.append_assoc b (e :: a) q)))
  rw [closeLeftRow_congr p (List.append_assoc b (e :: a) q).symm E] at h₁
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at h₁
  refine h₁.trans ((cutRow_append_right b e a q (closeLeftRow p E)).trans ?_)
  simp

/-- The morphism of a part of a drawing with the strands `p` on its left. -/
theorem map_leftStrands (p : List (C × Bool)) {a a' : List (C × Bool)}
    (m : drawingRow (graphCoupons C) a ⟶ drawingRow (graphCoupons C) a') :
    (denote (graphCoupons C)).map ((leftStrands p).map m) =
      (joinIso p a).hom ≫ rowOf p ◁ (denote (graphCoupons C)).map m ≫ (joinIso p a').inv :=
  denote_map_leftStrands p m

/-- The morphism of a part of a drawing with the strands `q` on its right. -/
theorem map_rightStrands (q : List (C × Bool)) {a a' : List (C × Bool)}
    (m : drawingRow (graphCoupons C) a ⟶ drawingRow (graphCoupons C) a') :
    (denote (graphCoupons C)).map ((rightStrands q).map m) =
      (joinIso a q).hom ≫ (denote (graphCoupons C)).map m ▷ rowOf q ≫ (joinIso a' q).inv :=
  denote_map_rightStrands q m

/-- The morphism of a part of a drawing between the strands `p` and `q`. -/
theorem map_among (p q : List (C × Bool)) {a a' : List (C × Bool)}
    (m : drawingRow (graphCoupons C) a ⟶ drawingRow (graphCoupons C) a') :
    (denote (graphCoupons C)).map ((leftStrands p).map ((rightStrands q).map m)) =
      (joinIso p (a ++ q)).hom ≫ rowOf p ◁ ((joinIso a q).hom ≫
        (denote (graphCoupons C)).map m ▷ rowOf q ≫ (joinIso a' q).inv) ≫
          (joinIso p (a' ++ q)).inv :=
  (map_leftStrands p ((rightStrands q).map m)).trans
    (congrArg (fun t => (joinIso p (a ++ q)).hom ≫ rowOf p ◁ t ≫ (joinIso p (a' ++ q)).inv)
      (map_rightStrands q m))

/-- A part between the strands `p` and `q`, followed by a morphism, with these strands closed. -/
theorem close_comp_left (p q : List (C × Bool)) {a a' a'' : List (C × Bool)}
    (m : rowOf a ⟶ rowOf a') (G : rowOf (p ++ (a' ++ q)) ⟶ rowOf (p ++ (a'' ++ q))) :
    closeRightRow q (closeLeftRow p (((joinIso p (a ++ q)).hom ≫ rowOf p ◁
        ((joinIso a q).hom ≫ m ▷ rowOf q ≫ (joinIso a' q).inv) ≫ (joinIso p (a' ++ q)).inv) ≫ G)) =
      m ≫ closeRightRow q (closeLeftRow p G) := by
  have h₁ : closeLeftRow p (((joinIso p (a ++ q)).hom ≫ rowOf p ◁
        ((joinIso a q).hom ≫ m ▷ rowOf q ≫ (joinIso a' q).inv) ≫ (joinIso p (a' ++ q)).inv) ≫ G) =
      ((joinIso a q).hom ≫ m ▷ rowOf q ≫ (joinIso a' q).inv) ≫ closeLeftRow p G := by
    rw [closeLeftRow, closeLeftRow, ← ptrLeft_comp_left]
    simp
  rw [h₁, closeRightRow, closeRightRow, ← ptrRight_comp_left]
  simp

/-- A morphism, followed by a part between the strands `p` and `q`, with these strands closed. -/
theorem close_comp_right (p q : List (C × Bool)) {a a' a'' : List (C × Bool)}
    (m : rowOf a' ⟶ rowOf a'') (G : rowOf (p ++ (a ++ q)) ⟶ rowOf (p ++ (a' ++ q))) :
    closeRightRow q (closeLeftRow p (G ≫ ((joinIso p (a' ++ q)).hom ≫ rowOf p ◁
        ((joinIso a' q).hom ≫ m ▷ rowOf q ≫ (joinIso a'' q).inv) ≫ (joinIso p (a'' ++ q)).inv))) =
      closeRightRow q (closeLeftRow p G) ≫ m := by
  have h₁ : closeLeftRow p (G ≫ ((joinIso p (a' ++ q)).hom ≫ rowOf p ◁
        ((joinIso a' q).hom ≫ m ▷ rowOf q ≫ (joinIso a'' q).inv) ≫ (joinIso p (a'' ++ q)).inv)) =
      closeLeftRow p G ≫ ((joinIso a' q).hom ≫ m ▷ rowOf q ≫ (joinIso a'' q).inv) := by
    rw [closeLeftRow, closeLeftRow, ← ptrLeft_comp_right]
    simp
  rw [h₁, closeRightRow, closeRightRow, ← ptrRight_comp_right]
  simp

attribute [local instance] leftDualPairing

/-- The left partial trace over the unit object. -/
theorem ptrLeft_unit {T T' : C} (f : 𝟙_ C ⊗ T ⟶ 𝟙_ C ⊗ T') :
    ptrLeft (𝟙_ C) f = (λ_ T).inv ≫ f ≫ (λ_ T').hom := by
  rw [ptrLeft, ← Pivotal.leftPartialTrace_eq_of_matesAgree (𝟙_ C) (𝟙_ C) _ matesAgree_id_unit]
  dsimp only [Pivotal.leftPartialTrace]
  change (λ_ T).inv ≫ (ρ_ (𝟙_ C)).inv ▷ T ≫ (α_ (𝟙_ C) (𝟙_ C) T).hom ≫ 𝟙_ C ◁ f ≫
    (α_ (𝟙_ C) (𝟙_ C) T').inv ≫ (ρ_ (𝟙_ C)).hom ▷ T' ≫ (λ_ T').hom = _
  monoidal

/-- The right partial trace over the unit object. -/
theorem ptrRight_unit {T T' : C} (f : T ⊗ 𝟙_ C ⟶ T' ⊗ 𝟙_ C) :
    ptrRight (𝟙_ C) f = (ρ_ T).inv ≫ f ≫ (ρ_ T').hom := by
  rw [ptrRight, ← Pivotal.rightPartialTrace_eq_of_matesAgree (𝟙_ C) (𝟙_ C) _ matesAgree_id_unit]
  dsimp only [Pivotal.rightPartialTrace]
  change (ρ_ T).inv ≫ T ◁ (ρ_ (𝟙_ C)).inv ≫ (α_ T (𝟙_ C) (𝟙_ C)).inv ≫ f ▷ 𝟙_ C ≫
    (α_ T' (𝟙_ C) (𝟙_ C)).hom ≫ T' ◁ (ρ_ (𝟙_ C)).hom ≫ (ρ_ T').hom = _
  monoidal

omit [RightRigidCategory C] [PivotalCategoryB C] in
private theorem leftUnitor_conj {R T : C} (l : R ≅ 𝟙_ C ⊗ R) (hl : l = (λ_ R).symm) (s : R ≅ T)
    (E : R ⟶ R) : (λ_ T).inv ≫ ((l ≪≫ whiskerLeftIso (𝟙_ C) s).inv ≫ E ≫
      (l ≪≫ whiskerLeftIso (𝟙_ C) s).hom) ≫ (λ_ T).hom = s.inv ≫ E ≫ s.hom := by
  subst hl
  simp

/-- The cut at the first strand of a row. -/
theorem cutRow_nil (e : C × Bool) (a : List (C × Bool)) (E : rowOf (e :: a) ⟶ rowOf (e :: a)) :
    cutRow [] e a E = ptrRight (rowOf a) ((consIso e a).inv ≫ E ≫ (consIso e a).hom) :=
  congrArg (ptrRight (rowOf a)) ((ptrLeft_unit _).trans
    (leftUnitor_conj (joinIso [] (e :: a)) (Iso.ext (Category.id_comp _)) (consIso e a) E))

/-- The first strand may be closed before a row is cut at a later one. -/
theorem cutRow_cons (e₀ e : C × Bool) (b a : List (C × Bool))
    (E : rowOf (e₀ :: (b ++ e :: a)) ⟶ rowOf (e₀ :: (b ++ e :: a))) :
    cutRow (e₀ :: b) e a E = cutRow b e a
      (ptrLeft (signedEnd id e₀) ((consIso e₀ _).inv ≫ E ≫ (consIso e₀ _).hom)) := by
  refine Eq.trans ?_ ((cutRow_append_left [e₀] b e a E).trans ?_)
  · exact congrArg (cutRow (e₀ :: b) e a) ((Category.id_comp _).trans (Category.comp_id _)).symm
  · refine congrArg (cutRow b e a) ?_
    rw [closeLeftRow, joinIso_singleton]
    rfl

omit [RightRigidCategory C] [PivotalCategoryB C] in
private theorem whiskerLeft_conj {R R' X T T' V Y Y' : C} (l : R ≅ X ⊗ T) (l' : R' ≅ X ⊗ T')
    (t : T ≅ V ⊗ Y) (t' : T' ≅ V ⊗ Y') (n : Y ⟶ Y') :
    l.hom ≫ X ◁ (t.hom ≫ V ◁ n ≫ t'.inv) ≫ l'.inv =
      (l ≪≫ whiskerLeftIso X t).hom ≫ X ◁ (V ◁ n) ≫ (l' ≪≫ whiskerLeftIso X t').inv := by
  simp

private theorem ptrLeft_slide {R R' X X' T T₂ : C} (r : R ≅ X ⊗ T) (r' : R' ≅ X' ⊗ T) (s : T ≅ T₂)
    (m : X ⟶ X') (G : R' ⟶ R) :
    ptrLeft X ((r ≪≫ whiskerLeftIso X s).inv ≫ ((r.hom ≫ m ▷ T ≫ r'.inv) ≫ G) ≫
        (r ≪≫ whiskerLeftIso X s).hom) =
      ptrLeft X' ((r' ≪≫ whiskerLeftIso X' s).inv ≫ (G ≫ (r.hom ≫ m ▷ T ≫ r'.inv)) ≫
        (r' ≪≫ whiskerLeftIso X' s).hom) := by
  have h := ptrLeft_cyclic X m
    ((r' ≪≫ whiskerLeftIso X' s).inv ≫ G ≫ (r ≪≫ whiskerLeftIso X s).hom)
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    Category.assoc, Iso.inv_hom_id_assoc, ← whisker_exchange_assoc, whisker_exchange] at h ⊢
  exact h

private theorem ptrRight_slide {R R' X V Y Y' : C} (r : R ≅ X ⊗ (V ⊗ Y)) (r' : R' ≅ X ⊗ (V ⊗ Y'))
    (n : Y ⟶ Y') (G : R' ⟶ R) :
    ptrRight Y (ptrLeft X (r.inv ≫ ((r.hom ≫ X ◁ (V ◁ n) ≫ r'.inv) ≫ G) ≫ r.hom)) =
      ptrRight Y' (ptrLeft X (r'.inv ≫ (G ≫ (r.hom ≫ X ◁ (V ◁ n) ≫ r'.inv)) ≫ r'.hom)) := by
  have h := ptrRight_cyclic Y n (ptrLeft X (r'.inv ≫ G ≫ r.hom))
  rw [← ptrLeft_comp_left, ← ptrLeft_comp_right] at h
  simpa using h

/-- A part on the left of the strand at which a row is cut may be carried round. -/
theorem cutRow_left {b b' a : List (C × Bool)} {e : C × Bool}
    (m : drawingRow (graphCoupons C) b ⟶ drawingRow (graphCoupons C) b')
    (G : rowOf (b' ++ e :: a) ⟶ rowOf (b ++ e :: a)) :
    cutRow b e a ((denote (graphCoupons C)).map ((rightStrands (e :: a)).map m) ≫ G) =
      cutRow b' e a (G ≫ (denote (graphCoupons C)).map ((rightStrands (e :: a)).map m)) := by
  have hm := map_rightStrands (e :: a) m
  refine (congrArg (fun t => cutRow b e a (t ≫ G)) hm).trans
    (Eq.trans ?_ (congrArg (fun t => cutRow b' e a (G ≫ t)) hm).symm)
  exact congrArg (ptrRight (rowOf a)) (ptrLeft_slide (joinIso b (e :: a)) (joinIso b' (e :: a))
    (consIso e a) ((denote (graphCoupons C)).map m) G)

/-- A part on the right of the strand at which a row is cut may be carried round. -/
theorem cutRow_right {b a a' : List (C × Bool)} {e : C × Bool}
    (m : drawingRow (graphCoupons C) a ⟶ drawingRow (graphCoupons C) a')
    (G : rowOf (b ++ e :: a') ⟶ rowOf (b ++ e :: a)) :
    cutRow b e a ((denote (graphCoupons C)).map
        ((leftStrands b).map ((leftStrands [e]).map m)) ≫ G) =
      cutRow b e a' (G ≫ (denote (graphCoupons C)).map
        ((leftStrands b).map ((leftStrands [e]).map m))) := by
  have h := map_leftStrands [e] m
  rw [joinIso_singleton, joinIso_singleton] at h
  have hm := (map_leftStrands b ((leftStrands [e]).map m)).trans
    ((congrArg (fun t => (joinIso b (e :: a)).hom ≫ rowOf b ◁ t ≫ (joinIso b (e :: a')).inv)
      h).trans (whiskerLeft_conj (joinIso b (e :: a)) (joinIso b (e :: a')) (consIso e a)
        (consIso e a') ((denote (graphCoupons C)).map m)))
  refine (congrArg (fun t => cutRow b e a (t ≫ G)) hm).trans
    (Eq.trans ?_ (congrArg (fun t => cutRow b e a' (G ≫ t)) hm).symm)
  exact ptrRight_slide (cutIso b e a) (cutIso b e a') ((denote (graphCoupons C)).map m) G

/-- The drawing cut open at its marked point, from the endomorphism of the row. -/
theorem cutEnd_eq_cutRow (P : MarkedDrawing C) :
    P.cutEnd = cutRow P.before P.edge P.after
      ((denote (graphCoupons C)).map P.upper ≫ (denote (graphCoupons C)).map P.lower) := by
  have h : P.rowIso = cutIso P.before P.edge P.after := by
    rw [cutIso, joinIso, Iso.trans_assoc]
    rfl
  rw [MarkedDrawing.cutEnd, partialTracePlus_eq_ptrRight, partialTraceMinus_eq_ptrLeft, h]
  rfl

end FurtherTheory.GraphCut
