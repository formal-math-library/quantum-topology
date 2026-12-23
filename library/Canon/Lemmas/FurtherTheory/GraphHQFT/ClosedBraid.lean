import Canon.FurtherTheory.GraphHQFT.ClosedBraid
import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphDiagram.Slide

/-!
# The morphism of a closed braid with coupons

* `FurtherTheory.GraphHQFT.endScalar_closedBraid`: the scalar of a closed braid with coupons is
  a trace of braidings and moved morphisms.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT
open FieldTheoryResults.SurgeryHQFT (moveLabel layerTop layerBottom rowAppendIso rowMoveIso layerHom
  couponBraidTrace)

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  [RightRigidCategory C] [PivotalCategoryB C]

variable {ι : Type} {d : ι → G} {V : ι → C} (hV : ∀ a, S.grading.component (d a) (V a))

omit [Preadditive C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- Two commutative squares beside each other. -/
theorem comp_square {A₁ A₂ A₃ B₁ B₂ B₃ : C} {f : A₁ ⟶ A₂} {g : A₂ ⟶ A₃} {f' : B₁ ⟶ B₂}
    {g' : B₂ ⟶ B₃} {a : A₁ ⟶ B₁} {b : A₂ ⟶ B₂} {c : A₃ ⟶ B₃} (h : f ≫ b = a ≫ f')
    (h' : g ≫ c = b ≫ g') : (f ≫ g) ≫ c = a ≫ f' ≫ g' := by
  rw [Category.assoc, h', reassoc_of% h]

omit [Preadditive C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- A commutative square read backwards. -/
theorem comp_eq_comp_inv {P Q R T : C} {a : P ⟶ Q} {b : Q ⟶ P} (h : b ≫ a = 𝟙 Q) {t : Q ⟶ R}
    {y : P ⟶ T} {i : T ≅ R} (h' : a ≫ t = y ≫ i.hom) : b ≫ y = t ≫ i.inv := by
  rw [← cancel_mono i.hom, Category.assoc, ← h', reassoc_of% h]
  simp

omit [Preadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- A commutative square beside a factor that is followed by the unit object. -/
theorem whiskerLeft_beside_unit {A R R' Q Q' : C} {e : R ⟶ R'} {x : R' ⟶ Q'} {y : R ⟶ Q}
    {l : Q ⟶ Q'} (h : e ≫ x = y ≫ l) : (𝟙 A ⊗ₘ e) ≫ A ◁ x =
      A ◁ y ≫ (A ◁ (λ_ Q).inv ≫ (α_ A (𝟙_ C) Q).inv) ≫ (𝟙 (A ⊗ 𝟙_ C) ⊗ₘ l) ≫
        (α_ A (𝟙_ C) Q').hom ≫ A ◁ (λ_ Q').hom := by
  rw [id_tensorHom, ← MonoidalCategory.whiskerLeft_comp, h]
  simp

omit [Preadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- A morphism of the first two factors beside a morphism of the third. -/
theorem tensor_comp_whiskerLeft {A B A' B' R R' : C} (x : A ⊗ B ⟶ A' ⊗ B') (t : R ⟶ R') :
    ((α_ A B R).inv ≫ (x ⊗ₘ 𝟙 R) ≫ (α_ A' B' R).hom) ≫ A' ◁ B' ◁ t =
      A ◁ B ◁ t ≫ (α_ A B R').inv ≫ x ▷ R' ≫ (α_ A' B' R').hom := by
  have h : (α_ A' B' R).hom ≫ A' ◁ B' ◁ t = (A' ⊗ B') ◁ t ≫ (α_ A' B' R').hom := by simp
  have h' : A ◁ B ◁ t ≫ (α_ A B R').inv = (α_ A B R).inv ≫ (A ⊗ B) ◁ t := by simp
  rw [tensorHom_id, Category.assoc, Category.assoc, h, reassoc_of% h', whisker_exchange_assoc]

omit [Preadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- A comparison of two factors beside a further factor on the left. -/
theorem whiskerLeft_comp_tensorHom (A : C) {R Q R' Q' X Z : C} {m : X ⟶ R ⊗ Q} {x : R ⟶ R'}
    {y : Q ⟶ Q'} {z : X ⟶ Z} {n : Z ⟶ R' ⊗ Q'} (h : m ≫ (x ⊗ₘ y) = z ≫ n) :
    (A ◁ m ≫ (α_ A R Q).inv) ≫ (A ◁ x ⊗ₘ y) = A ◁ z ≫ A ◁ n ≫ (α_ A R' Q').inv := by
  have h' : (α_ A R Q).inv ≫ (A ◁ x ⊗ₘ y) = A ◁ (x ⊗ₘ y) ≫ (α_ A R' Q').inv := by
    rw [← id_tensorHom, ← id_tensorHom, associator_inv_naturality]
  rw [Category.assoc, h', ← MonoidalCategory.whiskerLeft_comp_assoc, h]
  simp

omit [Preadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- The image of a product under a monoidal functor, compared factor by factor. -/
theorem whiskerLeft_comp_μ_map (F : C ⥤ C) [F.Monoidal] {A A' R R' X Y Z : C} {a : A' ⟶ F.obj A}
    {e : X ⟶ R'} {m : R' ⟶ F.obj R} {x : R ⟶ Y} {y : X ⟶ Z} {n : Z ⟶ F.obj Y}
    (h : e ≫ m ≫ F.map x = y ≫ n) :
    (𝟙 A' ⊗ₘ e) ≫ ((a ⊗ₘ m) ≫ Functor.LaxMonoidal.μ F A R) ≫ F.map (A ◁ x) =
      A' ◁ y ≫ (a ⊗ₘ n) ≫ Functor.LaxMonoidal.μ F A Y := by
  have h' : Functor.LaxMonoidal.μ F A R ≫ F.map (A ◁ x) =
      F.obj A ◁ F.map x ≫ Functor.LaxMonoidal.μ F A Y := by simp
  rw [Category.assoc, h', ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc, Category.id_comp, Category.comp_id, h]

/-- The morphism of an inverse crossing. -/
theorem GraphDiagram.eval_crossingInv {X Y Y' : Row S} (h : (moveRow S (rowDegree X)).obj Y = Y') :
    (GraphDiagram.crossingInv X Y Y' h).eval =
      eqToHom (congrArg (rowFunctor S).obj h.symm) ▷ (rowFunctor S).obj X ≫
        (crossingIso (component_rowDegree X) Y).inv := by
  subst h
  have e : eqToHom rfl ▷ (rowFunctor S).obj X ≫ (crossingIso (component_rowDegree X) Y).inv =
    (crossingIso (component_rowDegree X) Y).inv := by simp
  exact e.symm

omit [PivotalCategoryB C] in
/-- The object of a row of strands is that of its labels. -/
def strandRowIso : ∀ r : List (G × ι), (rowFunctor S).obj (strandRow hV r) ≅ rowObj S V r
  | [] => Iso.refl (𝟙_ C)
  | a :: r => whiskerLeftIso ((S.action.F a.1).obj (V a.2)) (strandRowIso r)

omit [PivotalCategoryB C] in
/-- The two objects are equal. -/
theorem strandRowIso_eq : ∀ r : List (G × ι), strandRowIso hV r = eqToIso (obj_strandRow hV r)
  | [] => rfl
  | a :: r => by
    refine (congrArg (whiskerLeftIso ((S.action.F a.1).obj (V a.2))) (strandRowIso_eq r)).trans ?_
    exact Iso.ext (whiskerLeft_eqToHom _ (obj_strandRow hV r))

/-- The morphism of a crossing of the first two strands. -/
theorem eval_swapDiagram : ∀ (e : Bool) (r : List (G × ι)),
    (swapDiagram hV e r).eval ≫ (strandRowIso hV (crossRow d 0 e r)).hom =
      (strandRowIso hV r).hom ≫ crossHom S d V hV 0 e r
  | true, a :: b :: r => tensor_comp_whiskerLeft _ _
  | false, a :: b :: r => by
    have h := GraphDiagram.eval_crossingInv (moveRow_strand hV a b)
    have h' : (GraphDiagram.crossingInv _ _ _ (moveRow_strand hV a b)).eval =
        (eqToHom (congrArg (fun m => (S.action.F m).obj (V a.2))
            (mul_inv_cancel_left (strandDegree d b) a.1).symm) ≫
          (S.action.γ (strandDegree d b) ((strandDegree d b)⁻¹ * a.1)).inv.app (V a.2)) ▷ _ ≫
        (S.braiding _ _ (S.map_component b.1 (d b.2) _ (hV b.2))
          ((S.action.F ((strandDegree d b)⁻¹ * a.1)).obj (V a.2))).inv := by
      refine h.trans ((Category.assoc _ _ _).symm.trans ?_)
      exact congrArg (· ≫ _) (comp_whiskerRight _ _ _).symm
    refine Eq.trans ?_ (tensor_comp_whiskerLeft _ _)
    rw [← h']
    rfl
  | true, [] => rfl
  | true, [_] => (Category.id_comp _).trans (Category.comp_id _).symm
  | false, [] => rfl
  | false, [_] => (Category.id_comp _).trans (Category.comp_id _).symm

/-- The morphism of a crossing of a closed braid. -/
theorem eval_crossDiagram : ∀ (i : ℕ) (e : Bool) (r : List (G × ι)),
    (crossDiagram hV i e r).eval ≫ (strandRowIso hV (crossRow d i e r)).hom =
      (strandRowIso hV r).hom ≫ crossHom S d V hV i e r
  | 0, e, r => eval_swapDiagram hV e r
  | i + 1, e, a :: r => by
    have h := congrArg ((rowFunctor S).obj (strand hV a) ◁ ·) (eval_crossDiagram i e r)
    simp only [MonoidalCategory.whiskerLeft_comp] at h
    refine Eq.trans ?_ h
    rw [← id_tensorHom]
    rfl
  | _ + 1, _, [] => rfl

/-- The morphism of a braid word. -/
theorem eval_wordDiagram {n : ℕ} : ∀ (w : List (Fin (n - 1) × Bool)) (r : List (G × ι)),
    (wordDiagram hV w r).eval ≫ (strandRowIso hV (wordRow d w r)).hom =
      (strandRowIso hV r).hom ≫ wordHom S d V hV w r
  | [], _ => (Category.id_comp _).trans (Category.comp_id _).symm
  | a :: w, r => by
    exact comp_square (eval_wordDiagram w r) (eval_crossDiagram hV a.1.val a.2 (wordRow d w r))

omit [PivotalCategoryB C] in
/-- The object of two rows of strands side by side. -/
theorem map_strandRowAppend : ∀ r r' : List (G × ι),
    (rowFunctor S).map (strandRowAppend hV r r').hom ≫
        ((strandRowIso hV r).hom ⊗ₘ (strandRowIso hV r').hom) =
      (strandRowIso hV (r ++ r')).hom ≫ (rowAppendIso S V r r').hom
  | [], r' => by
    have h : (λ_ ((rowFunctor S).obj (strandRow hV r'))).inv ≫
        (𝟙 (𝟙_ C) ⊗ₘ (strandRowIso hV r').hom) = (strandRowIso hV r').hom ≫ (λ_ _).inv := by simp
    exact h
  | a :: r, r' => by
    refine (congrArg (· ≫ _) ?_).trans
      (whiskerLeft_comp_tensorHom ((rowFunctor S).obj (strand hV a)) (map_strandRowAppend r r'))
    exact ((rowFunctor S).map_comp _ _).trans (congrArg (· ≫ _) (rowFunctor_map_whiskerLeft _ _))

omit [PivotalCategoryB C] in
/-- The object of a row of strands along other tracks. -/
theorem moveIso_strandRow (g : G) : ∀ r : List (G × ι),
    eqToHom (congrArg (rowFunctor S).obj (strandRow_map_moveLabel hV g r)) ≫
        (moveIso g (strandRow hV r)).hom ≫ (S.action.F g).map (strandRowIso hV r).hom =
      (strandRowIso hV (r.map (moveLabel g))).hom ≫ (rowMoveIso S V g r).hom
  | [] => by
    have h : 𝟙 (𝟙_ C) ≫ Functor.LaxMonoidal.ε (S.action.F g) ≫ (S.action.F g).map (𝟙 (𝟙_ C)) =
      𝟙 (𝟙_ C) ≫ Functor.LaxMonoidal.ε (S.action.F g) := by simp
    exact h
  | a :: r => by
    refine Eq.trans ?_ (whiskerLeft_comp_μ_map (S.action.F g) (moveIso_strandRow g r))
    exact congrArg (· ≫ _) (eqToHom_tensor rfl (strandRow_map_moveLabel hV g r))

omit [PivotalCategoryB C] in
/-- The identification of two equal rows of strands. -/
theorem map_eqToHom_strandRow {r r' : List (G × ι)} (h : r = r') :
    (rowFunctor S).map (eqToHom (congrArg (strandRow hV) h)) ≫ (strandRowIso hV r').hom =
      (strandRowIso hV r).hom ≫ eqToHom (congrArg (rowObj S V) h) := by
  subst h
  simp

variable {m : ℕ} {inputs outputs : Fin m → List (G × ι)}
  (f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c)) (shift : Fin m → G)

/-- The object of a row of strands along other tracks, with the labels moved. -/
def movedRowIso (g : G) (r : List (G × ι)) :
    (rowFunctor S).obj ((moveRow S g).obj (strandRow hV r)) ≅ rowObj S V (r.map (moveLabel g)) :=
  (eqToIso (congrArg (rowFunctor S).obj (strandRow_map_moveLabel hV g r))).symm ≪≫
    strandRowIso hV (r.map (moveLabel g))

omit [PivotalCategoryB C] in
/-- The comparison of a row of strands with its image under the action, in terms of labels. -/
theorem moveIso_comp_map (g : G) (r : List (G × ι)) :
    (moveIso g (strandRow hV r)).hom ≫ (S.action.F g).map (strandRowIso hV r).hom =
      (movedRowIso hV g r).hom ≫ (rowMoveIso S V g r).hom := by
  have h := moveIso_strandRow hV g r
  rw [← cancel_epi (eqToHom (congrArg (rowFunctor S).obj (strandRow_map_moveLabel hV g r))), h]
  simp [movedRowIso]

/-- The morphism of a conjugate coupon. -/
theorem eval_couponDiagram_conj (c : Fin m) :
    ((couponDiagram hV f c).conj (shift c)).eval ≫ (movedRowIso hV (shift c) (outputs c)).hom =
      (movedRowIso hV (shift c) (inputs c)).hom ≫ (rowMoveIso S V (shift c) (inputs c)).hom ≫
        (S.action.F (shift c)).map (f c) ≫ (rowMoveIso S V (shift c) (outputs c)).inv := by
  have h := moveIso_comp_map hV (shift c) (inputs c)
  have h' := moveIso_comp_map hV (shift c) (outputs c)
  have e : ((couponDiagram hV f c).conj (shift c)).eval = (moveIso (shift c) _).hom ≫
    (S.action.F (shift c)).map ((strandRowIso hV (inputs c)).hom ≫ f c ≫
      (strandRowIso hV (outputs c)).inv) ≫ (moveIso (shift c) _).inv := by
    rw [strandRowIso_eq, strandRowIso_eq]
    rfl
  rw [← cancel_mono (rowMoveIso S V (shift c) (outputs c)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← h', e, ← reassoc_of% h]
  simp [← Functor.map_comp]

omit [PivotalCategoryB C] in
/-- The object of a moved row of strands beside another row. -/
theorem map_strandRowAppend_moved (g : G) (r r' : List (G × ι)) :
    (rowFunctor S).map ((strandRowAppend hV (r.map (moveLabel g)) r').hom ≫
        eqToHom (strandRow_map_moveLabel hV g r) ▷ strandRow hV r') ≫
          ((movedRowIso hV g r).hom ⊗ₘ (strandRowIso hV r').hom) =
      (strandRowIso hV (r.map (moveLabel g) ++ r')).hom ≫
        (rowAppendIso S V (r.map (moveLabel g)) r').hom := by
  have h : (rowFunctor S).map (eqToHom (strandRow_map_moveLabel hV g r)) ▷
        (rowFunctor S).obj (strandRow hV r') ≫
          ((movedRowIso hV g r).hom ⊗ₘ (strandRowIso hV r').hom) =
      ((strandRowIso hV (r.map (moveLabel g))).hom ⊗ₘ (strandRowIso hV r').hom) := by
    rw [eqToHom_map, ← tensorHom_id, tensorHom_comp_tensorHom]
    simp [movedRowIso]
  refine Eq.trans ?_ (map_strandRowAppend hV _ _)
  refine (congrArg (· ≫ _) ((rowFunctor S).map_comp _ _)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  exact (congrArg (· ≫ _) (rowFunctor_map_whiskerRight _ _)).trans h

/-- The object of a row of strands is that of its labels, under another name of the row. -/
def strandRowIsoOf {r r' : List (G × ι)} (e : r = r') :
    (rowFunctor S).obj (strandRow hV r) ≅ rowObj S V r' :=
  strandRowIso hV r ≪≫ eqToIso (congrArg (rowObj S V) e)

omit [PivotalCategoryB C] in
/-- One name for the row. -/
theorem strandRowIsoOf_rfl (r : List (G × ι)) : strandRowIsoOf hV (rfl : r = r) = strandRowIso hV r :=
  Iso.ext (Category.comp_id _)

omit [PivotalCategoryB C] in
/-- A strand beside a row with two names. -/
theorem strandRowIsoOf_cons (a : G × ι) {r r' : List (G × ι)} (e : r = r') :
    (strandRowIsoOf hV (congrArg (a :: ·) e)).hom =
      (S.action.F a.1).obj (V a.2) ◁ (strandRowIsoOf hV e).hom := by
  subst e
  rw [strandRowIsoOf_rfl, strandRowIsoOf_rfl]
  rfl

omit [PivotalCategoryB C] in
/-- A moved row of strands beside a row with two names. -/
theorem map_strandRowAppend_movedOf (g : G) (r : List (G × ι)) {r' r'' : List (G × ι)}
    (e : r' = r'') :
    (rowFunctor S).map ((strandRowAppend hV (r.map (moveLabel g)) r').hom ≫
        eqToHom (strandRow_map_moveLabel hV g r) ▷ strandRow hV r') ≫
          ((movedRowIso hV g r).hom ⊗ₘ (strandRowIsoOf hV e).hom) =
      (strandRowIsoOf hV (congrArg (r.map (moveLabel g) ++ ·) e)).hom ≫
        (rowAppendIso S V (r.map (moveLabel g)) r'').hom := by
  subst e
  rw [strandRowIsoOf_rfl]
  refine (map_strandRowAppend_moved hV g r r').trans (congrArg (Iso.hom · ≫ _) ?_)
  exact (strandRowIsoOf_rfl hV _).symm

/-- The morphism of a braid word that starts from a row with two names. -/
theorem eval_wordDiagramOf {n : ℕ} (w : List (Fin (n - 1) × Bool)) {r r' : List (G × ι)}
    (e : r = r') : (wordDiagram hV w r).eval ≫ (strandRowIsoOf hV (congrArg (wordRow d w) e)).hom =
      (strandRowIsoOf hV e).hom ≫ wordHom S d V hV w r' := by
  subst e
  rw [strandRowIsoOf_rfl, strandRowIsoOf_rfl]
  exact eval_wordDiagram hV w r

omit [PivotalCategoryB C] in
/-- The identification of two equal rows of strands, each with two names. -/
theorem map_eqToHom_strandRowOf {r₁ r₁' r₂ r₂' : List (G × ι)} (h : r₁ = r₂) (e₁ : r₁ = r₁')
    (e₂ : r₂ = r₂') (h' : r₁' = r₂') :
    (rowFunctor S).map (eqToHom (congrArg (strandRow hV) h)) ≫ (strandRowIsoOf hV e₂).hom =
      (strandRowIsoOf hV e₁).hom ≫ eqToHom (congrArg (rowObj S V) h') := by
  subst h e₁ h'
  simp

/-- The row of the inputs on a page. -/
theorem layerTop_eq (l : Fin m → List (G × ι)) (shift : Fin m → G) :
    ∀ page, layerTop l shift page = pageRow l shift page
  | [] => rfl
  | .inl _ :: r => congrArg (_ ++ ·) (layerTop_eq l shift r)
  | .inr _ :: r => congrArg (_ ++ ·) (layerTop_eq l shift r)

/-- The row of the outputs on a page. -/
theorem layerBottom_eq (l : Fin m → List (G × ι)) (shift : Fin m → G) :
    ∀ page, layerBottom l shift page = pageRow l shift page
  | [] => rfl
  | .inl _ :: r => congrArg (_ ++ ·) (layerBottom_eq l shift r)
  | .inr _ :: r => congrArg (_ ++ ·) (layerBottom_eq l shift r)

/-- The morphism of the page of the coupons. -/
theorem eval_pageDiagram : ∀ page : List (Fin m ⊕ (G × ι)), (pageDiagram hV f shift page).eval ≫
      (strandRowIsoOf hV (layerBottom_eq outputs shift page).symm).hom =
    (strandRowIsoOf hV (layerTop_eq inputs shift page).symm).hom ≫
      layerHom S V inputs outputs shift f page
  | [] => (Category.id_comp _).trans (Category.comp_id _).symm
  | .inl c :: r => by
    have h₁ := map_strandRowAppend_movedOf hV (shift c) (inputs c) (layerTop_eq inputs shift r).symm
    have h₂ := congrArg₂ (fun x y => (x ⊗ₘ y)) (eval_couponDiagram_conj hV f shift c)
      (eval_pageDiagram r)
    simp only [← tensorHom_comp_tensorHom] at h₂
    have h₃ := map_strandRowAppend_movedOf hV (shift c) (outputs c)
      (layerBottom_eq outputs shift r).symm
    have h₄ : (eqToHom (strandRow_map_moveLabel hV (shift c) (outputs c)).symm ▷
          strandRow hV (pageRow outputs shift r) ≫ (strandRowAppend hV _ _).inv) ≫
        (strandRowAppend hV _ _).hom ≫ eqToHom (strandRow_map_moveLabel hV (shift c) (outputs c)) ▷
          strandRow hV (pageRow outputs shift r) = 𝟙 _ := by
      simp
    have h₅ := ((rowFunctor S).map_comp _ _).symm.trans
      ((congrArg (rowFunctor S).map h₄).trans ((rowFunctor S).map_id _))
    exact comp_square h₁ (comp_square h₂ (comp_eq_comp_inv h₅ h₃))
  | .inr a :: r => by
    have h := whiskerLeft_beside_unit (A := (S.action.F a.1).obj (V a.2)) (eval_pageDiagram r)
    rw [← strandRowIsoOf_cons, ← strandRowIsoOf_cons] at h
    exact h

/-- **The scalar of a closed braid with coupons** is the trace of the morphism of the braid followed
by the moved morphisms of the coupons. -/
theorem endScalar_closedBraid {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (page : List (Fin m ⊕ (G × ι)))
    (h : wordRow d w (pageRow outputs shift page) = pageRow inputs shift page) :
    endScalar k (closedBraid hV f shift w page h).eval =
      couponBraidTrace S V inputs outputs shift f d hV w page
        (by rw [layerBottom_eq, layerTop_eq, h]) := by
  have h₁ := eval_wordDiagramOf hV w (layerBottom_eq outputs shift page).symm
  have h₂ := map_eqToHom_strandRowOf hV h
    (congrArg (wordRow d w) (layerBottom_eq outputs shift page).symm)
    (layerTop_eq inputs shift page).symm (by rw [layerBottom_eq, layerTop_eq, h])
  have h₃ := comp_square h₁ (comp_square h₂ (eval_pageDiagram hV f shift page))
  refine congrArg (endScalar k) ((GraphDiagram.eval_closure _).trans ?_)
  rw [← Iso.eq_comp_inv] at h₃
  refine (congrArg PivotalCategoryB.leftTrace (h₃.trans (Category.assoc _ _ _))).trans ?_
  rw [PivotalCategoryB.leftTrace_comp_comm, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end FurtherTheory.GraphHQFT

end
