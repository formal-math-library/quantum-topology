import Canon.Lemmas.LatticeConjectures.Skein.Loop.CapsWord
import Canon.Lemmas.LatticeConjectures.Skein.Loop.VertexValue
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Caps
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Turn

/-!
# The fold of a corner as lanes and adjacent caps

The word of the bottom sheet beside that of the top sheet, folded pairwise, is read by layered
lanes that bring every point next to its partner, the point of the sheet that the curve leaves on
the right, followed by a row of caps of neighbours.

## Main results

* `LatticeConjectures.Skein.exists_rimEval_eq`: a fold is lanes followed by adjacent caps.
* `LatticeConjectures.Skein.isLaneValue_rootLanes`: the root turned to the last place is lanes.
* `LatticeConjectures.Skein.exists_vertexBody_eq`: the rest of a vertex is lanes followed by
  adjacent caps in its three corners.
-/

open CategoryTheory MonoidalCategory FusionTheory RibbonGraphB
open LatticeConjectures.Skein.LabelledLanes LatticeConjectures.Modular

universe w v u t

noncomputable section

namespace LatticeConjectures.Skein

variable {M : Type w} {α : Type t} (pt : α → M × Bool) (σ : α → α)

/-- A point and its partner next to each other, the one of the sheet that is left on the right. -/
def pairList (a : α) : List α :=
  bif (pt a).2 then [σ a, a] else [a, σ a]

/-- A word with every point next to its partner. -/
def rimWord (w : List α) : List α :=
  w.flatMap (pairList pt σ)

variable {pt σ} {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A cap of two neighbours that are given as partners. -/
theorem AdjacentCaps.drop_of_eq {obj : α → C} {cap : ∀ a, obj a ⊗ obj (σ a) ⟶ 𝟙_ C} {b c : α}
    (h : σ b = c) {l l' : List α} {f : wordObj obj l ⟶ wordObj obj l'}
    (hf : AdjacentCaps σ cap l l' f) :
    AdjacentCaps σ cap (b :: c :: l) l' ((α_ _ _ _).inv ≫
      (obj b ◁ eqToHom (congrArg obj h.symm) ≫ cap b) ▷ wordObj obj l ≫ (λ_ _).hom ≫ f) := by
  subst h
  simpa [dropPair] using hf.drop b

/-- Rows of caps side by side are a row of caps. -/
theorem AdjacentCaps.append {obj : α → C} {cap : ∀ a, obj a ⊗ obj (σ a) ⟶ 𝟙_ C}
    {l₁ l₁' l₂ l₂' : List α} {f : wordObj obj l₁ ⟶ wordObj obj l₁'}
    {g : wordObj obj l₂ ⟶ wordObj obj l₂'} (hf : AdjacentCaps σ cap l₁ l₁' f)
    (hg : AdjacentCaps σ cap l₂ l₂' g) :
    AdjacentCaps σ cap (l₁ ++ l₂) (l₁' ++ l₂')
      ((appendIso obj l₁ l₂).hom ≫ (f ⊗ₘ g) ≫ (appendIso obj l₁' l₂').inv) := by
  have key₀ : ∀ {A B : C} (g : A ⟶ B),
      (λ_ A).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ g) ≫ (λ_ B).hom = g := fun g => by simp
  have key₁ : ∀ {X R L M L' M' R' : C} (A : R ⟶ L ⊗ M) (f : L ⟶ L') (g : M ⟶ M')
      (B : L' ⊗ M' ⟶ R'), (X ◁ A ≫ (α_ X L M).inv) ≫ ((X ◁ f) ⊗ₘ g) ≫
        (α_ X L' M').hom ≫ X ◁ B = X ◁ (A ≫ (f ⊗ₘ g) ≫ B) := fun A f g B => by
    simp only [MonoidalCategory.tensorHom_def]
    monoidal
  induction hf with
  | nil =>
    exact (key₀ g).symm ▸ hg
  | @keep x l l' f hf ih =>
    have e : (appendIso obj (x :: l) l₂).hom ≫ ((obj x ◁ f) ⊗ₘ g) ≫
        (appendIso obj (x :: l') l₂').inv =
      obj x ◁ ((appendIso obj l l₂).hom ≫ (f ⊗ₘ g) ≫ (appendIso obj l' l₂').inv) :=
      key₁ _ f g _
    change AdjacentCaps σ cap (x :: (l ++ l₂)) (x :: (l' ++ l₂')) _
    rw [e]
    exact ih.keep x
  | @drop a l l' f hf ih =>
    have key : ∀ {R L M N N' : C} (A : R ⟶ L ⊗ M) (c : obj a ⊗ obj (σ a) ⟶ 𝟙_ C) (f : L ⟶ N)
        (g : M ⟶ N'),
        (obj a ◁ (obj (σ a) ◁ A ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv) ≫
            (((α_ _ _ _).inv ≫ c ▷ L ≫ (λ_ L).hom ≫ f) ⊗ₘ g) =
          ((α_ _ _ _).inv ≫ c ▷ R ≫ (λ_ R).hom) ≫ A ≫ (f ⊗ₘ g) := by
      intros R L M N N' A c f g
      calc
        _ = 𝟙 _ ⊗≫ ((obj a ⊗ obj (σ a)) ◁ A ≫ c ▷ (L ⊗ M)) ⊗≫ f ▷ M ≫ N ◁ g := by
          rw [MonoidalCategory.tensorHom_def]; monoidal
        _ = _ := by rw [whisker_exchange, MonoidalCategory.tensorHom_def]; monoidal
    have e : (appendIso obj (a :: σ a :: l) l₂).hom ≫ ((dropPair σ cap a l ≫ f) ⊗ₘ g) ≫
        (appendIso obj l' l₂').inv =
      dropPair σ cap a (l ++ l₂) ≫ (appendIso obj l l₂).hom ≫ (f ⊗ₘ g) ≫
        (appendIso obj l' l₂').inv := by
      simp only [appendIso_cons_hom, dropPair, Category.assoc]
      have h := congrArg (· ≫ (appendIso obj l' l₂').inv) (key (appendIso obj l l₂).hom (cap a) f g)
      simp only [Category.assoc] at h
      exact h
    change AdjacentCaps σ cap (a :: σ a :: (l ++ l₂)) (l' ++ l₂') _
    rw [e]
    exact ih.drop a

/-- Two factors read by their isomorphisms, regrouped with a third and capped. -/
theorem capPair_comp {B B' D D' R R' : C} (eb : B ≅ B') (ec : D ≅ D') (er : R ≅ R')
    (c : B ⊗ D ⟶ 𝟙_ C) (g : R ⟶ 𝟙_ C) {P Q : C} (u : P ⟶ B' ⊗ D') (v : Q ⟶ R') :
    (u ⊗ₘ v) ≫ (α_ B' D' R').hom ≫ (eb ⊗ᵢ (ec ⊗ᵢ er)).inv ≫ (α_ B D R).inv ≫
        c ▷ R ≫ (λ_ R).hom ≫ g =
      ((u ≫ (eb.inv ⊗ₘ ec.inv) ≫ c) ⊗ₘ (v ≫ er.inv ≫ g)) ≫ (λ_ (𝟙_ C)).hom := by
  simp only [tensorIso_inv]
  rw [← associator_naturality_assoc, Iso.hom_inv_id_assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, ← leftUnitor_naturality,
    ← id_tensorHom, tensorHom_comp_tensorHom_assoc]
  simp

variable [BraidedCategory C]

/-- Two points read by their isomorphisms, regrouped with two rows, crossed and capped. -/
theorem pair_regroup_comp {A A' W W' A₁ A₁' W₁ W₁' B B' D D' R R' : C} (ea : A ⟶ A₁)
    (T : W ⟶ W₁) (es : A' ⟶ A₁') (T' : W' ⟶ W₁') (u : A₁ ⊗ A₁' ⟶ B' ⊗ D')
    (v : W₁ ⊗ W₁' ⟶ R') (eb : B ≅ B') (ec : D ≅ D') (er : R ≅ R') (c : B ⊗ D ⟶ 𝟙_ C)
    (g : R ⟶ 𝟙_ C) :
    ((ea ⊗ₘ T) ⊗ₘ (es ⊗ₘ T')) ≫
        (tensorδ A₁ A₁' W₁ W₁' ≫ (u ⊗ₘ v) ≫ (α_ B' D' R').hom) ≫
          (eb ⊗ᵢ (ec ⊗ᵢ er)).inv ≫ (α_ B D R).inv ≫ c ▷ R ≫ (λ_ R).hom ≫ g =
      tensorδ A A' W W' ≫ (((ea ⊗ₘ es) ≫ u ≫ (eb.inv ⊗ₘ ec.inv) ≫ c) ⊗ₘ
        ((T ⊗ₘ T') ≫ v ≫ er.inv ≫ g)) ≫ (λ_ (𝟙_ C)).hom := by
  have hnat : ((ea ⊗ₘ T) ⊗ₘ (es ⊗ₘ T')) ≫ tensorδ A₁ A₁' W₁ W₁' =
      tensorδ A A' W W' ≫ ((ea ⊗ₘ es) ⊗ₘ (T ⊗ₘ T')) :=
    (Functor.OplaxMonoidal.δ_natural (F := tensor C) (X := (A, A')) (Y := (A₁, A₁'))
      (X' := (W, W')) (Y' := (W₁, W₁')) (ea, es) (T, T')).symm
  simp only [Category.assoc]
  rw [capPair_comp, reassoc_of% hnat, tensorHom_comp_tensorHom_assoc]

/-- The fold where the curve leaves the top sheet is the cap. -/
theorem foldEval_of_false {X : M × Bool → C} (ev : ∀ p, X p ⊗ X (opposite p) ⟶ 𝟙_ C)
    {p : M × Bool} (h : p.2 = false) : foldEval ev p = ev p := by
  obtain ⟨s, b⟩ := p
  cases h
  rfl

/-- The fold where the curve leaves the bottom sheet is a crossing and the cap of the partner. -/
theorem foldEval_of_true {X : M × Bool → C} (ev : ∀ p, X p ⊗ X (opposite p) ⟶ 𝟙_ C)
    {p q : M × Bool} (h : p.2 = true) (hq : q = opposite p) (hp : p = opposite q) :
    X p ◁ eqToHom (congrArg X hq) ≫ foldEval ev p =
      (β_ (X q) (X p)).inv ≫ X q ◁ eqToHom (congrArg X hp) ≫ ev q := by
  obtain ⟨s, b⟩ := p
  cases h
  subst hq
  simp only [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rfl

variable [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) (S : M → C) {rank : α → ℝ}
  (ev : ∀ p, pointColour S p ⊗ pointColour S (opposite p) ⟶ 𝟙_ C)
  (hσ : ∀ a, pt (σ a) = opposite (pt a)) (hinv : Function.Involutive σ)

/-- The colours of the points as labels of lanes. -/
abbrev pointLabel (pt : α → M × Bool) (a : α) : C × Bool :=
  (S (pt a).1, (pt a).2)

include hinv in
/-- **A fold is lanes and adjacent caps.** With the word in the bottom sheet and its partners in
the top sheet, the fold is a value of layered lanes followed by the row of caps of neighbours. -/
theorem exists_rimEval_eq : ∀ w : List α, (∀ a ∈ w, rank a < 0 ∧ 1 < rank (σ a)) →
    ∃ f g, IsLaneValue (pointLabel S pt) hθ rank ((listTree w).tensor (listTree (w.map σ)))
        (listTree (rimWord pt σ w)) f ∧
      AdjacentCaps (obj := fun a => pointColour S (pt a)) σ (capEval ev hσ) (rimWord pt σ w) [] g ∧
      ((treeIso (pointLabel S pt) w).hom ⊗ₘ (treeIso (pointLabel S pt) (w.map σ)).hom) ≫ f ≫
          (treeIso (pointLabel S pt) (rimWord pt σ w)).inv ≫ g = rimEval ev hσ w
  | [], _ => by
      refine ⟨(λ_ (𝟙_ C)).hom, 𝟙 (𝟙_ C), ?_, .nil, ?_⟩
      · exact isLaneValue_rowMap hθ (W := FreeMonoidalCategory.unit.tensor .unit) (W' := .unit)
          (λ_ (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).hom rfl
      · change (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom ≫ 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) = (λ_ (𝟙_ C)).hom
        simp
  | a :: w, h => by
      obtain ⟨f, g, hf, hg, e⟩ := exists_rimEval_eq w fun x hx => h x (List.mem_cons_of_mem _ hx)
      obtain ⟨ha, ha'⟩ := h a List.mem_cons_self
      have hδ := isLaneValue_δ (pt := pointLabel S pt) hθ
        (P := (FreeMonoidalCategory.of a, FreeMonoidalCategory.of (σ a)))
        (Q := (listTree w, listTree (w.map σ)))
        ⟨fun x hx => by simp_all [labels], fun x hx => by simp_all [labels]⟩
        ⟨fun x hx => (h x (List.mem_cons_of_mem _ (labels_listTree w ▸ hx))).1, fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (labels_listTree (w.map σ) ▸ hx)
          exact (h y (List.mem_cons_of_mem _ hy)).2⟩
      have key : ∀ (b c : α) (hbc : σ b = c), pairList pt σ a = [b, c] →
          ∀ fa, IsLaneValue (pointLabel S pt) hθ rank
            ((FreeMonoidalCategory.of a).tensor (.of (σ a)))
            ((FreeMonoidalCategory.of b).tensor (.of c)) fa →
          ((eqToHom (signedObj_eq (pointLabel S pt a)) ⊗ₘ
              eqToHom (signedObj_eq (pointLabel S pt (σ a)))) ≫ fa ≫
            ((eqToIso (signedObj_eq (pointLabel S pt b))).inv ⊗ₘ
              (eqToIso (signedObj_eq (pointLabel S pt c))).inv) ≫
            pointColour S (pt b) ◁ eqToHom (congrArg (fun x => pointColour S (pt x)) hbc.symm) ≫
              capEval ev hσ b :
            pointColour S (pt a) ⊗ pointColour S (pt (σ a)) ⟶ 𝟙_ C) =
          pointColour S (pt a) ◁ eqToHom (congrArg (pointColour S) (hσ a)) ≫
            foldEval ev (pt a) →
          ∃ f g, IsLaneValue (pointLabel S pt) hθ rank
              ((listTree (a :: w)).tensor (listTree ((a :: w).map σ)))
              (listTree (b :: c :: rimWord pt σ w)) f ∧
            AdjacentCaps (obj := fun a => pointColour S (pt a)) σ (capEval ev hσ)
              (b :: c :: rimWord pt σ w) [] g ∧
            ((treeIso (pointLabel S pt) (a :: w)).hom ⊗ₘ
                (treeIso (pointLabel S pt) ((a :: w).map σ)).hom) ≫ f ≫
              (treeIso (pointLabel S pt) (b :: c :: rimWord pt σ w)).inv ≫ g =
              rimEval ev hσ (a :: w) := by
        intro b c hbc _ fa hfa hfold
        refine ⟨_, _, hδ.comp ((hfa.tensor hf).comp
          (isLaneValue_associator hθ (.of b) (.of c) (listTree (rimWord pt σ w)))),
          hg.drop_of_eq hbc, ?_⟩
        refine (pair_regroup_comp _ _ _ _ fa f (eqToIso (signedObj_eq (pointLabel S pt b)))
          (eqToIso (signedObj_eq (pointLabel S pt c))) _ _ g).trans ?_
        exact congrArg (fun x => tensorδ _ _ _ _ ≫ x ≫ (λ_ (𝟙_ C)).hom)
          (congrArg₂ (fun x y => (x ⊗ₘ y)) hfold e)
      rw [show rimWord pt σ (a :: w) = pairList pt σ a ++ rimWord pt σ w from rfl]
      cases hb : (pt a).2 with
      | true =>
        rw [show pairList pt σ a = [σ a, a] by simp [pairList, hb]]
        refine key (σ a) a (hinv a) (by simp [pairList, hb]) _
          (isLaneValue_braidingInv_of hθ (ha.trans (by linarith))) ?_
        show _ = pointColour S (pt a) ◁ eqToHom _ ≫ foldEval ev (pt a)
        rw [foldEval_of_true ev hb (hσ a) (by rw [← hσ (σ a), hinv a])]
        have key' : ∀ {X X' Y Y' Z : C} (ex : X ≅ X') (ey : Y ≅ Y') (c : Y ⊗ X ⟶ Z),
            (ex.hom ⊗ₘ ey.hom) ≫ (β_ Y' X').inv ≫ (ey.inv ⊗ₘ ex.inv) ≫ c =
              (β_ Y X).inv ≫ c := by
          intros X X' Y Y' Z ex ey c
          rw [BraidedCategory.braiding_inv_naturality_assoc, tensorHom_comp_tensorHom_assoc,
            Iso.hom_inv_id, Iso.hom_inv_id, id_tensorHom_id, Category.id_comp]
        refine (key' (eqToIso (signedObj_eq (pointLabel S pt a)))
          (eqToIso (signedObj_eq (pointLabel S pt (σ a)))) _).trans ?_
        rw [capEval]
        erw [← MonoidalCategory.whiskerLeft_comp_assoc, eqToHom_trans]
        rfl
      | false =>
        rw [show pairList pt σ a = [a, σ a] by simp [pairList, hb]]
        refine key a (σ a) rfl (by simp [pairList, hb]) _ (isLaneValue_id hθ _) ?_
        have key' : ∀ {X X' Y Y' Z : C} (ex : X ≅ X') (ey : Y ≅ Y') (c : X ⊗ Y ⟶ Z),
            (ex.hom ⊗ₘ ey.hom) ≫ 𝟙 _ ≫ (ex.inv ⊗ₘ ey.inv) ≫ c = c := by
          intros X X' Y Y' Z ex ey c
          rw [Category.id_comp, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Iso.hom_inv_id,
            id_tensorHom_id, Category.id_comp]
        refine (key' (eqToIso (signedObj_eq (pointLabel S pt a)))
          (eqToIso (signedObj_eq (pointLabel S pt (σ a)))) _).trans ?_
        rw [capEval, foldEval_of_false ev hb]
        erw [MonoidalCategory.whiskerLeft_id, Category.id_comp]

omit hσ in
/-- The lanes with the root last are layered. -/
theorem isLaneValue_rootLanes {lab : α → C × Bool}
    {Q R : FreeMonoidalCategory α × FreeMonoidalCategory α} {A : FreeMonoidalCategory α}
    (hQ : IsSheeted rank Q) (hR : IsSheeted rank R) (hA : IsMiddle rank A) :
    IsLaneValue lab hθ rank (((Q.1.tensor R.1).tensor (Q.2.tensor R.2)).tensor A)
      (((Q.1.tensor Q.2).tensor A).tensor (R.2.tensor R.1))
      (rootLanes (sheetObj lab Q) (sheetObj lab R) (labelObj lab A)) :=
  (isLaneValue_split hθ A hQ hR).comp
    ((((isLaneValue_half hθ hR hA).comp
      ((isLaneValue_braidingInv hθ R.1 R.2 fun x hx y hy => by
        linarith [hR.1 x hx, hR.2 y hy]).whiskerLeft A)).whiskerLeft (Q.1.tensor Q.2)).comp
      (isLaneValue_associatorInv hθ _ _ _))

/-- The fold of a word of one sheet against the word of its partners, on the objects of rows. -/
abbrev cornerFold (w : List α) :
    labelObj (pointLabel S pt) (listTree w) ⊗ labelObj (pointLabel S pt) (listTree (w.map σ)) ⟶
      𝟙_ C :=
  ((treeIso (pointLabel S pt) w).inv ⊗ₘ (treeIso (pointLabel S pt) (w.map σ)).inv) ≫
    rimEval ev hσ w

omit hσ in
/-- A row of caps of the points, on the object of the row. -/
abbrev rowCap {l : List α}
    (g : wordObj (fun x => pointColour S (pt x)) l ⟶ wordObj (fun x => pointColour S (pt x)) []) :
    labelObj (pointLabel S pt) (listTree l) ⟶ 𝟙_ C :=
  (treeIso (pointLabel S pt) l).inv ≫ g

include hinv in
/-- **The rest of a vertex is lanes and caps of neighbours.** With folded words in the three
corners and two middle rows, the part of an open vertex after its root side is a value of layered
lanes to the row in which every corner has its points next to their partners, followed by the
rows of caps in the corners. -/
theorem exists_vertexBody_eq {A₁ B₁ : FreeMonoidalCategory α × FreeMonoidalCategory α}
    {a b : FreeMonoidalCategory α} {w₀ w₁ w₂ : List α}
    (h₀ : ∀ x ∈ w₀, rank x < 0 ∧ 1 < rank (σ x)) (h₁ : ∀ x ∈ w₁, rank x < 0 ∧ 1 < rank (σ x))
    (h₂ : ∀ x ∈ w₂, rank x < 0 ∧ 1 < rank (σ x)) (hA : IsSheeted rank A₁)
    (hB : IsSheeted rank B₁) (ha : IsMiddle rank a) (hb : IsMiddle rank b) :
    let K : List α → FreeMonoidalCategory α × FreeMonoidalCategory α := fun w =>
      (listTree w, listTree (w.map σ))
    let W := sheetTensor (K w₀) (sheetTensor A₁ (sheetTensor (K w₁) (sheetTensor B₁ (K w₂))))
    ∃ f g₀ g₁ g₂, IsLaneValue (pointLabel S pt) hθ rank ((W.1.tensor W.2).tensor (a.tensor b))
        ((listTree (rimWord pt σ w₀)).tensor (((A₁.1.tensor A₁.2).tensor a).tensor
          ((listTree (rimWord pt σ w₁)).tensor ((B₁.1.tensor B₁.2).tensor
            (b.tensor (listTree (rimWord pt σ w₂))))))) f ∧
      AdjacentCaps (obj := fun x => pointColour S (pt x)) σ (capEval ev hσ)
        (rimWord pt σ w₀) [] g₀ ∧
      AdjacentCaps (obj := fun x => pointColour S (pt x)) σ (capEval ev hσ)
        (rimWord pt σ w₁) [] g₁ ∧
      AdjacentCaps (obj := fun x => pointColour S (pt x)) σ (capEval ev hσ)
        (rimWord pt σ w₂) [] g₂ ∧
      vertexBody (K₀ := sheetObj (pointLabel S pt) (K w₀)) (K₁ := sheetObj (pointLabel S pt) (K w₁))
          (K₂ := sheetObj (pointLabel S pt) (K w₂)) (cornerFold S ev hσ w₀)
          (sheetObj (pointLabel S pt) A₁) (cornerFold S ev hσ w₁)
          (sheetObj (pointLabel S pt) B₁) (cornerFold S ev hσ w₂)
          (labelObj (pointLabel S pt) a) (labelObj (pointLabel S pt) b) =
        f ≫ (rowCap S g₀ ▷ _ ≫ (λ_ _).hom ≫
          _ ◁ (rowCap S g₁ ▷ _ ≫ (λ_ _).hom ≫
            _ ◁ (_ ◁ rowCap S g₂ ≫ (ρ_ _).hom))) := by
  intro K W
  have hK : ∀ w : List α, (∀ x ∈ w, rank x < 0 ∧ 1 < rank (σ x)) → IsSheeted rank (K w) :=
    fun w h => ⟨fun x hx => (h x (labels_listTree w ▸ hx)).1, fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (labels_listTree (w.map σ) ▸ hx)
      exact (h y hy).2⟩
  have hcap : ∀ (w : List α), (∀ x ∈ w, rank x < 0 ∧ 1 < rank (σ x)) →
      ∃ f g, IsLaneValue (pointLabel S pt) hθ rank ((K w).1.tensor (K w).2)
          (listTree (rimWord pt σ w)) f ∧
        AdjacentCaps (obj := fun x => pointColour S (pt x)) σ (capEval ev hσ)
          (rimWord pt σ w) [] g ∧
        cornerFold S ev hσ w = f ≫ rowCap S g := by
    intro w h
    obtain ⟨f, g, hf, hg, e⟩ := exists_rimEval_eq hθ S ev hσ hinv w h
    refine ⟨f, g, hf, hg, ?_⟩
    rw [cornerFold, ← e, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Iso.inv_hom_id]
    exact (congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)
  obtain ⟨f₀, g₀, hf₀, hg₀, e₀⟩ := hcap w₀ h₀
  obtain ⟨f₁, g₁, hf₁, hg₁, e₁⟩ := hcap w₁ h₁
  obtain ⟨f₂, g₂, hf₂, hg₂, e₂⟩ := hcap w₂ h₂
  refine ⟨_, g₀, g₁, g₂,
    (isLaneValue_bodyLanes hθ (hK w₀ h₀) hA (hK w₁ h₁) hB (hK w₂ h₂) ha hb).comp
      (hf₀.tensor (((hf₁.tensor ((hf₂.whiskerLeft b).whiskerLeft
        (B₁.1.tensor B₁.2))).whiskerLeft ((A₁.1.tensor A₁.2).tensor a)))),
    hg₀, hg₁, hg₂, ?_⟩
  rw [vertexBody_eq, e₀, e₁, e₂]
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm
  have key : ∀ {P P' A Q Q' B b R R' : C} (u : P ⟶ P') (c : P' ⟶ 𝟙_ C) (v : Q ⟶ Q')
      (d : Q' ⟶ 𝟙_ C) (z : R ⟶ R') (e : R' ⟶ 𝟙_ C),
      (u ≫ c) ▷ (A ⊗ (Q ⊗ (B ⊗ (b ⊗ R)))) ≫ (λ_ _).hom ≫ A ◁ ((v ≫ d) ▷ _ ≫ (λ_ _).hom ≫
          B ◁ (b ◁ (z ≫ e) ≫ (ρ_ b).hom)) =
        (u ⊗ₘ A ◁ (v ⊗ₘ B ◁ (b ◁ z))) ≫ c ▷ _ ≫ (λ_ _).hom ≫ A ◁ (d ▷ _ ≫ (λ_ _).hom ≫
          B ◁ (b ◁ e ≫ (ρ_ b).hom)) := by
    intros P P' A Q Q' B b R R' u c v d z e
    have step : ∀ {P P' X X' W : C} (u : P ⟶ P') (c : P' ⟶ 𝟙_ C) (z : X ⟶ X') (e : X' ⟶ W),
        (u ≫ c) ▷ X ≫ (λ_ X).hom ≫ z ≫ e = (u ⊗ₘ z) ≫ c ▷ X' ≫ (λ_ X').hom ≫ e := fun u c z e => by
      simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc,
        whisker_exchange_assoc, leftUnitor_naturality_assoc]
    have inner : (v ≫ d) ▷ (B ⊗ (b ⊗ R)) ≫ (λ_ _).hom ≫ B ◁ (b ◁ (z ≫ e) ≫ (ρ_ b).hom) =
        (v ⊗ₘ B ◁ b ◁ z) ≫ d ▷ _ ≫ (λ_ _).hom ≫ B ◁ (b ◁ e ≫ (ρ_ b).hom) := by
      rw [← step v d (B ◁ b ◁ z), ← MonoidalCategory.whiskerLeft_comp,
        MonoidalCategory.whiskerLeft_comp b, Category.assoc]
    rw [inner, MonoidalCategory.whiskerLeft_comp, step]
  exact key f₀ _ f₁ _ f₂ _

end LatticeConjectures.Skein
