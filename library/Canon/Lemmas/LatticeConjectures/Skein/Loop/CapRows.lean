import Canon.Lemmas.LatticeConjectures.Skein.Loop.CapsWord
import Canon.Lemmas.LatticeConjectures.Skein.Loop.CornerLanes

/-!
# Rows of caps in bracketed rows

A bracketed row of labels is flattened to the word of its labels. In this way the values of
planar arches and of planar caps, which are morphisms of words, are read between bracketed rows,
and rows of caps of neighbours are composed in any bracketing.

## Main definitions

* `LatticeConjectures.Skein.flatten`: the object of a row as the product of its word.
* `LatticeConjectures.Skein.IsCapValue`: a row of caps between two bracketed rows.

## Main results

* `LatticeConjectures.Skein.evalObjIso_inv_eq_flatten`: the two readings of a boundary agree.
* `LatticeConjectures.Skein.IsCapValue.tensor`, `LatticeConjectures.Skein.IsCapValue.rebracket`:
  rows of caps side by side and in other bracketings.
-/

open CategoryTheory MonoidalCategory RibbonGraphB
open LatticeConjectures.Skein.LabelledLanes LatticeConjectures.Modular

universe v u t

noncomputable section

namespace LatticeConjectures.Skein

variable {ι : Type t} {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (pt : ι → C × Bool)

/-- The object of a row as the product of the word of its labels. -/
def flatten : ∀ W : FreeMonoidalCategory ι,
    labelObj pt W ≅ wordObj (fun a => TangleB.RibbonCat.signedObj (pt a)) (labels W)
  | .of a => (ρ_ _).symm ≪≫ (eqToIso (signedObj_eq (pt a)).symm ⊗ᵢ Iso.refl (𝟙_ C))
  | .unit => Iso.refl (𝟙_ C)
  | .tensor X Y => (flatten X ⊗ᵢ flatten Y) ≪≫ (appendIso _ (labels X) (labels Y)).symm

/-- Flattening is a rebracketing to the row of the word. -/
theorem exists_rowMap_flatten : ∀ W : FreeMonoidalCategory ι,
    ∃ s : labelRow pt W ⟶ labelRow pt (listTree (labels W)),
      RibbonDiagramB.rowMap s = (flatten pt W).hom ≫ (treeIso pt (labels W)).hom
  | .of a => ⟨(ρ_ (labelRow pt (.of a))).inv, by
      change (ρ_ _).inv = ((ρ_ _).inv ≫ (eqToHom (signedObj_eq (pt a)).symm ⊗ₘ 𝟙 (𝟙_ C))) ≫
        (eqToHom (signedObj_eq (pt a)) ⊗ₘ 𝟙 (𝟙_ C))
      rw [Category.assoc, tensorHom_comp_tensorHom, eqToHom_trans, Category.comp_id]
      exact ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (id_tensorHom_id _ _).symm))⟩
  | .unit => ⟨𝟙 _, by
      exact (RibbonDiagramB.rowMap_id (labelRow pt .unit)).trans
        (Category.id_comp (𝟙 (𝟙_ C))).symm⟩
  | .tensor X Y => by
      obtain ⟨sX, hX⟩ := exists_rowMap_flatten X
      obtain ⟨sY, hY⟩ := exists_rowMap_flatten Y
      obtain ⟨s, hs⟩ := appendIso_comp_treeIso pt (labels X) (labels Y)
      have hr : RibbonDiagramB.rowMap s ≫ RibbonDiagramB.rowMap (Groupoid.inv s) = 𝟙 _ := by
        rw [← RibbonDiagramB.rowMap_comp, ← RibbonDiagramB.rowMap_id]
        exact RibbonDiagramB.rowMap_eq _ _
      refine ⟨(sX ⊗ₘ sY : labelRow pt (X.tensor Y) ⟶
        labelRow pt ((listTree (labels X)).tensor (listTree (labels Y)))) ≫ Groupoid.inv s, ?_⟩
      have key : ∀ {A A' A'' B B' B'' P Q : C} (a : A ⟶ A') (b : B ⟶ B') (TA : A' ⟶ A'')
          (TB : B' ⟶ B'') (ap : Q ≅ A' ⊗ B') (T : Q ⟶ P) (R : P ⟶ A'' ⊗ B'')
          (r : A'' ⊗ B'' ⟶ P), T ≫ R = ap.hom ≫ (TA ⊗ₘ TB) → R ≫ r = 𝟙 _ →
          ((a ≫ TA) ⊗ₘ (b ≫ TB)) ≫ r = ((a ⊗ₘ b) ≫ ap.inv) ≫ T := by
        intros A A' A'' B B' B'' P Q a b TA TB ap T R r h hR
        rw [← Category.comp_id T, ← hR, reassoc_of% h]
        simp
      refine (RibbonDiagramB.rowMap_comp _ _).trans ((congrArg (· ≫ _)
        (RibbonDiagramB.rowMap_tensor sX sY)).trans ?_)
      rw [hX, hY]
      exact key _ _ _ _ _ _ _ _ hs hr

/-- A rebracketing between the rows of two equal words is trivial on the words. -/
theorem treeIso_comp_rowMap {l l' : List ι} (h : l = l')
    (t : labelRow pt (listTree l) ⟶ labelRow pt (listTree l')) :
    (treeIso pt l).hom ≫ RibbonDiagramB.rowMap t =
      eqToHom (congrArg (wordObj _) h) ≫ (treeIso pt l').hom := by
  subst h
  rw [RibbonDiagramB.rowMap_eq t (𝟙 _), RibbonDiagramB.rowMap_id]
  simp

/-- The row of a word is flattened to the word. -/
theorem flatten_listTree (l : List ι) :
    (flatten pt (listTree l)).hom ≫ eqToHom (congrArg (wordObj _) (labels_listTree l)) =
      (treeIso pt l).inv := by
  obtain ⟨s, hs⟩ := exists_rowMap_flatten pt (listTree l)
  let t : labelRow pt (listTree (labels (listTree l))) ⟶ labelRow pt (listTree l) :=
    eqToHom (by rw [labels_listTree])
  have e : RibbonDiagramB.rowMap (s ≫ t) = 𝟙 _ :=
    (RibbonDiagramB.rowMap_eq _ (𝟙 _)).trans (RibbonDiagramB.rowMap_id _)
  rw [RibbonDiagramB.rowMap_comp, hs, Category.assoc,
    treeIso_comp_rowMap pt (labels_listTree l) t] at e
  rw [← cancel_mono (treeIso pt l).hom, Iso.inv_hom_id, Category.assoc]
  exact e

/-- Flattening commutes with rebracketing. -/
theorem rowMap_comp_flatten {W W' : FreeMonoidalCategory ι} (s : labelRow pt W ⟶ labelRow pt W')
    (h : labels W = labels W') :
    RibbonDiagramB.rowMap s ≫ (flatten pt W').hom =
      (flatten pt W).hom ≫ eqToHom (congrArg (wordObj _) h) := by
  obtain ⟨r, hr⟩ := exists_rowMap_flatten pt W
  obtain ⟨r', hr'⟩ := exists_rowMap_flatten pt W'
  obtain ⟨t, ht⟩ : ∃ t : labelRow pt (listTree (labels W)) ⟶ labelRow pt (listTree (labels W')),
      RibbonDiagramB.rowMap (s ≫ r') = RibbonDiagramB.rowMap (r ≫ t) :=
    ⟨eqToHom (by rw [h]), RibbonDiagramB.rowMap_eq _ _⟩
  rw [RibbonDiagramB.rowMap_comp, RibbonDiagramB.rowMap_comp, hr, hr', Category.assoc,
    treeIso_comp_rowMap pt h t, ← Category.assoc, ← Category.assoc, cancel_mono] at ht
  exact ht

/-- Two rows with the same labels are rebracketings of one another. -/
theorem nonempty_hom_of_labels_eq {W W' : FreeMonoidalCategory ι} (h : labels W = labels W') :
    Nonempty (labelRow pt W ⟶ labelRow pt W') := by
  obtain ⟨s, -⟩ := exists_rowMap_flatten pt W
  obtain ⟨s', -⟩ := exists_rowMap_flatten pt W'
  exact ⟨s ≫ eqToHom (by rw [h]) ≫ inv s'⟩

/-- Flattening commutes with the rebracketing of rows with the same labels. -/
theorem rebracket_comp_flatten {W W' : FreeMonoidalCategory ι} (h : labels W = labels W') :
    LabelledLanes.rebracket pt h ≫ (flatten pt W').hom =
      (flatten pt W).hom ≫ eqToHom (congrArg (wordObj _) h) := by
  obtain ⟨s⟩ := nonempty_hom_of_labels_eq pt h
  rw [← rowMap_eq_rebracket s h, rowMap_comp_flatten pt s h]

/-- The rebracketing of a boundary and the flattening of a row with its labels agree. -/
theorem evalObjIso_inv_eq_flatten {B : Boundary C} {P : ι → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (W : FreeMonoidalCategory ι) (hl : B.pointList = (labels W).map P)
    (h : B.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs
      (labelRow (fun a => ((P a).2.2.1, (P a).2.2.2)) W))
    (e : wordObj (fun a => TangleB.RibbonCat.signedObj ((P a).2.2.1, (P a).2.2.2)) (labels W) =
      Autonomous.listObj TangleB.RibbonCat.signedObj B.colWord) :
    eqToHom e ≫ B.evalObjIso.inv =
      (flatten (fun a => ((P a).2.2.1, (P a).2.2.2)) W).inv ≫ (rowComparison B _ h).inv := by
  obtain ⟨s, hs⟩ := exists_rowMap_flatten (fun a => ((P a).2.2.1, (P a).2.2.2)) W
  have h' := h.trans (RibbonDiagramB.endObjs_eq_of_hom s)
  have hr : (rowComparison B _ h).hom ≫ RibbonDiagramB.rowMap s = (rowComparison B _ h').hom := by
    simp [rowComparison, RibbonDiagramB.rowIso_hom_comp_rowMap]
  rw [hs] at hr
  rw [evalObjIso_inv_eq hl h' e]
  have key : ∀ {A F T R : C} (a : R ≅ A) (f : A ≅ F) (t : F ≅ T) (a' : R ≅ T),
      a.hom ≫ f.hom ≫ t.hom = a'.hom → t.hom ≫ a'.inv = f.inv ≫ a.inv := by
    intros A F T R a f t a' h
    rw [show a' = a ≪≫ f ≪≫ t from Iso.ext h.symm]
    simp
  exact key _ _ _ _ hr

variable {pt} (σ : ι → ι)
  (cap : ∀ a, TangleB.RibbonCat.signedObj (pt a) ⊗ TangleB.RibbonCat.signedObj (pt (σ a)) ⟶ 𝟙_ C)

/-- **A row of caps between bracketed rows.** -/
def IsCapValue (W W' : FreeMonoidalCategory ι) (f : labelObj pt W ⟶ labelObj pt W') : Prop :=
  ∃ g, AdjacentCaps (obj := fun a => TangleB.RibbonCat.signedObj (pt a)) σ cap
      (labels W) (labels W') g ∧
    f = (flatten pt W).hom ≫ g ≫ (flatten pt W').inv

variable {σ cap} {W W' X X' : FreeMonoidalCategory ι}

/-- No cap is a row of caps. -/
theorem isCapValue_id (W : FreeMonoidalCategory ι) : IsCapValue σ cap W W (𝟙 (labelObj pt W)) :=
  ⟨_, AdjacentCaps.refl σ cap _, by simp⟩

/-- Rows of caps side by side are a row of caps. -/
theorem IsCapValue.tensor {f : labelObj pt W ⟶ labelObj pt W'}
    {f' : labelObj pt X ⟶ labelObj pt X'} (hf : IsCapValue σ cap W W' f)
    (hf' : IsCapValue σ cap X X' f') :
    IsCapValue σ cap (W.tensor X) (W'.tensor X')
      (f ⊗ₘ f' : labelObj pt W ⊗ labelObj pt X ⟶ labelObj pt W' ⊗ labelObj pt X') := by
  obtain ⟨g, hg, rfl⟩ := hf
  obtain ⟨g', hg', rfl⟩ := hf'
  refine ⟨_, hg.append hg', ?_⟩
  have key : ∀ {A A' B B' P P' Q Q' M M' : C} (a : A ≅ P) (b : A' ≅ P') (g : P ⟶ Q) (g' : P' ⟶ Q')
      (c : B ≅ Q) (d : B' ≅ Q') (ap : M ≅ P ⊗ P') (ap' : M' ≅ Q ⊗ Q'),
      ((a.hom ≫ g ≫ c.inv) ⊗ₘ (b.hom ≫ g' ≫ d.inv)) =
        ((a ⊗ᵢ b) ≪≫ ap.symm).hom ≫ (ap.hom ≫ (g ⊗ₘ g') ≫ ap'.inv) ≫
          ((c ⊗ᵢ d) ≪≫ ap'.symm).inv := by
    intros
    simp
  exact key _ _ g g' _ _ _ _

/-- A row of caps stays one in other bracketings. -/
theorem IsCapValue.rebracket {f : labelObj pt W ⟶ labelObj pt W'}
    (hf : IsCapValue σ cap W W' f) (h : labels X = labels W) (h' : labels W' = labels X') :
    IsCapValue σ cap X X'
      (LabelledLanes.rebracket pt h ≫ f ≫ LabelledLanes.rebracket pt h') := by
  obtain ⟨g, hg, rfl⟩ := hf
  have key : ∀ {l l₁ l' l₁' : List ι} {g : wordObj _ l ⟶ wordObj _ l'} (e : l₁ = l) (e' : l' = l₁'),
      AdjacentCaps (obj := fun a => TangleB.RibbonCat.signedObj (pt a)) σ cap l l' g →
      AdjacentCaps (obj := fun a => TangleB.RibbonCat.signedObj (pt a)) σ cap l₁ l₁'
        (eqToHom (congrArg (wordObj _) e) ≫ g ≫ eqToHom (congrArg (wordObj _) e')) := by
    rintro _ _ _ _ g rfl rfl hg
    simpa using hg
  refine ⟨_, key h h' hg, ?_⟩
  have e : (flatten pt W').inv ≫ LabelledLanes.rebracket pt h' =
      eqToHom (congrArg (wordObj _) h') ≫ (flatten pt X').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, rebracket_comp_flatten]
  simp only [Category.assoc]
  rw [e, reassoc_of% rebracket_comp_flatten pt h]

/-- Caps of a whole word, on the row of the word, are a row of caps. -/
theorem isCapValue_of_listTree {l : List ι}
    {g : wordObj (fun a => TangleB.RibbonCat.signedObj (pt a)) l ⟶ 𝟙_ C}
    (hg : AdjacentCaps (obj := fun a => TangleB.RibbonCat.signedObj (pt a)) σ cap l [] g) :
    IsCapValue σ cap (listTree l) FreeMonoidalCategory.unit ((treeIso pt l).inv ≫ g) := by
  have key : ∀ {l₁ : List ι} (e : l₁ = l),
      AdjacentCaps (obj := fun a => TangleB.RibbonCat.signedObj (pt a)) σ cap l₁ []
        (eqToHom (congrArg (wordObj _) e) ≫ g) := by
    rintro _ rfl
    simpa using hg
  refine ⟨_, key (labels_listTree l), ?_⟩
  rw [← flatten_listTree pt l]
  have key' : ∀ {A B D Z : C} (f : A ⟶ B) (e : B ⟶ D) (g : D ⟶ Z),
      (f ≫ e) ≫ g = f ≫ (e ≫ g) ≫ 𝟙 Z := by
    intros
    simp
  exact key' _ _ _

/-- A row of caps followed by a rebracketing is a row of caps. -/
theorem IsCapValue.comp_rowMap {f : labelObj pt W ⟶ labelObj pt W'}
    (hf : IsCapValue σ cap W W' f) (h : labels W' = labels X')
    (s : labelRow pt W' ⟶ labelRow pt X') :
    IsCapValue σ cap W X' (f ≫ RibbonDiagramB.rowMap s) := by
  have e := hf.rebracket (rfl : labels W = labels W) h
  rwa [← rowMap_eq_rebracket (𝟙 (labelRow pt W)) rfl, RibbonDiagramB.rowMap_id, Category.id_comp,
    ← rowMap_eq_rebracket s h] at e

/-- A row of caps beside points at rest on the left. -/
theorem IsCapValue.whiskerLeft (X : FreeMonoidalCategory ι) {f : labelObj pt W ⟶ labelObj pt W'}
    (hf : IsCapValue σ cap W W' f) :
    IsCapValue σ cap (X.tensor W) (X.tensor W') (labelObj pt X ◁ f) :=
  (congrArg (IsCapValue σ cap (X.tensor W) (X.tensor W'))
    (id_tensorHom (labelObj pt X) f)).mp ((isCapValue_id X).tensor hf)

/-- A row of caps beside points at rest on the right. -/
theorem IsCapValue.whiskerRight (X : FreeMonoidalCategory ι) {f : labelObj pt W ⟶ labelObj pt W'}
    (hf : IsCapValue σ cap W W' f) :
    IsCapValue σ cap (W.tensor X) (W'.tensor X) (f ▷ labelObj pt X) :=
  (congrArg (IsCapValue σ cap (W.tensor X) (W'.tensor X))
    (tensorHom_id f (labelObj pt X))).mp (hf.tensor (isCapValue_id X))

end LatticeConjectures.Skein
