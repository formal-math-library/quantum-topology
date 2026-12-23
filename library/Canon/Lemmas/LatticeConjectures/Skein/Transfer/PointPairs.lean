import Canon.Lemmas.LatticeConjectures.Skein.Transfer.SwappedPair
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.WindowDual

/-!
# The nested pairs of words of points

Nested cups and caps of a word of points are built from those of its parts by nesting, so in a
ribbon category they are swapped pairs.

## Main definitions

* `LatticeConjectures.Modular.mirrorSplit`, `LatticeConjectures.Modular.mirrorAppend`: the
  partners of a word in front of further points, and of a concatenation.

## Main results

* `LatticeConjectures.Modular.nestedInsert_append`, `LatticeConjectures.Modular.nestedEval_append`:
  nested pairs of a concatenation are the pairs of its parts, nested.
* `LatticeConjectures.Skein.isSwappedPair_nestedEval`: nested pairs are swapped pairs.
* `LatticeConjectures.Skein.isSwappedPair_partnerCap`,
  `LatticeConjectures.Skein.evalTranspose_partnerCap`: the pairs with the partners on the left.
-/

universe w v u t

open CategoryTheory MonoidalCategory BraidedCategory

noncomputable section

namespace LatticeConjectures.Modular

section Split

variable {α : Type t} {C : Type u} [Category.{v} C] [MonoidalCategory C] (obj : α → C) (σ : α → α)

/-- The partners of a word in front of further points. -/
def mirrorSplit (w acc : List α) :
    wordObj obj ((w.map σ).reverseAux acc) ≅
      wordObj obj ((w.map σ).reverseAux []) ⊗ wordObj obj acc :=
  eqToIso (congrArg (wordObj obj) (by simp [List.reverseAux_eq])) ≪≫
    appendIso obj ((w.map σ).reverseAux []) acc

/-- The partners of a concatenation are those of the second part and then those of the first. -/
def mirrorAppend (v u : List α) :
    wordObj obj (((v ++ u).map σ).reverseAux []) ≅
      wordObj obj ((u.map σ).reverseAux []) ⊗ wordObj obj ((v.map σ).reverseAux []) :=
  eqToIso (congrArg (wordObj obj) (by simp)) ≪≫
    appendIso obj ((u.map σ).reverseAux []) ((v.map σ).reverseAux [])

/-- Splitting off `l₃` and then `l₂` is splitting off `l₂ ++ l₃` and then `l₃` from it. -/
theorem appendIso_assoc_of_eq {L L₁₂ l₁ l₂ l₃ : List α} (e : L = l₁ ++ (l₂ ++ l₃))
    (e' : L₁₂ = l₁ ++ l₂) (e'' : L = L₁₂ ++ l₃) :
    eqToHom (congrArg (wordObj obj) e'') ≫ (appendIso obj L₁₂ l₃).hom ≫
        (eqToHom (congrArg (wordObj obj) e') ≫ (appendIso obj l₁ l₂).hom) ▷ _ ≫ (α_ _ _ _).hom =
      eqToHom (congrArg (wordObj obj) e) ≫ (appendIso obj l₁ (l₂ ++ l₃)).hom ≫
        wordObj obj l₁ ◁ (appendIso obj l₂ l₃).hom := by
  subst e'
  simp only [eqToHom_refl, Category.id_comp]
  rw [← appendIso_assoc l₁ l₂ l₃, ← Category.assoc (eqToHom _) (eqToHom _), eqToHom_trans]

/-- The partners of a word with a first point, split. -/
theorem mirrorSplit_cons (a : α) (w acc : List α) :
    (mirrorSplit obj σ (a :: w) acc).hom ≫ (mirrorSplit obj σ w [σ a]).hom ▷ _ ≫
        (α_ _ _ _).hom =
      (mirrorSplit obj σ w (σ a :: acc)).hom ≫
        wordObj obj ((w.map σ).reverseAux []) ◁ (appendIso obj [σ a] acc).hom := by
  simp only [mirrorSplit, Iso.trans_hom, eqToIso.hom, Category.assoc]
  exact appendIso_assoc_of_eq obj (by simp [List.reverseAux_eq]) (by simp [List.reverseAux_eq])
    (by simp [List.reverseAux_eq])

/-- Splitting is natural in equal words. -/
theorem appendIso_congr {l₁ l₁' l₂ l₂' : List α} (e₁ : l₁ = l₁') (e₂ : l₂ = l₂') :
    eqToHom (congrArg (wordObj obj) (congrArg₂ (· ++ ·) e₁ e₂)) ≫ (appendIso obj l₁' l₂').hom =
      (appendIso obj l₁ l₂).hom ≫
        (eqToHom (congrArg (wordObj obj) e₁) ⊗ₘ eqToHom (congrArg (wordObj obj) e₂)) := by
  subst e₁ e₂
  simp

end Split

section Step

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {P B A W R R₀ R₁ : C}

/-- A pair round a word, split off the points behind it. -/
theorem insert_step (c : 𝟙_ C ⟶ P ⊗ B) {k : B ⊗ A ⟶ W ⊗ R} {k₀ : 𝟙_ C ⟶ W ⊗ R₀}
    {k₁ : B ⊗ 𝟙_ C ⟶ W ⊗ R₁} {s : R ≅ R₀ ⊗ (B ⊗ A)} {s₁ : R₁ ≅ R₀ ⊗ (B ⊗ 𝟙_ C)}
    (hk : k ≫ W ◁ s.hom = (λ_ _).inv ≫ k₀ ▷ _ ≫ (α_ _ _ _).hom)
    (hk₁ : k₁ ≫ W ◁ s₁.hom = (λ_ _).inv ≫ k₀ ▷ _ ≫ (α_ _ _ _).hom) {t : R ⟶ R₁ ⊗ A}
    (ht : t ≫ s₁.hom ▷ A ≫ (α_ _ _ _).hom =
      s.hom ≫ R₀ ◁ (B ◁ (λ_ A).inv ≫ (α_ _ _ _).inv)) :
    ((λ_ A).inv ≫ c ▷ A ≫ (α_ _ _ _).hom ≫ P ◁ k ≫ (α_ _ _ _).inv) ≫ (P ⊗ W) ◁ t =
      (λ_ A).inv ≫ ((λ_ _).inv ≫ c ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫ P ◁ k₁ ≫ (α_ _ _ _).inv) ▷ A ≫
        (α_ _ _ _).hom := by
  rw [← cancel_mono ((P ⊗ W) ◁ (s₁.hom ▷ A ≫ (α_ _ _ _).hom))]
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ht]
  calc
    _ = 𝟙 _ ⊗≫ c ▷ A ⊗≫ P ◁ (k ≫ W ◁ s.hom) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ c ▷ A ⊗≫ P ◁ (k₁ ≫ W ◁ s₁.hom) ▷ A ⊗≫ 𝟙 _ := by
      rw [hk, hk₁]; monoidal
    _ = _ := by monoidal

/-- A pair round a capped word, split off the points behind it. -/
theorem eval_step (e : P ⊗ B ⟶ 𝟙_ C) {k : W ⊗ R ⟶ B ⊗ A} {k₀ : W ⊗ R₀ ⟶ 𝟙_ C}
    {k₁ : W ⊗ R₁ ⟶ B ⊗ 𝟙_ C} {s : R ≅ R₀ ⊗ (B ⊗ A)} {s₁ : R₁ ≅ R₀ ⊗ (B ⊗ 𝟙_ C)}
    (hk : k = W ◁ s.hom ≫ (α_ _ _ _).inv ≫ k₀ ▷ _ ≫ (λ_ _).hom)
    (hk₁ : k₁ = W ◁ s₁.hom ≫ (α_ _ _ _).inv ≫ k₀ ▷ _ ≫ (λ_ _).hom) {t : R ⟶ R₁ ⊗ A}
    (ht : t ≫ s₁.hom ▷ A ≫ (α_ _ _ _).hom =
      s.hom ≫ R₀ ◁ (B ◁ (λ_ A).inv ≫ (α_ _ _ _).inv)) :
    (α_ _ _ _).hom ≫ P ◁ k ≫ (α_ _ _ _).inv ≫ e ▷ A ≫ (λ_ A).hom =
      (P ⊗ W) ◁ t ≫ (α_ _ _ _).inv ≫
        ((α_ _ _ _).hom ≫ P ◁ k₁ ≫ (α_ _ _ _).inv ≫ e ▷ 𝟙_ C ≫ (λ_ _).hom) ▷ A ≫
          (λ_ A).hom := by
  subst hk hk₁
  symm
  calc
    _ = 𝟙 _ ⊗≫ P ◁ W ◁ (t ≫ s₁.hom ▷ A ≫ (α_ _ _ _).hom) ⊗≫
        P ◁ (k₀ ▷ (B ⊗ A)) ⊗≫ e ▷ A ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [ht]; monoidal

/-- A pair round a word that continues with a second one. -/
theorem insert_append_step (c : 𝟙_ C ⟶ P ⊗ B) {V U Y R₂ : C} {k : B ⊗ A ⟶ V ⊗ R₁}
    {l : R₁ ⟶ U ⊗ R₂} {i : Y ≅ V ⊗ U} {z : R₂ ⟶ R} {k₂ : B ⊗ A ⟶ Y ⊗ R}
    (h : k₂ = k ≫ V ◁ l ≫ (α_ _ _ _).inv ≫ i.inv ▷ _ ≫ Y ◁ z) :
    (λ_ A).inv ≫ c ▷ A ≫ (α_ _ _ _).hom ≫ P ◁ k₂ ≫ (α_ _ _ _).inv =
      ((λ_ A).inv ≫ c ▷ A ≫ (α_ _ _ _).hom ≫ P ◁ k ≫ (α_ _ _ _).inv) ≫ (P ⊗ V) ◁ l ≫
        (α_ _ _ _).inv ≫ ((α_ _ _ _).hom ≫ P ◁ i.inv) ▷ _ ≫ (P ⊗ Y) ◁ z := by
  subst h; monoidal

/-- A pair round a capped word that continues with a second one. -/
theorem eval_append_step (e : P ⊗ B ⟶ 𝟙_ C) {V U Y R₂ : C} {k : V ⊗ R₁ ⟶ B ⊗ A}
    {l : U ⊗ R₂ ⟶ R₁} {i : Y ≅ V ⊗ U} {z : R ⟶ R₂} {k₂ : Y ⊗ R ⟶ B ⊗ A}
    (h : k₂ = i.hom ▷ _ ≫ _ ◁ z ≫ (α_ _ _ _).hom ≫ V ◁ l ≫ k) :
    (α_ _ _ _).hom ≫ P ◁ k₂ ≫ (α_ _ _ _).inv ≫ e ▷ A ≫ (λ_ A).hom =
      (P ◁ i.hom ≫ (α_ _ _ _).inv) ▷ _ ≫ _ ◁ z ≫ (α_ _ _ _).hom ≫ (P ⊗ V) ◁ l ≫
        (α_ _ _ _).hom ≫ P ◁ k ≫ (α_ _ _ _).inv ≫ e ▷ A ≫ (λ_ A).hom := by
  subst h; monoidal

end Step

section Words

variable {M : Type w} {α : Type t} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {X : M × Bool → C} (ev : ∀ p, X p ⊗ X (opposite p) ⟶ 𝟙_ C) {pt : α → M × Bool} {σ : α → α}
  (hσ : ∀ a, pt (σ a) = opposite (pt a)) (cup : ∀ a, 𝟙_ C ⟶ X (pt a) ⊗ X (pt (σ a)))

/-- The nested cups of a word in front of further points. -/
theorem nestedInsert_acc : ∀ w acc : List α,
    nestedInsert cup w acc ≫ wordObj (fun a => X (pt a)) w ◁
      (mirrorSplit (fun a => X (pt a)) σ w acc).hom =
      (λ_ _).inv ≫ nestedInsert cup w [] ▷ wordObj (fun a => X (pt a)) acc ≫ (α_ _ _ _).hom
  | [], acc => by
    change (λ_ _).inv ≫ 𝟙_ C ◁ (eqToHom rfl ≫ (λ_ (wordObj (fun a => X (pt a)) acc)).inv) =
      (λ_ _).inv ≫ (λ_ (𝟙_ C)).inv ▷ wordObj (fun a => X (pt a)) acc ≫ (α_ _ _ _).hom
    rw [eqToHom_refl, Category.id_comp]
    monoidal
  | a :: w, acc =>
    insert_step (cup a) (nestedInsert_acc w (σ a :: acc)) (nestedInsert_acc w [σ a])
      (mirrorSplit_cons (fun a => X (pt a)) σ a w acc)

/-- The nested caps of a word in front of further points. -/
theorem nestedEval_acc : ∀ w acc : List α,
    nestedEval ev hσ w acc =
      wordObj (fun a => X (pt a)) w ◁
        (mirrorSplit (fun a => X (pt a)) σ w acc).hom ≫ (α_ _ _ _).inv ≫
        nestedEval ev hσ w [] ▷ wordObj (fun a => X (pt a)) acc ≫ (λ_ _).hom
  | [], acc => by
    change (λ_ (wordObj (fun a => X (pt a)) acc)).hom =
      𝟙_ C ◁ (eqToHom rfl ≫ (λ_ (wordObj (fun a => X (pt a)) acc)).inv) ≫
      (α_ _ _ _).inv ≫ (λ_ (𝟙_ C)).hom ▷ wordObj (fun a => X (pt a)) acc ≫ (λ_ _).hom
    rw [eqToHom_refl, Category.id_comp]
    monoidal
  | a :: w, acc =>
    eval_step (capEval ev hσ a) (nestedEval_acc w (σ a :: acc)) (nestedEval_acc w [σ a])
      (mirrorSplit_cons (fun a => X (pt a)) σ a w acc)

/-- The nested cups of a concatenation: those of the first part and, inside, those of the second. -/
theorem nestedInsert_append : ∀ v u acc : List α,
    nestedInsert cup (v ++ u) acc =
      nestedInsert cup v acc ≫ wordObj (fun a => X (pt a)) v ◁
          nestedInsert cup u ((v.map σ).reverseAux acc) ≫
        (α_ _ _ _).inv ≫ (appendIso (fun a => X (pt a)) v u).inv ▷ _ ≫
          wordObj (fun a => X (pt a)) (v ++ u) ◁ eqToHom (congrArg (wordObj (fun a => X (pt a)))
            (show (u.map σ).reverseAux ((v.map σ).reverseAux acc) =
              ((v ++ u).map σ).reverseAux acc by simp [List.reverseAux_eq]))
  | [], u, acc => by
    change nestedInsert cup u acc = (λ_ (wordObj (fun a => X (pt a)) acc)).inv ≫
      𝟙_ C ◁ nestedInsert cup u acc ≫ (α_ _ _ _).inv ≫
        (λ_ (wordObj (fun a => X (pt a)) u)).hom ▷ _ ≫
        wordObj (fun a => X (pt a)) u ◁ eqToHom rfl
    rw [eqToHom_refl]
    monoidal
  | a :: v, u, acc => insert_append_step (cup a) (nestedInsert_append v u (σ a :: acc))

/-- The nested caps of a concatenation: those of the second part inside those of the first. -/
theorem nestedEval_append : ∀ v u acc : List α,
    nestedEval ev hσ (v ++ u) acc =
      (appendIso (fun a => X (pt a)) v u).hom ▷ _ ≫
        _ ◁ eqToHom (congrArg (wordObj (fun a => X (pt a)))
            (show ((v ++ u).map σ).reverseAux acc =
              (u.map σ).reverseAux ((v.map σ).reverseAux acc) by simp [List.reverseAux_eq])) ≫
        (α_ _ _ _).hom ≫ wordObj (fun a => X (pt a)) v ◁
          nestedEval ev hσ u ((v.map σ).reverseAux acc) ≫
          nestedEval ev hσ v acc
  | [], u, acc => by
    change nestedEval ev hσ u acc = (λ_ (wordObj (fun a => X (pt a)) u)).inv ▷ _ ≫ _ ◁ eqToHom rfl ≫
      (α_ _ _ _).hom ≫ 𝟙_ C ◁ nestedEval ev hσ u acc ≫ (λ_ (wordObj (fun a => X (pt a)) acc)).hom
    rw [eqToHom_refl]
    monoidal
  | a :: v, u, acc => eval_append_step (capEval ev hσ a) (nestedEval_append v u (σ a :: acc))

end Words

end LatticeConjectures.Modular

namespace LatticeConjectures.Skein

open Modular

variable {M : Type w} {α : Type t} {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Nest

variable {X : M × Bool → C} (ev : ∀ p, X p ⊗ X (opposite p) ⟶ 𝟙_ C) {pt : α → M × Bool}
  {σ : α → α} (hσ : ∀ a, pt (σ a) = opposite (pt a))
  (cup : ∀ a, 𝟙_ C ⟶ X (pt a) ⊗ X (pt (σ a)))

/-- **The cups of a concatenation are nested**, read back on its two parts. -/
theorem nestCups_nestedInsert (v u : List α) :
    nestCups (nestedInsert cup v []) (nestedInsert cup u []) =
      nestedInsert cup (v ++ u) [] ≫
        ((appendIso (fun a => X (pt a)) v u).hom ⊗ₘ
          (mirrorAppend (fun a => X (pt a)) σ v u).hom) := by
  have h := nestedInsert_acc cup u ((v.map σ).reverseAux [])
  have he : eqToHom (congrArg (wordObj (fun a => X (pt a)))
        (show (u.map σ).reverseAux ((v.map σ).reverseAux []) =
          ((v ++ u).map σ).reverseAux [] by simp [List.reverseAux_eq])) ≫
      (mirrorAppend (fun a => X (pt a)) σ v u).hom =
        (mirrorSplit (fun a => X (pt a)) σ u ((v.map σ).reverseAux [])).hom := by
    simp [mirrorAppend, mirrorSplit]
  rw [nestedInsert_append, nestCups, tensorHom_def, ← h]
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp, ← MonoidalCategory.whiskerLeft_comp, he]
  monoidal

/-- **The caps of a concatenation are nested**, read on its two parts. -/
theorem nestEval_nestedEval (v u : List α) :
    nestedEval ev hσ (v ++ u) [] =
      ((appendIso (fun a => X (pt a)) v u).hom ⊗ₘ (mirrorAppend (fun a => X (pt a)) σ v u).hom) ≫
        nestEval (nestedEval ev hσ u []) (nestedEval ev hσ v []) := by
  have h := nestedEval_acc ev hσ u ((v.map σ).reverseAux [])
  have he : (mirrorAppend (fun a => X (pt a)) σ v u).hom =
      eqToHom (congrArg (wordObj (fun a => X (pt a)))
        (show ((v ++ u).map σ).reverseAux [] =
          (u.map σ).reverseAux ((v.map σ).reverseAux []) by simp [List.reverseAux_eq])) ≫
        (mirrorSplit (fun a => X (pt a)) σ u ((v.map σ).reverseAux [])).hom := by
    simp [mirrorAppend, mirrorSplit]
  rw [nestedEval_append, h, he, nestEval, tensorHom_def]
  generalize (mirrorSplit (fun a => X (pt a)) σ u ((v.map σ).reverseAux [])).hom = s
  generalize nestedEval ev hσ u [] = e₁
  generalize nestedEval ev hσ v [] = e₂
  dsimp only [wordObj] at *
  monoidal

end Nest

section Straight

variable {V V' V'' U U' U'' : C}

/-- Nested caps read through morphisms on their right legs. -/
theorem nestEval_whiskerLeft (p : V'' ⟶ V) (q : U'' ⟶ U) (eV : V' ⊗ V ⟶ 𝟙_ C)
    (eU : U' ⊗ U ⟶ 𝟙_ C) :
    nestEval (V' ◁ p ≫ eV) (U' ◁ q ≫ eU) = _ ◁ (p ⊗ₘ q) ≫ nestEval eV eU := by
  simp only [nestEval, tensorHom_def']
  calc
    _ = 𝟙 _ ⊗≫ U' ◁ ((V' ◁ p ≫ eV) ▷ U'' ≫ 𝟙_ C ◁ q) ⊗≫ eU := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- Nested caps read on their right legs through a morphism that splits. -/
theorem nestEval_split {L W W₂ : C} {g : W ⟶ W₂} {m : W₂ ⟶ V ⊗ U} {f : W ⟶ V'' ⊗ U''}
    {p : V'' ⟶ V} {q : U'' ⟶ U} (h : g ≫ m = f ≫ (p ⊗ₘ q)) (i : L ⟶ U' ⊗ V')
    (eV : V' ⊗ V ⟶ 𝟙_ C) (eU : U' ⊗ U ⟶ 𝟙_ C) :
    L ◁ g ≫ (i ⊗ₘ m) ≫ nestEval eV eU =
      (i ⊗ₘ f) ≫ nestEval (V' ◁ p ≫ eV) (U' ◁ q ≫ eU) := by
  rw [nestEval_whiskerLeft, ← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    Category.comp_id, h]

/-- Cups that straighten against caps, nested, straighten against the caps nested. -/
theorem straight_nestCups {cV : 𝟙_ C ⟶ V ⊗ V'} {cU : 𝟙_ C ⟶ U ⊗ U'} {eV : V' ⊗ V ⟶ 𝟙_ C}
    {eU : U' ⊗ U ⟶ 𝟙_ C}
    (hV : (λ_ V).inv ≫ cV ▷ V ≫ (α_ _ _ _).hom ≫ V ◁ eV ≫ (ρ_ V).hom = 𝟙 V)
    (hU : (λ_ U).inv ≫ cU ▷ U ≫ (α_ _ _ _).hom ≫ U ◁ eU ≫ (ρ_ U).hom = 𝟙 U) :
    (λ_ _).inv ≫ nestCups cV cU ▷ (V ⊗ U) ≫ (α_ _ _ _).hom ≫ (V ⊗ U) ◁ nestEval eV eU ≫
      (ρ_ _).hom = 𝟙 (V ⊗ U) := by
  rw [nestCups, nestEval]
  calc
    _ = 𝟙 _ ⊗≫ cV ▷ (V ⊗ U) ⊗≫ V ◁ (cU ▷ ((V' ⊗ V) ⊗ U) ≫ (U ⊗ U') ◁ (eV ▷ U)) ⊗≫
        V ◁ U ◁ eU ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((λ_ V).inv ≫ cV ▷ V ≫ (α_ _ _ _).hom ≫ V ◁ eV ≫ (ρ_ V).hom) ▷ U ⊗≫
        V ◁ ((λ_ U).inv ≫ cU ▷ U ≫ (α_ _ _ _).hom ≫ U ◁ eU ≫ (ρ_ U).hom) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [hV, hU]; monoidal

/-- A cup that straightens against a cap does so through isomorphisms. -/
theorem straight_congr {c : 𝟙_ C ⟶ V ⊗ V'} {e : V' ⊗ V ⟶ 𝟙_ C}
    (h : (λ_ V).inv ≫ c ▷ V ≫ (α_ _ _ _).hom ≫ V ◁ e ≫ (ρ_ V).hom = 𝟙 V) (i : U ≅ V)
    (j : U' ≅ V') :
    (λ_ U).inv ≫ (c ≫ (i.inv ⊗ₘ j.inv)) ▷ U ≫ (α_ _ _ _).hom ≫
        U ◁ ((j.hom ⊗ₘ i.hom) ≫ e) ≫ (ρ_ U).hom = 𝟙 U := by
  rw [tensorHom_def, tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ c ▷ U ⊗≫ (i.inv ▷ (V' ⊗ U) ≫ U ◁ ((j.inv ≫ j.hom) ▷ U ≫ V' ◁ i.hom ≫ e)) ⊗≫
        𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (c ▷ U ≫ (V ⊗ V') ◁ i.hom) ⊗≫ V ◁ e ⊗≫ i.inv ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, ← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ i.hom ⊗≫ ((λ_ V).inv ≫ c ▷ V ≫ (α_ _ _ _).hom ≫ V ◁ e ≫ (ρ_ V).hom) ⊗≫
        i.inv ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 U := by
      rw [h]
      simp [monoidalComp]

end Straight

variable [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S : M → C}
  {pt : α → M × Bool} {σ : α → α} (hσ : ∀ a, pt (σ a) = opposite (pt a))

/-- The cap and cup of a point and its partner are a swapped pair. -/
theorem isSwappedPair_point (hθ : TensorCat.IsRibbon θ) (p q : M × Bool) (h : q = opposite p) :
    IsSwappedPair θ (pointColour S p ◁ eqToHom (congrArg (pointColour S) h) ≫ pointCap θ S p)
      (pointCup θ S p ≫ pointColour S p ◁ eqToHom (congrArg (pointColour S) h).symm) := by
  subst h
  simp only [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.id_comp]
  obtain ⟨s, _ | _⟩ := p
  · exact isSwappedPair_evaluation (S s)
  · exact isSwappedPair_swap hθ (S s)

/-- **Nested pairs of a word are swapped pairs.** -/
theorem isSwappedPair_nestedEval (hθ : TensorCat.IsRibbon θ) : ∀ w : List α,
    IsSwappedPair θ (nestedEval (pointCap θ S) hσ w []) (nestedInsert (pointCupAt θ S hσ) w [])
  | [] => by
    change IsSwappedPair θ (λ_ (𝟙_ C)).hom (λ_ (𝟙_ C)).inv
    refine ⟨exactPairingUnit, unitors_equal.symm, ?_⟩
    rw [Pivotal.twistedSwap_coevaluation]
    have h : θ.inv.app (𝟙_ C) = 𝟙 (𝟙_ C) := by
      have h := θ.hom_inv_id_app (𝟙_ C)
      rw [hθ.1.app_unit] at h
      exact (Category.id_comp _).symm.trans h
    change ((ρ_ (𝟙_ C)).inv ≫ (β_ (𝟙_ C) (𝟙_ C)).inv) ≫ 𝟙_ C ◁ θ.inv.app (𝟙_ C) = _
    rw [h, braiding_inv_tensorUnit_left, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    monoidal
  | a :: w => by
    have hr : ∀ {P B : C} (e : P ⊗ B ⟶ 𝟙_ C),
        (α_ _ _ _).hom ≫ P ◁ (λ_ (B ⊗ 𝟙_ C)).hom ≫ (α_ _ _ _).inv ≫ e ▷ 𝟙_ C ≫ (λ_ _).hom =
          (ρ_ P).hom ▷ (B ⊗ 𝟙_ C) ≫ P ◁ (ρ_ B).hom ≫ e := fun e => by monoidal
    have hi : ∀ {P B : C} (c : 𝟙_ C ⟶ P ⊗ B),
        (λ_ (𝟙_ C)).inv ≫ c ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫ P ◁ (λ_ (B ⊗ 𝟙_ C)).inv ≫
            (α_ _ _ _).inv =
          c ≫ P ◁ (ρ_ B).inv ≫ (ρ_ P).inv ▷ (B ⊗ 𝟙_ C) := fun c => by monoidal
    have h₁ : IsSwappedPair θ (nestedEval (pointCap θ S) hσ [a] [])
        (nestedInsert (pointCupAt θ S hσ) [a] []) := by
      have h := ((isSwappedPair_point hθ (pt a) (pt (σ a)) (hσ a)).congrRight
        (ρ_ (pointColour S (pt (σ a))))).congr (ρ_ (pointColour S (pt a)))
      simp only [Category.assoc] at h
      change IsSwappedPair θ ((α_ _ _ _).hom ≫ pointColour S (pt a) ◁ (λ_ _).hom ≫
        (α_ _ _ _).inv ≫ capEval (pointCap θ S) hσ a ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom)
        ((λ_ (𝟙_ C)).inv ≫ pointCupAt θ S hσ a ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫
          pointColour S (pt a) ◁ (λ_ _).inv ≫ (α_ _ _ _).inv)
      rw [hr, hi, capEval, pointCupAt]
      simp only [Category.assoc]
      exact h
    have h := (((isSwappedPair_nestedEval hθ w).nest hθ.1 h₁).congrRight
      (mirrorAppend (fun a => pointColour S (pt a)) σ [a] w)).congr
        (appendIso (fun a => pointColour S (pt a)) [a] w)
    have he : nestedEval (pointCap θ S) hσ (a :: w) [] =
        (appendIso (fun a => pointColour S (pt a)) [a] w).hom ▷ _ ≫
          _ ◁ (mirrorAppend (fun a => pointColour S (pt a)) σ [a] w).hom ≫
          nestEval (nestedEval (pointCap θ S) hσ w []) (nestedEval (pointCap θ S) hσ [a] []) := by
      rw [← tensorHom_def_assoc]
      exact nestEval_nestedEval (pointCap θ S) hσ [a] w
    have hc : nestedInsert (pointCupAt θ S hσ) (a :: w) [] =
        nestCups (nestedInsert (pointCupAt θ S hσ) [a] []) (nestedInsert (pointCupAt θ S hσ) w []) ≫
          _ ◁ (mirrorAppend (fun a => pointColour S (pt a)) σ [a] w).inv ≫
            (appendIso (fun a => pointColour S (pt a)) [a] w).inv ▷ _ := by
      rw [nestCups_nestedInsert, tensorHom_def]
      simp
    simp only [Category.assoc] at h
    rw [he, hc]
    exact h

/-- The cup of a point straightens against the cap of its partner, on either side. -/
theorem pointCup_straight (θ : 𝟭 C ≅ 𝟭 C) (S : M → C) (p q r : M × Bool) (h : q = opposite p)
    (h' : r = opposite q) (e : p = r) :
    let c := pointCup θ S p ≫ pointColour S p ◁ eqToHom (congrArg (pointColour S) h).symm
    let d := pointColour S q ◁ eqToHom (congrArg (pointColour S) e) ≫
      pointColour S q ◁ eqToHom (congrArg (pointColour S) h') ≫ pointCap θ S q
    (λ_ _).inv ≫ c ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ d ≫ (ρ_ _).hom = 𝟙 (pointColour S p) ∧
      (ρ_ _).inv ≫ _ ◁ c ≫ (α_ _ _ _).inv ≫ d ▷ _ ≫ (λ_ _).hom = 𝟙 (pointColour S q) := by
  subst h h'
  have z : ∀ {U R : C} (p : ExactPairing U R),
      (λ_ U).inv ≫ (@ExactPairing.coevaluation C _ _ U R p) ▷ U ≫ (α_ _ _ _).hom ≫
          U ◁ (@ExactPairing.evaluation C _ _ U R p) ≫ (ρ_ U).hom = 𝟙 U ∧
        (ρ_ R).inv ≫ R ◁ (@ExactPairing.coevaluation C _ _ U R p) ≫ (α_ _ _ _).inv ≫
          (@ExactPairing.evaluation C _ _ U R p) ▷ R ≫ (λ_ R).hom = 𝟙 R := fun {U R} p =>
    ⟨by rw [@ExactPairing.evaluation_coevaluation_assoc C _ _ U R p]; simp,
      by rw [@ExactPairing.coevaluation_evaluation_assoc C _ _ U R p]; simp⟩
  obtain ⟨s, _ | _⟩ := p <;>
    simp only [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.id_comp]
  · rw [show pointCup θ S (s, false) =
        @ExactPairing.coevaluation C _ _ (S s)ᘁ (S s) (TensorCat.twistedPairing θ (S s)) from
      (Category.assoc _ _ _).symm]
    exact z _
  · exact z _

/-- The nested cups of a word straighten against the nested caps of its partners. -/
theorem nested_straight : ∀ (w l : List α) (hl : (w.map σ).reverseAux [] = l)
    (h : w = (l.map σ).reverseAux []) (_ : ∀ a ∈ w, σ (σ a) = a),
    (λ_ _).inv ≫ (nestedInsert (pointCupAt θ S hσ) w [] ≫
        _ ◁ eqToHom (congrArg (wordObj fun a => pointColour S (pt a)) hl)) ▷ _ ≫
      (α_ _ _ _).hom ≫ _ ◁ (_ ◁ eqToHom (congrArg (wordObj fun a => pointColour S (pt a)) h) ≫
        nestedEval (pointCap θ S) hσ l []) ≫ (ρ_ _).hom =
          𝟙 (wordObj (fun a => pointColour S (pt a)) w)
  | [], l, hl, h, _ => by
    subst hl
    change (λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ eqToHom rfl) ▷ 𝟙_ C ≫
      (α_ _ _ _).hom ≫ 𝟙_ C ◁ (𝟙_ C ◁ eqToHom rfl ≫ (λ_ (𝟙_ C)).hom) ≫ (ρ_ _).hom = 𝟙 _
    simp only [eqToHom_refl]
    monoidal
  | a :: w, l, hl, h, hi => by
    have ha : σ (σ a) = a := hi a List.mem_cons_self
    have hw : w = (((w.map σ).reverseAux []).map σ).reverseAux [] := by
      simp only [List.reverseAux_eq, List.append_nil, List.map_reverse, List.reverse_reverse,
        List.map_map]
      exact ((List.map_congr_left fun b hb => hi b (List.mem_cons_of_mem _ hb)).trans
        (List.map_id _)).symm
    have h₁ := (pointCup_straight θ S (pt a) (pt (σ a)) (pt (σ (σ a))) (hσ a) (hσ (σ a))
      (congrArg pt ha.symm)).1
    have hs : (λ_ _).inv ≫ nestedInsert (pointCupAt θ S hσ) [a] [] ▷ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ (_ ◁ eqToHom (congrArg (wordObj fun a => pointColour S (pt a))
          (congrArg (fun b => [b]) ha.symm)) ≫ nestedEval (pointCap θ S) hσ [σ a] []) ≫
            (ρ_ _).hom = 𝟙 (wordObj (fun a => pointColour S (pt a)) [a]) := by
      have hg : ∀ {P Q R : C} (x : P = R) (c : 𝟙_ C ⟶ P ⊗ Q) (d : Q ⊗ R ⟶ 𝟙_ C),
          (λ_ (P ⊗ 𝟙_ C)).inv ≫
            ((λ_ (𝟙_ C)).inv ≫ c ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫ P ◁ (λ_ (Q ⊗ 𝟙_ C)).inv ≫
              (α_ _ _ _).inv) ▷ (P ⊗ 𝟙_ C) ≫ (α_ _ _ _).hom ≫
            (P ⊗ 𝟙_ C) ◁ ((Q ⊗ 𝟙_ C) ◁ eqToHom (congrArg (· ⊗ 𝟙_ C) x) ≫
              (α_ _ _ _).hom ≫ Q ◁ (λ_ _).hom ≫ (α_ _ _ _).inv ≫ d ▷ 𝟙_ C ≫ (λ_ _).hom) ≫
            (ρ_ _).hom =
          (ρ_ P).hom ≫ ((λ_ P).inv ≫ c ▷ P ≫ (α_ _ _ _).hom ≫
            P ◁ (Q ◁ eqToHom x ≫ d) ≫ (ρ_ P).hom) ≫ (ρ_ P).inv := by
        intro P Q R x c d
        subst x
        simp only [eqToHom_refl]
        monoidal
      exact (hg (congrArg (pointColour S) (congrArg pt ha.symm)) _ _).trans
        ((congrArg (fun k => (ρ_ _).hom ≫ k ≫ (ρ_ _).inv) h₁).trans
          (by rw [Category.id_comp]; exact Iso.hom_inv_id _))
    have hr := nested_straight w _ rfl hw (fun b hb => hi b (List.mem_cons_of_mem _ hb))
    simp only [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.comp_id] at hr
    obtain rfl : l = (w.map σ).reverseAux [] ++ [σ a] := by
      rw [← hl]; simp [List.reverseAux_eq]
    have hn := straight_congr (straight_nestCups hs hr)
      (appendIso (fun a => pointColour S (pt a)) [a] w)
      (appendIso (fun a => pointColour S (pt a)) ((w.map σ).reverseAux []) [σ a])
    have hm : (mirrorAppend (fun a => pointColour S (pt a)) σ [a] w).inv ≫
          eqToHom (congrArg (wordObj fun a => pointColour S (pt a)) hl) =
        (appendIso (fun a => pointColour S (pt a)) ((w.map σ).reverseAux []) [σ a]).inv := by
      simp only [mirrorAppend, Iso.trans_inv, eqToIso.inv, Category.assoc]
      erw [eqToHom_trans, eqToHom_refl, Category.comp_id]
      rfl
    have hN : ∀ {X R R' P Q : C} {x : 𝟙_ C ⟶ P ⊗ Q} {y : 𝟙_ C ⟶ X ⊗ R} {i : X ≅ P} {m : R ≅ Q}
        (_ : x = y ≫ (i.hom ⊗ₘ m.hom)) {g : R ⟶ R'} {f : Q ⟶ R'} (_ : m.inv ≫ g = f),
        y ≫ X ◁ g = x ≫ (i.inv ⊗ₘ f) := by
      intro X R R' P Q x y i m hx g f hf
      subst hx hf
      simp [tensorHom_comp_tensorHom]
    have hc : nestedInsert (pointCupAt θ S hσ) (a :: w) [] ≫
          _ ◁ eqToHom (congrArg (wordObj fun a => pointColour S (pt a)) hl) =
        nestCups (nestedInsert (pointCupAt θ S hσ) [a] []) (nestedInsert (pointCupAt θ S hσ) w []) ≫
          ((appendIso (fun a => pointColour S (pt a)) [a] w).inv ⊗ₘ
            (appendIso (fun a => pointColour S (pt a)) ((w.map σ).reverseAux []) [σ a]).inv) :=
      hN (nestCups_nestedInsert (pointCupAt θ S hσ) [a] w) hm
    have hg : eqToHom (congrArg (wordObj fun a => pointColour S (pt a)) h) ≫
          (mirrorAppend (fun a => pointColour S (pt a)) σ ((w.map σ).reverseAux []) [σ a]).hom =
        (appendIso (fun a => pointColour S (pt a)) [a] w).hom ≫
          (eqToHom (congrArg (wordObj fun a => pointColour S (pt a))
              (congrArg (fun b => [b]) ha.symm)) ⊗ₘ
            eqToHom (congrArg (wordObj fun a => pointColour S (pt a)) hw)) := by
      rw [← appendIso_congr (fun a => pointColour S (pt a))
        (congrArg (fun b => [b]) ha.symm) hw]
      simp only [mirrorAppend, Iso.trans_hom, eqToIso.hom]
      erw [eqToHom_trans_assoc]
      rfl
    have he : _ ◁ eqToHom (congrArg (wordObj fun a => pointColour S (pt a)) h) ≫
          nestedEval (pointCap θ S) hσ ((w.map σ).reverseAux [] ++ [σ a]) [] =
        ((appendIso (fun a => pointColour S (pt a)) ((w.map σ).reverseAux []) [σ a]).hom ⊗ₘ
            (appendIso (fun a => pointColour S (pt a)) [a] w).hom) ≫
          nestEval (_ ◁ eqToHom (congrArg (wordObj fun a => pointColour S (pt a))
              (congrArg (fun b => [b]) ha.symm)) ≫ nestedEval (pointCap θ S) hσ [σ a] [])
            (_ ◁ eqToHom (congrArg (wordObj fun a => pointColour S (pt a)) hw) ≫
              nestedEval (pointCap θ S) hσ ((w.map σ).reverseAux []) []) :=
      (congrArg (_ ≫ ·) (nestEval_nestedEval (pointCap θ S) hσ _ _)).trans
        (nestEval_split hg _ _ _)
    exact ((congrArg₂ (fun c e => (λ_ _).inv ≫ c ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ e ≫ (ρ_ _).hom)
      hc he)).trans hn

section Partners

variable (hσ' : Function.Involutive σ)
include hσ'

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] in
/-- The partners of the partners of a word are the word. -/
theorem wordObj_partner_partner (w : List α) :
    w = (((w.map σ).reverse).map σ).reverseAux [] := by
  simp [List.reverseAux_eq, List.map_reverse, Function.comp_def, hσ' _]

variable (θ S) in
/-- The nested caps of the partners of a word against the word, the partners on the left. -/
def partnerCap (w : List α) :
    wordObj (fun a => pointColour S (pt a)) (w.map σ).reverse ⊗
      wordObj (fun a => pointColour S (pt a)) w ⟶ 𝟙_ C :=
  _ ◁ eqToHom (congrArg (wordObj fun a => pointColour S (pt a))
      (wordObj_partner_partner hσ' w)) ≫
    nestedEval (pointCap θ S) hσ (w.map σ).reverse []

variable (θ S) in
/-- The nested cups of the partners of a word and the word, the partners on the left. -/
def partnerCup (w : List α) :
    𝟙_ C ⟶ wordObj (fun a => pointColour S (pt a)) (w.map σ).reverse ⊗
      wordObj (fun a => pointColour S (pt a)) w :=
  nestedInsert (pointCupAt θ S hσ) (w.map σ).reverse [] ≫
    _ ◁ eqToHom (congrArg (wordObj fun a => pointColour S (pt a))
      (wordObj_partner_partner hσ' w).symm)

/-- The partner pairs of a word are swapped pairs. -/
theorem isSwappedPair_partnerCap (hθ : TensorCat.IsRibbon θ) (w : List α) :
    IsSwappedPair θ (partnerCap θ S hσ hσ' w) (partnerCup θ S hσ hσ' w) := by
  have h := (isSwappedPair_nestedEval (S := S) hσ hθ (w.map σ).reverse).congrRight
    (eqToIso (congrArg (wordObj fun a => pointColour S (pt a))
      (wordObj_partner_partner hσ' w)))
  exact h

/-- **The transposed nested caps of a word are the transpose of its partner caps.** -/
theorem evalTranspose_partnerCap (hθ : TensorCat.IsRibbon θ) (w : List α) :
    evalTranspose (partnerCap θ S hσ hσ' w) =
      capTranspose θ (nestedEval (pointCap θ S) hσ w []) := by
  refine ((isSwappedPair_partnerCap hσ hσ' hθ w).capTranspose_eq _ ?_).symm
  have h := nested_straight (θ := θ) (S := S) hσ (w.map σ).reverse w
    (wordObj_partner_partner hσ' w).symm rfl (fun a _ => hσ' a)
  refine Eq.trans ?_ h
  refine congrArg (fun x => (λ_ _).inv ≫ partnerCup θ S hσ hσ' w ▷ _ ≫ (α_ _ _ _).hom ≫
    _ ◁ x ≫ (ρ_ _).hom) ?_
  exact ((congrArg (· ≫ nestedEval (pointCap θ S) hσ w [])
    (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.id_comp _)).symm

end Partners

end LatticeConjectures.Skein
