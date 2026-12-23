import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetFamily

/-!
# Renaming the points of words

When the points of a word are renamed by a map that keeps labels and carries the matching to the
new matching, the object of the word stays the same and so do its cups, caps and splittings.

## Main results

* `LatticeConjectures.Reflection.wordCups_map`, `LatticeConjectures.Reflection.bundleCap_map`,
  `LatticeConjectures.Reflection.rimCap_map`, `LatticeConjectures.Reflection.sixSplit_map`.
-/

open CategoryTheory MonoidalCategory FusionTheory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace LatticeConjectures.Reflection

open Modular

universe u v

variable {α β : Type*} (q : α → β)

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (obj : β → C)

/-- A renamed word has the same object. -/
theorem wordObj_map : ∀ l : List α, wordObj obj (l.map q) = wordObj (fun a => obj (q a)) l
  | [] => rfl
  | a :: l => congrArg (obj (q a) ⊗ ·) (wordObj_map l)

/-- A factor in front of equal morphisms. -/
theorem heq_front {A X X' Y Y' Z Z' : C} (hX : X' = X) (hY : Y' = Y) (hZ : Z' = Z)
    {f : X ⟶ Y ⊗ Z} {f' : X' ⟶ Y' ⊗ Z'} (hf : HEq f' f) :
    HEq (A ◁ f' ≫ (α_ A Y' Z').inv) (A ◁ f ≫ (α_ A Y Z).inv) := by
  subst hX hY hZ
  cases hf
  rfl

/-- A factor in front of equal inverses. -/
theorem heq_front_inv {A X X' Y Y' Z Z' : C} (hX : X' = X) (hY : Y' = Y) (hZ : Z' = Z)
    {f : Y ⊗ Z ⟶ X} {f' : Y' ⊗ Z' ⟶ X'} (hf : HEq f' f) :
    HEq ((α_ A Y' Z').hom ≫ A ◁ f') ((α_ A Y Z).hom ≫ A ◁ f) := by
  subst hX hY hZ
  cases hf
  rfl

/-- A renamed concatenation has the same object. -/
theorem wordObj_map_append (l₁ l₂ : List α) :
    wordObj obj (l₁.map q ++ l₂.map q) = wordObj (fun a => obj (q a)) (l₁ ++ l₂) :=
  (congrArg (wordObj obj) List.map_append.symm).trans (wordObj_map q obj _)

/-- Renaming keeps the splitting of a word. -/
theorem appendIso_map : ∀ l₁ l₂ : List α,
    HEq (appendIso obj (l₁.map q) (l₂.map q)).hom (appendIso (fun a => obj (q a)) l₁ l₂).hom ∧
      HEq (appendIso obj (l₁.map q) (l₂.map q)).inv (appendIso (fun a => obj (q a)) l₁ l₂).inv
  | [], l => by
    have key : ∀ {X X' : C}, X' = X →
        HEq (λ_ X').inv (λ_ X).inv ∧ HEq (λ_ X').hom (λ_ X).hom := by
      rintro X X' rfl
      exact ⟨HEq.rfl, HEq.rfl⟩
    exact key (wordObj_map q obj l)
  | a :: l₁, l₂ =>
    ⟨heq_front (wordObj_map_append q obj l₁ l₂) (wordObj_map q obj _) (wordObj_map q obj _)
        (appendIso_map l₁ l₂).1,
      heq_front_inv (wordObj_map_append q obj l₁ l₂) (wordObj_map q obj _) (wordObj_map q obj _)
        (appendIso_map l₁ l₂).2⟩

/-- Equal factors in front of equal morphisms. -/
theorem heq_whiskerLeft {A A' X X' Y Y' : C} (hA : A' = A) (hX : X' = X) (hY : Y' = Y) {f : X ⟶ Y}
    {f' : X' ⟶ Y'} (hf : HEq f' f) : HEq (A' ◁ f') (A ◁ f) := by
  subst hA hX hY
  cases hf
  rfl

/-- Equal morphisms from the unit in front of a word. -/
theorem heq_prefix {X X' Y Y' W W' : C} (hX : X' = X) (hY : Y' = Y) (hW : W' = W)
    {f : 𝟙_ C ⟶ X} {f' : 𝟙_ C ⟶ X'} (hf : HEq f' f) {g : X ⊗ Y ⟶ W} {g' : X' ⊗ Y' ⟶ W'}
    (hg : HEq g' g) :
    HEq ((λ_ Y').inv ≫ f' ▷ Y' ≫ g') ((λ_ Y).inv ≫ f ▷ Y ≫ g) := by
  subst hX hY hW
  cases hf
  cases hg
  rfl

/-- Equal cups round equal morphisms. -/
theorem heq_arch {A B B' W W' Z Z' : C} (hB : B' = B) (hW : W' = W) (hZ : Z' = Z)
    {c : 𝟙_ C ⟶ A ⊗ B} {c' : 𝟙_ C ⟶ A ⊗ B'} (hc : HEq c' c) {g : 𝟙_ C ⟶ W} {g' : 𝟙_ C ⟶ W'}
    (hg : HEq g' g) {p : B ⊗ W ⟶ Z} {p' : B' ⊗ W' ⟶ Z'} (hp : HEq p' p) :
    HEq (c' ≫ A ◁ ((ρ_ B').inv ≫ B' ◁ g' ≫ p')) (c ≫ A ◁ ((ρ_ B).inv ≫ B ◁ g ≫ p)) := by
  subst hB hW hZ
  cases hc
  cases hg
  cases hp
  rfl

variable {σ : α → α} {σ' : β → β}
  {cup : ∀ a, 𝟙_ C ⟶ obj (q a) ⊗ obj (q (σ a))} {cup' : ∀ b, 𝟙_ C ⟶ obj b ⊗ obj (σ' b)}
  (hcup : ∀ a, HEq (cup' (q a)) (cup a))

include hcup in
/-- Renaming keeps cups. -/
theorem isCups_map {l : List α} {f : 𝟙_ C ⟶ wordObj (fun a => obj (q a)) l}
    (h : IsCups (obj := fun a => obj (q a)) σ cup l f) (hq : ∀ a ∈ l, σ' (q a) = q (σ a)) :
    ∃ f', IsCups (obj := obj) σ' cup' (l.map q) f' ∧ HEq f' f := by
  induction h with
  | nil => exact ⟨_, .nil, HEq.rfl⟩
  | @arch a l₁ l₂ f g hf hg ihf ihg =>
    obtain ⟨f₁, hf₁, ef⟩ := ihf fun x hx => hq x (by simp [hx])
    obtain ⟨g₁, hg₁, eg⟩ := ihg fun x hx => hq x (by simp [hx])
    have hqa := hq a List.mem_cons_self
    have hl : q a :: (l₁.map q ++ σ' (q a) :: l₂.map q) = (a :: (l₁ ++ σ a :: l₂)).map q := by
      simp [hqa]
    have hσ : σ' (q a) :: l₂.map q = (σ a :: l₂).map q := by simp [hqa]
    have key : ∀ (m : List β) (_ : q a :: (l₁.map q ++ σ' (q a) :: l₂.map q) = m),
        ∃ f' : 𝟙_ C ⟶ wordObj obj m, IsCups σ' cup' m f' ∧
          HEq f' (archHom σ cup a f g) := by
      rintro m rfl
      refine ⟨_, .arch (q a) hf₁ hg₁, heq_arch (congrArg obj hqa) (wordObj_map q obj l₂) ?_
        (hcup a) eg ?_⟩
      · rw [hσ, ← List.map_append, wordObj_map]
      · refine heq_prefix (wordObj_map q obj l₁)
          ((congrArg (wordObj obj) hσ).trans (wordObj_map q obj _)) ?_ ef ?_
        · rw [hσ, ← List.map_append, wordObj_map]
        · rw [hσ]
          exact (appendIso_map q obj l₁ (σ a :: l₂)).2
    exact key _ hl

/-- Renaming keeps the splitting of a word of six parts. -/
theorem sixSplit_map (l₁ l₂ l₃ l₄ l₅ l₆ : List α) :
    HEq (sixSplit obj (l₁.map q) (l₂.map q) (l₃.map q) (l₄.map q) (l₅.map q) (l₆.map q))
      (sixSplit (fun a => obj (q a)) l₁ l₂ l₃ l₄ l₅ l₆) := by
  simp only [sixSplit]
  have hA := appendIso_map q obj
  have hA' : ∀ l₁ l₂ m, m = l₂.map q → HEq (appendIso obj (l₁.map q) m).hom
      (appendIso (fun a => obj (q a)) l₁ l₂).hom := by
    rintro l₁ l₂ m rfl
    exact (hA l₁ l₂).1
  have hw : ∀ l : List α, ∀ m, m = l.map q → wordObj obj m = wordObj (fun a => obj (q a)) l := by
    rintro l m rfl
    exact wordObj_map q obj l
  refine heq_comp ?_ ?_ ?_ ?_ (heq_whiskerLeft ?_ ?_ ?_ (heq_comp ?_ ?_ ?_ ?_
    (heq_whiskerLeft ?_ ?_ ?_ (heq_comp ?_ ?_ ?_ ?_ (heq_whiskerLeft ?_ ?_ ?_ (heq_comp ?_ ?_ ?_ ?_
      (heq_whiskerLeft ?_ ?_ ?_ (hA l₅ l₆).1)))))))
  all_goals
    first
      | exact wordObj_map q obj _
      | exact hA' _ _ _ (by simp)
      | exact hw _ _ (by simp)
      | exact congrArg₂ (· ⊗ ·) (wordObj_map q obj _) (hw _ _ (by simp))
      | simp only [wordObj_map q obj]

end General

section Points

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {pt : β → M × Bool}
  {σ : α → α} {σ' : β → β} (hq : ∀ a, σ' (q a) = q (σ a))
  (hσ : ∀ a, pt (q (σ a)) = opposite (pt (q a))) (hσ' : ∀ b, pt (σ' b) = opposite (pt b))

/-- Renaming keeps a cup. -/
theorem cupAt_map (a : α) :
    HEq (cupAt (T := T) hσ' (q a)) (cupAt (T := T) (pt := fun a => pt (q a)) hσ a) := by
  have key : ∀ (p p' : M × Bool) (h : p' = opposite p),
      HEq (cup p ≫ pointObj T p ◁ eqToHom (congrArg (pointObj T) h.symm)) (cup (T := T) p) := by
    rintro p _ rfl
    simp
  exact (key _ _ (hσ' (q a))).trans (key _ _ (hσ a)).symm

include hq in
/-- Renaming keeps a cap. -/
theorem capAt_map (a : α) :
    HEq (capAt (T := T) hσ' (q a)) (capAt (T := T) (pt := fun a => pt (q a)) hσ a) := by
  have key : ∀ {X X' : T.Obj} {f : 𝟙_ T.Obj ⟶ X} {f' : 𝟙_ T.Obj ⟶ X'}, X' = X → HEq f' f →
      HEq (adjointHom f') (adjointHom f) := by
    rintro X X' f f' rfl h
    cases h
    rfl
  exact key (by rw [hq]) (cupAt_map q hσ hσ' a)

include hq in
/-- Renaming keeps the cap of a fold. -/
theorem foldCap_map (B : T.Braiding) (a : α) :
    HEq (foldCap (T := T) hσ' B (q a))
      (foldCap (T := T) (pt := fun a => pt (q a)) hσ B a) := by
  have key : ∀ {X X' : T.Obj} {f : X ⟶ 𝟙_ T.Obj} {f' : X' ⟶ 𝟙_ T.Obj} (z : ℂ), X' = X →
      HEq f' f → HEq (z • f') (z • f) := by
    rintro X X' f f' z rfl h
    cases h
    rfl
  exact key _ (by rw [hq]) (capAt_map q hq hσ hσ' a)

include hq in
/-- Renaming keeps nested caps. -/
theorem nestedCap_map : ∀ (w acc : List α) (acc' : List β), acc' = acc.map q →
    HEq (nestedCap (T := T) hσ' (w.map q) acc')
      (nestedCap (T := T) (pt := fun a => pt (q a)) hσ w acc)
  | [], acc, _, rfl => by
    have key : ∀ {X X' : T.Obj}, X' = X → HEq (λ_ X').hom (λ_ X).hom := by
      rintro X X' rfl
      rfl
    exact key (wordObj_map q (fun b => pointObj T (pt b)) acc)
  | a :: w, acc, acc', h => by
    have step : ∀ {P Q Q' X X' A A' : T.Obj} {K : X ⟶ Q ⊗ A} {K' : X' ⟶ Q' ⊗ A'}
        {c : P ⊗ Q ⟶ 𝟙_ T.Obj} {c' : P ⊗ Q' ⟶ 𝟙_ T.Obj}, X' = X → Q' = Q → A' = A → HEq K' K →
        HEq c' c →
        HEq (P ◁ K' ≫ (α_ _ _ _).inv ≫ c' ▷ A' ≫ (λ_ _).hom)
          (P ◁ K ≫ (α_ _ _ _).inv ≫ c ▷ A ≫ (λ_ _).hom) := by
      rintro P Q Q' X X' A A' K K' c c' rfl rfl rfl hK hc
      cases hK
      cases hc
      rfl
    have hacc : σ' (q a) :: acc' = (σ a :: acc).map q := by simp [hq, h]
    have hobj : ∀ w' : List α, wordObj (fun b => pointObj T (pt b))
        (((w'.map q).map σ').reverseAux (σ' (q a) :: acc')) =
          wordObj (fun a => pointObj T (pt (q a))) ((w'.map σ).reverseAux (σ a :: acc)) := by
      intro w'
      rw [hacc, ← wordObj_map q (fun b => pointObj T (pt b))]
      simp [List.reverseAux_eq, hq, Function.comp_def]
    have hw := wordObj_map q (fun b => pointObj T (pt b)) w
    simp only [nestedCap]
    refine heq_comp ?_ ?_ ?_ ?_ (step ?_ ?_ ?_ (nestedCap_map w (σ a :: acc) _ hacc)
      (capAt_map q hq hσ hσ' a))
    · exact congrArg₂ (· ⊗ ·) (congrArg (pointObj T (pt (q a)) ⊗ ·) hw) (hobj w)
    · exact congrArg (pointObj T (pt (q a)) ⊗ ·) (congrArg₂ (· ⊗ ·) hw (hobj w))
    · exact (congrArg (wordObj _) h).trans (wordObj_map q _ acc)
    · have key : ∀ {A B B' Y Y' : T.Obj}, B' = B → Y' = Y →
          HEq (α_ A B' Y').hom (α_ A B Y).hom := by
        rintro A B B' Y Y' rfl rfl
        rfl
      exact key hw (hobj w)
    · exact congrArg₂ (· ⊗ ·) hw (hobj w)
    · rw [hq]
    · exact (congrArg (wordObj _) h).trans (wordObj_map q _ acc)

include hq in
/-- Renaming keeps the caps of two sheets. -/
theorem rimCap_map (B : T.Braiding) : ∀ w : List α,
    HEq (rimCap (T := T) hσ' B (w.map q)) (rimCap (T := T) (pt := fun a => pt (q a)) hσ B w)
  | [] => HEq.rfl
  | a :: w => by
    let _ : BraidedCategory T.Obj := B.braidedCategory
    have step : ∀ {P Q Q' X X' Y Y' : T.Obj}
        {c : (tensor T.Obj).obj (P, Q) ⟶ 𝟙_ T.Obj} {c' : (tensor T.Obj).obj (P, Q') ⟶ 𝟙_ T.Obj}
        {K : (tensor T.Obj).obj (X, Y) ⟶ 𝟙_ T.Obj} {K' : (tensor T.Obj).obj (X', Y') ⟶ 𝟙_ T.Obj},
        Q' = Q → X' = X → Y' = Y → HEq c' c → HEq K' K →
        HEq (pairCap (k' := (P, Q')) (k := (X', Y')) c' K')
          (pairCap (k' := (P, Q)) (k := (X, Y)) c K) := by
      rintro P Q Q' X X' Y Y' c c' K K' rfl rfl rfl hc hK
      cases hc
      cases hK
      rfl
    refine step ?_ (wordObj_map q _ w) ?_ (foldCap_map q hq hσ hσ' B a) (rimCap_map B w)
    · rw [hq]
    · exact (congrArg (wordObj _) (by simp [hq, Function.comp_def])).trans
        (wordObj_map q (fun b => pointObj T (pt b)) (w.map σ))

include hq in
/-- Renaming keeps the cap of a bundle. -/
theorem bundleCap_map (B : T.Braiding) (w : Bool → List α) :
    HEq (bundleCap (T := T) hσ' B fun t => (w t).map q)
      (bundleCap (T := T) (pt := fun a => pt (q a)) hσ B w) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have step : ∀ {X X' Y Y' Z Z' W W' : T.Obj} {f : X ⊗ Y ⟶ 𝟙_ T.Obj} {f' : X' ⊗ Y' ⟶ 𝟙_ T.Obj}
      {g : Z ⊗ W ⟶ 𝟙_ T.Obj} {g' : Z' ⊗ W' ⟶ 𝟙_ T.Obj}, X' = X → Y' = Y → Z' = Z → W' = W →
      HEq f' f → HEq g' g →
      HEq (μ (tensor T.Obj) (X', Z') (Y', W') ≫
          (tensor T.Obj).map (Y := 𝟙_ (T.Obj × T.Obj)) (f', g') ≫ η (tensor T.Obj))
        (μ (tensor T.Obj) (X, Z) (Y, W) ≫
          (tensor T.Obj).map (Y := 𝟙_ (T.Obj × T.Obj)) (f, g) ≫ η (tensor T.Obj)) := by
    rintro X X' Y Y' Z Z' W W' f f' g g' rfl rfl rfl rfl hf hg
    cases hf
    cases hg
    rfl
  have hr : ∀ t, pointsObj T pt (((w t).map q).map σ').reverse =
      pointsObj T (fun a => pt (q a)) ((w t).map σ).reverse := fun t => by
    rw [pointsObj, pointsObj, ← wordObj_map q (fun b => pointObj T (pt b))]
    simp [hq, List.map_reverse, Function.comp_def]
  exact step (wordObj_map q _ _) (hr false) (wordObj_map q _ _) (hr true)
    (nestedCap_map q hq hσ hσ' _ [] [] rfl) (nestedCap_map q hq hσ hσ' _ [] [] rfl)

/-- Renaming keeps the cups of a word that has cups and no point twice. -/
theorem wordCups_map (hinj : Function.Injective q) {l : List α} (hl : l.Nodup)
    (h : ∃ f, IsCups (obj := fun a => pointObj T (pt (q a))) σ (cupAt hσ) l f)
    (hql : ∀ a ∈ l, σ' (q a) = q (σ a)) :
    HEq (wordCups (T := T) hσ' (l.map q)) (wordCups (T := T) (pt := fun a => pt (q a)) hσ l) := by
  obtain ⟨f', hf', e⟩ := isCups_map q (fun b => pointObj T (pt b))
    (cupAt_map q hσ hσ') (isCups_wordCups (T := T) (pt := fun a => pt (q a)) hσ h) hql
  exact (heq_of_eq (IsCups.unique (hl.map hinj) hf' (isCups_wordCups hσ' ⟨f', hf'⟩))).trans e

end Points

end LatticeConjectures.Reflection
