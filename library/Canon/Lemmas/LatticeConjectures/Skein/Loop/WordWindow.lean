/-
Words of labels read as words of points.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Loop.VertexValue
import Canon.Lemmas.LatticeConjectures.Skein.Reflection.WordRenaming
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.WindowDual

/-!
# Windows between words of labels

Two words whose letters show the same signed points have the same object. This identification
commutes with splitting a word, with cups of matchings that correspond and with folds, and it
carries the row of a word of labels to the product of a word of points.

## Main definitions

* `LatticeConjectures.Skein.wordWindow`: two words that show the same points.
* `LatticeConjectures.Skein.rowWindow`: a row of labels as a word of points.

## Main results

* `LatticeConjectures.Skein.appendIso_comp_wordWindow`: splitting a word.
* `LatticeConjectures.Skein.rimEval_wordWindow`: the folds of two words.
* `LatticeConjectures.Skein.IsCups.comp_wordWindow`: cups of corresponding matchings.
-/

universe w v u t

open CategoryTheory MonoidalCategory

noncomputable section

namespace LatticeConjectures.Skein

open LatticeConjectures.Modular

variable {M : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (S : M → C) {α γ : Type t} {pt : α → M × Bool} {pt' : γ → M × Bool}

/-- Words that show the same points have the same object. -/
theorem wordObj_eq_of_map_eq {l : List α} {l' : List γ} (h : l.map pt = l'.map pt') :
    wordObj (fun a => pointColour S (pt a)) l = wordObj (fun x => pointColour S (pt' x)) l' :=
  (Reflection.wordObj_map pt (pointColour S) l).symm.trans
    ((congrArg (wordObj (pointColour S)) h).trans
      (Reflection.wordObj_map pt' (pointColour S) l'))

/-- Two words that show the same points. -/
def wordWindow {l : List α} {l' : List γ} (h : l.map pt = l'.map pt') :
    wordObj (fun a => pointColour S (pt a)) l ≅ wordObj (fun x => pointColour S (pt' x)) l' :=
  eqToIso (wordObj_eq_of_map_eq S h)

/-- The row of a word of labels as the product of a word of points. -/
def rowWindow {l : List α} {l' : List γ} (h : l.map pt = l'.map pt') :
    LabelledLanes.labelObj (fun a => (S (pt a).1, (pt a).2)) (listTree l) ≅
      wordObj (fun x => pointColour S (pt' x)) l' :=
  (treeIso (fun a => (S (pt a).1, (pt a).2)) l).symm ≪≫ wordWindow S h

/-- **Splitting commutes with windows.** -/
theorem appendIso_comp_wordWindow {l₁ l₂ : List α} {l₁' l₂' : List γ}
    (h₁ : l₁.map pt = l₁'.map pt') (h₂ : l₂.map pt = l₂'.map pt') :
    (appendIso (fun a => pointColour S (pt a)) l₁ l₂).hom ≫
        ((wordWindow S h₁).hom ⊗ₘ (wordWindow S h₂).hom) =
      (wordWindow S (l := l₁ ++ l₂) (l' := l₁' ++ l₂') (by simp [h₁, h₂])).hom ≫
        (appendIso (fun x => pointColour S (pt' x)) l₁' l₂').hom := by
  have h : HEq (appendIso (fun a => pointColour S (pt a)) l₁ l₂).hom
      (appendIso (fun x => pointColour S (pt' x)) l₁' l₂').hom :=
    (Reflection.appendIso_map pt (pointColour S) l₁ l₂).1.symm.trans
      ((by rw [h₁, h₂] : HEq (appendIso (pointColour S) (l₁.map pt) (l₂.map pt)).hom
        (appendIso (pointColour S) (l₁'.map pt') (l₂'.map pt')).hom).trans
          (Reflection.appendIso_map pt' (pointColour S) l₁' l₂').1)
  have key : ∀ {X X' A A' B B' : C} (hX : X = X') (hA : A = A') (hB : B = B') {f : X ⟶ A ⊗ B}
      {g : X' ⟶ A' ⊗ B'}, HEq f g →
      f ≫ (eqToHom hA ⊗ₘ eqToHom hB) = eqToHom hX ≫ g := by
    rintro X X' A A' B B' rfl rfl rfl f g rfl
    simp
  exact key (wordObj_eq_of_map_eq S (l := l₁ ++ l₂) (l' := l₁' ++ l₂') (by simp [h₁, h₂]))
    (wordObj_eq_of_map_eq S h₁) (wordObj_eq_of_map_eq S h₂) h

variable [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {σ : α → α} {σ' : γ → γ}

/-- **Folds commute with windows.** -/
theorem rimEval_wordWindow (ev : ∀ p, pointColour S p ⊗ pointColour S (opposite p) ⟶ 𝟙_ C)
    (hσ : ∀ a, pt (σ a) = opposite (pt a)) (hσ' : ∀ x, pt' (σ' x) = opposite (pt' x)) :
    ∀ {l : List α} {l' : List γ} (h : l.map pt = l'.map pt')
      (h' : (l.map σ).map pt = (l'.map σ').map pt'),
      ((wordWindow S h).hom ⊗ₘ (wordWindow S h').hom) ≫ rimEval ev hσ' l' = rimEval ev hσ l
  | [], [], _, _ => by
    rw [rimEval, rimEval]
    exact (congrArg (· ≫ (λ_ (𝟙_ C)).hom) (id_tensorHom_id _ _)).trans (Category.id_comp _)
  | a :: l, x :: l', h, h' => by
    have hh : l.map pt = l'.map pt' := (List.cons.inj h).2
    have hh' : (l.map σ).map pt = (l'.map σ').map pt' := (List.cons.inj h').2
    have ha : pt a = pt' x := (List.cons.inj h).1
    have ha' : pt (σ a) = pt' (σ' x) := (List.cons.inj h').1
    have key : ∀ {A A' B B' U U' V V' : C} (eA : A = A') (eB : B = B') (eU : U = U') (eV : V = V')
        (e : A ⊗ B ⟶ 𝟙_ C) (e' : A' ⊗ B' ⟶ 𝟙_ C) (k : U ⊗ V ⟶ 𝟙_ C) (k' : U' ⊗ V' ⟶ 𝟙_ C),
        HEq e e' → (eqToHom eU ⊗ₘ eqToHom eV) ≫ k' = k →
        ∀ (p : A ⊗ U = A' ⊗ U') (q : B ⊗ V = B' ⊗ V'),
          (eqToHom p ⊗ₘ eqToHom q) ≫ tensorδ _ _ _ _ ≫ (e' ⊗ₘ k') ≫ (λ_ _).hom =
            tensorδ _ _ _ _ ≫ (e ⊗ₘ k) ≫ (λ_ _).hom := by
      rintro A A' B B' U U' V V' rfl rfl rfl rfl e e' k k' rfl hk p q
      simp only [eqToHom_refl, id_tensorHom_id, Category.id_comp] at hk ⊢
      rw [hk]
    have he : ∀ (p p' q q' : M × Bool) (eq : q = opposite p) (eq' : q' = opposite p'), p = p' →
        HEq (pointColour S p ◁ eqToHom (congrArg (pointColour S) eq) ≫ foldEval ev p)
          (pointColour S p' ◁ eqToHom (congrArg (pointColour S) eq') ≫ foldEval ev p') := by
      rintro p p' q q' rfl rfl rfl
      rfl
    rw [rimEval, rimEval]
    exact key (congrArg (pointColour S) ha) (congrArg (pointColour S) ha')
      (wordObj_eq_of_map_eq S hh) (wordObj_eq_of_map_eq S hh') _ _ _ _
      (he _ _ _ _ (hσ a) (hσ' x) ha) (rimEval_wordWindow ev hσ hσ' hh hh')
      (congrArg₂ (· ⊗ ·) (congrArg (pointColour S) ha) (wordObj_eq_of_map_eq S hh))
      (congrArg₂ (· ⊗ ·) (congrArg (pointColour S) ha') (wordObj_eq_of_map_eq S hh'))
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

omit [BraidedCategory C] [RightRigidCategory C] in
/-- A matching of a renamed word is one of the word. -/
theorem IsCups.exists_pullback {β : Type t} {τ : β → β} {obj' : α → C} {obj : β → C}
    {cup' : ∀ a, 𝟙_ C ⟶ obj' a ⊗ obj' (σ a)} (cup : ∀ y, 𝟙_ C ⟶ obj y ⊗ obj (τ y)) {q : β → α}
    (hq : Function.Injective q) (hc : ∀ y, σ (q y) = q (τ y)) {l : List α}
    {g : 𝟙_ C ⟶ wordObj obj' l} (hg : IsCups σ cup' l g) :
    ∀ m : List β, l = m.map q → ∃ f, IsCups (obj := obj) τ cup m f := by
  induction hg with
  | nil =>
    intro m hm
    rw [List.map_eq_nil_iff.1 hm.symm]
    exact ⟨_, .nil⟩
  | @arch a l₁ l₂ _ _ _ _ ih₁ ih₂ =>
    intro m hm
    obtain ⟨y, r, rfl, rfl, hr⟩ := List.map_eq_cons_iff.1 hm.symm
    obtain ⟨m₁, r', rfl, h₁, hr'⟩ := List.map_eq_append_iff.1 hr
    obtain ⟨z, m₂, rfl, hz, h₂⟩ := List.map_eq_cons_iff.1 hr'
    obtain rfl : z = τ y := hq (hz.trans (hc y))
    obtain ⟨f₁, hf₁⟩ := ih₁ m₁ h₁.symm
    obtain ⟨f₂, hf₂⟩ := ih₂ m₂ h₂.symm
    exact ⟨_, .arch y hf₁ hf₂⟩

/-- **Cups of corresponding matchings commute with windows.** The matchings correspond through
injective renamings of one word. -/
theorem IsCups.comp_wordWindow {β : Type t} {τ : β → β}
    (hσ' : ∀ x, pt' (σ' x) = opposite (pt' x)) {i : β → α} {f : β → γ}
    (hi : Function.Injective i) (hf : Function.Injective f) (hp : ∀ y, pt (i y) = pt' (f y))
    (hci : ∀ y, σ (i y) = i (τ y)) (hcf : ∀ y, σ' (f y) = f (τ y)) {m : List β} (hm : m.Nodup)
    {g : 𝟙_ C ⟶ wordObj (fun a => pointColour S (pt a)) (m.map i)}
    {cup : ∀ a, 𝟙_ C ⟶ pointColour S (pt a) ⊗ pointColour S (pt (σ a))}
    (hcup : ∀ y (e : pt (σ (i y)) = opposite (pt (i y))), cup (i y) = pointCup θ S (pt (i y)) ≫
      pointColour S (pt (i y)) ◁ eqToHom (congrArg (pointColour S) e).symm)
    (hg : IsCups σ cup (m.map i) g)
    {g' : 𝟙_ C ⟶ wordObj (fun x => pointColour S (pt' x)) (m.map f)}
    (hg' : IsCups σ' (fun x => pointCup θ S (pt' x) ≫
      pointColour S (pt' x) ◁ eqToHom (congrArg (pointColour S) (hσ' x)).symm) (m.map f) g')
    (h : (m.map i).map pt = (m.map f).map pt') :
    g ≫ (wordWindow S h).hom = g' := by
  have hpair : ∀ (p p' q q' : M × Bool) (e : q = opposite p) (e' : q' = opposite p'), p = p' →
      HEq (pointCup θ S p ≫ pointColour S p ◁ eqToHom (congrArg (pointColour S) e).symm)
        (pointCup θ S p' ≫ pointColour S p' ◁ eqToHom (congrArg (pointColour S) e').symm) := by
    rintro p p' q q' rfl rfl rfl
    rfl
  let p : β → M × Bool := fun y => pt (i y)
  have hσi : ∀ y, pt (σ (i y)) = opposite (pt (i y)) := fun y => by
    rw [hci, hp, hp, ← hcf, hσ']
  have hτ : ∀ y, p (τ y) = opposite (p y) := fun y => by rw [← hσi, hci]
  let cup₀ : ∀ y, 𝟙_ C ⟶ pointColour S (p y) ⊗ pointColour S (p (τ y)) := fun y =>
    pointCup θ S (p y) ≫ pointColour S (p y) ◁ eqToHom (congrArg (pointColour S) (hτ y)).symm
  obtain ⟨g₀, hg₀⟩ := IsCups.exists_pullback (obj := fun y => pointColour S (p y)) cup₀ hi hci hg m
    rfl
  obtain ⟨g₁, hg₁, e₁⟩ := Reflection.isCups_map i (fun a => pointColour S (pt a)) (σ' := σ)
    (cup := cup₀) (cup' := cup)
    (fun y => by rw [hcup y (hσi y)]; exact hpair _ _ _ _ (hσi y) (hτ y) rfl) hg₀
    (fun y _ => hci y)
  have e : HEq g' g₀ := by
    have step : ∀ (p' : β → M × Bool) (hτ' : ∀ y, p' (τ y) = opposite (p' y)), p' = p →
        ∀ g₂ : 𝟙_ C ⟶ wordObj (fun y => pointColour S (p' y)) m,
          IsCups τ (fun y => pointCup θ S (p' y) ≫
            pointColour S (p' y) ◁ eqToHom (congrArg (pointColour S) (hτ' y)).symm) m g₂ →
          HEq g₂ g₀ := by
      rintro p' hτ' rfl g₂ hg₂
      exact heq_of_eq (hg₀.unique hm hg₂)
    obtain ⟨g₂, hg₂⟩ := IsCups.exists_pullback (obj := fun y => pointColour S (pt' (f y)))
      (fun y => pointCup θ S (pt' (f y)) ≫ pointColour S (pt' (f y)) ◁
        eqToHom (congrArg (pointColour S) ((congrArg pt' (hcf y)).symm.trans (hσ' (f y)))).symm)
      hf hcf hg' m rfl
    obtain ⟨g₃, hg₃, e₃⟩ := Reflection.isCups_map f (fun x => pointColour S (pt' x))
      (cup := fun y => pointCup θ S (pt' (f y)) ≫ pointColour S (pt' (f y)) ◁
        eqToHom (congrArg (pointColour S) ((congrArg pt' (hcf y)).symm.trans (hσ' (f y)))).symm)
      (cup' := fun x => pointCup θ S (pt' x) ≫
        pointColour S (pt' x) ◁ eqToHom (congrArg (pointColour S) (hσ' x)).symm)
      (fun y => hpair _ _ _ _ (hσ' (f y))
        ((congrArg pt' (hcf y)).symm.trans (hσ' (f y))) rfl) hg₂ (fun y _ => hcf y)
    rw [← hg'.unique (hm.map hf) hg₃]
    exact e₃.trans (step _ (fun y => (congrArg pt' (hcf y)).symm.trans (hσ' (f y)))
      (funext fun y => (hp y).symm) g₂ hg₂)
  rw [← hg.unique (hm.map hi) hg₁]
  have key : ∀ {X X' : C} (hX : X = X') {a : 𝟙_ C ⟶ X} {b : 𝟙_ C ⟶ X'}, HEq b a →
      a ≫ eqToHom hX = b := by
    rintro X X' rfl a b h
    cases h
    simp
  exact key (wordObj_eq_of_map_eq S h) (e.trans e₁.symm)

end LatticeConjectures.Skein
