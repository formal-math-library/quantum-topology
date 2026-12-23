/-
The end of a visit leaves an open vertex of words.
-/
import Canon.Lemmas.LatticeConjectures.Modular.CapValue
import Canon.Lemmas.LatticeConjectures.Modular.SheetCombing
import Canon.Lemmas.LatticeConjectures.Modular.VisitState

/-!
# The end of a visit leaves

An end that stands in front of the legs leaves for the bundle of one of the three edges: it goes
past the points before that bundle and is put in its place there, in its sheet. The other sheet
has nothing to do, the sheet of the end gets the cups of all its points, times the scalar of the
exchange of the pair if the partner of the end comes first in the word.

## Main results

* `frontVertex_exit_fst`, `frontVertex_exit_snd`, `frontVertex_exit_root`: the same for any word
  in front of the legs.
* `endVertex_exit_fst`, `endVertex_exit_snd`, `endVertex_exit_root`: the end leaves.
-/

open CategoryTheory MonoidalCategory FusionTheory Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type*}
  {pt : α → M × Bool}

section Sheets

variable [BraidedCategory T.Obj] [DecidableEq α] {τ : α → α}
  (hτ : ∀ a, pt (τ a) = opposite (pt a))

omit [DecidableEq α] in
/-- An interleaving of no point with a word is that word. -/
theorem Splits.nil_left {w w' : List α} (h : Splits [] w w') :
    w' = w ∧ wordShuffle (T := T) pt [] w w' ≍ (λ_ (pointsObj T pt w)).hom :=
  (h.isShuffle (T := T) (pt := pt)).of_nil_left rfl

omit [DecidableEq α] in
/-- In the sheet without the end nothing happens on the first leg. -/
theorem closedSheet_exit_fst (w₀ w₁ w₂ w₂' w₃ w₄ w₅ : List α) (hs : Splits [] w₂ w₂') :
    closedSheet hτ (w₀ ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄ ++ w₅))))) (sixIso _ w₀ w₁ w₂ w₃ w₄ w₅) ≫
        _ ◁ (((α_ _ _ _).inv ≫ (β_ (𝟙_ T.Obj) (pointsObj T pt w₁)).hom ▷ _ ≫ (α_ _ _ _).hom) ≫
          _ ◁ ((α_ _ _ _).inv ≫ (𝟙 _ ▷ pointsObj T pt w₂ ≫ wordShuffle pt [] w₂ w₂') ▷ _)) =
      wordCups hτ (w₀ ++ (w₁ ++ (w₂' ++ (w₃ ++ (w₄ ++ w₅))))) ≫
        (sixIso _ w₀ w₁ w₂' w₃ w₄ w₅).hom := by
  obtain ⟨rfl, e⟩ := Splits.nil_left (T := T) (pt := pt) hs
  rw [eq_of_heq e, closedSheet, id_whiskerRight, Category.id_comp, braiding_tensorUnit_left]
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  monoidal

omit [DecidableEq α] in
/-- In the sheet without the end nothing happens on the second leg. -/
theorem closedSheet_exit_snd (w₀ w₁ w₂ w₃ w₄ w₄' w₅ : List α) (hs : Splits [] w₄ w₄') :
    closedSheet hτ (w₀ ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄ ++ w₅))))) (sixIso _ w₀ w₁ w₂ w₃ w₄ w₅) ≫
        _ ◁ (((α_ _ _ _).inv ≫ (β_ (𝟙_ T.Obj) (pointsObj T pt w₁)).hom ▷ _ ≫ (α_ _ _ _).hom) ≫
          _ ◁ (((α_ _ _ _).inv ≫ (β_ (𝟙_ T.Obj) (pointsObj T pt w₂)).hom ▷ _ ≫ (α_ _ _ _).hom) ≫
            _ ◁ (((α_ _ _ _).inv ≫ (β_ (𝟙_ T.Obj) (pointsObj T pt w₃)).hom ▷ _ ≫ (α_ _ _ _).hom) ≫
              _ ◁ ((α_ _ _ _).inv ≫
                (𝟙 _ ▷ pointsObj T pt w₄ ≫ wordShuffle pt [] w₄ w₄') ▷ _)))) =
      wordCups hτ (w₀ ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄' ++ w₅))))) ≫
        (sixIso _ w₀ w₁ w₂ w₃ w₄' w₅).hom := by
  obtain ⟨rfl, e⟩ := Splits.nil_left (T := T) (pt := pt) hs
  rw [eq_of_heq e, closedSheet, id_whiskerRight, Category.id_comp]
  simp only [braiding_tensorUnit_left, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  monoidal

omit [DecidableEq α] in
/-- In the sheet without the end nothing happens on the root. -/
theorem closedSheet_exit_root (w₀ w₀' w₁ w₂ w₃ w₄ w₅ : List α)
    {H : pointsObj T pt [] ⊗ pointsObj T pt w₀ ⟶ pointsObj T pt w₀'}
    (s : IsShuffle (fun a => pointObj T (pt a)) [] w₀ w₀' H) :
    closedSheet hτ (w₀ ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄ ++ w₅))))) (sixIso _ w₀ w₁ w₂ w₃ w₄ w₅) ≫
        (α_ _ _ _).inv ≫
          (pointsObj T pt w₀ ◁ 𝟙 _ ≫ (β_ (𝟙_ T.Obj) (pointsObj T pt w₀)).inv ≫ H) ▷ _ =
      wordCups hτ (w₀' ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄ ++ w₅))))) ≫
        (sixIso _ w₀' w₁ w₂ w₃ w₄ w₅).hom := by
  obtain ⟨rfl, e⟩ := IsShuffle.of_nil_left s rfl
  rw [eq_of_heq e, closedSheet, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    braiding_inv_tensorUnit_left]
  monoidal

variable {z : α} (hτi : Function.Involutive τ) {c : ℂ}
  (hc : cupAt hτ z ≫ (β_ (pointObj T (pt z)) (pointObj T (pt (τ z)))).hom =
    c • (cupAt hτ (τ z) ≫
      pointObj T (pt (τ z)) ◁ eqToHom (congrArg (fun a => pointObj T (pt a)) (hτi z))))
include hτi hc

/-- In its sheet the end leaves for the first leg. -/
theorem openSheet_exit_fst (w₀ w₁ w₂ w₂' w₃ w₄ w₅ : List α) (hs : Splits [z] w₂ w₂')
    (hl : (w₀ ++ (w₁ ++ (w₂' ++ (w₃ ++ (w₄ ++ w₅))))).Nodup)
    (hy : τ z ∈ w₀ ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄ ++ w₅)))))
    (hf : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ)
      ((w₀ ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄ ++ w₅))))).filter fun x => decide (x ≠ τ z)) f)
    (hk : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ)
      (w₀ ++ (w₁ ++ (w₂' ++ (w₃ ++ (w₄ ++ w₅))))) f) :
    openSheet hτ z (w₀ ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄ ++ w₅))))) (sixIso _ w₀ w₁ w₂ w₃ w₄ w₅) ≫
        _ ◁ (((α_ _ _ _).inv ≫ (β_ (pointObj T (pt z)) (pointsObj T pt w₁)).hom ▷ _ ≫
            (α_ _ _ _).hom) ≫ _ ◁ ((α_ _ _ _).inv ≫ singlePush T pt z w₂ w₂' ▷ _)) =
      (if (w₀ ++ (w₁ ++ (w₂' ++ (w₃ ++ (w₄ ++ w₅))))).idxOf (τ z) <
          (w₀ ++ (w₁ ++ (w₂' ++ (w₃ ++ (w₄ ++ w₅))))).idxOf z then c else 1) •
        (wordCups hτ (w₀ ++ (w₁ ++ (w₂' ++ (w₃ ++ (w₄ ++ w₅))))) ≫
          (sixIso _ w₀ w₁ w₂' w₃ w₄ w₅).hom) := by
  have s := (((isShuffle_singlePush (T := T) (pt := pt) ⟨_, hs.isShuffle⟩).intoPart
    (w₃ ++ (w₄ ++ w₅)) (appendIso _ w₃ (w₄ ++ w₅) ≪≫
      whiskerLeftIso _ (appendIso _ w₄ w₅))).pastPart w₁).pushPast w₀
  rw [← pushPast_trans] at s
  refine Eq.trans ?_ (openSheet_comp_push hτ hτi hc s hl hy hf hk)
  simp only [pushPast, pushInto, Iso.refl_hom, Iso.refl_inv, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Category.comp_id, Category.assoc]
  rfl

/-- In its sheet the end leaves for the second leg. -/
theorem openSheet_exit_snd (w₀ w₁ w₂ w₃ w₄ w₄' w₅ : List α) (hs : Splits [z] w₄ w₄')
    (hl : (w₀ ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄' ++ w₅))))).Nodup)
    (hy : τ z ∈ w₀ ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄ ++ w₅)))))
    (hf : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ)
      ((w₀ ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄ ++ w₅))))).filter fun x => decide (x ≠ τ z)) f)
    (hk : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ)
      (w₀ ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄' ++ w₅))))) f) :
    openSheet hτ z (w₀ ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄ ++ w₅))))) (sixIso _ w₀ w₁ w₂ w₃ w₄ w₅) ≫
        _ ◁ (((α_ _ _ _).inv ≫ (β_ (pointObj T (pt z)) (pointsObj T pt w₁)).hom ▷ _ ≫
            (α_ _ _ _).hom) ≫
          _ ◁ (((α_ _ _ _).inv ≫ (β_ (pointObj T (pt z)) (pointsObj T pt w₂)).hom ▷ _ ≫
              (α_ _ _ _).hom) ≫
            _ ◁ (((α_ _ _ _).inv ≫ (β_ (pointObj T (pt z)) (pointsObj T pt w₃)).hom ▷ _ ≫
                (α_ _ _ _).hom) ≫
              _ ◁ ((α_ _ _ _).inv ≫ singlePush T pt z w₄ w₄' ▷ _)))) =
      (if (w₀ ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄' ++ w₅))))).idxOf (τ z) <
          (w₀ ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄' ++ w₅))))).idxOf z then c else 1) •
        (wordCups hτ (w₀ ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄' ++ w₅))))) ≫
          (sixIso _ w₀ w₁ w₂ w₃ w₄' w₅).hom) := by
  have s := (((((isShuffle_singlePush (T := T) (pt := pt) ⟨_, hs.isShuffle⟩).pushInto
    w₅).pushPast w₃).pushPast w₂).pushPast w₁).pushPast w₀
  refine Eq.trans ?_ (openSheet_comp_push hτ hτi hc
    (a := sixIso (fun a => pointObj T (pt a)) w₀ w₁ w₂ w₃ w₄ w₅)
    (b := sixIso (fun a => pointObj T (pt a)) w₀ w₁ w₂ w₃ w₄' w₅)
    (m := pushPast (Iso.refl _) (pushPast (Iso.refl _) (pushPast (Iso.refl _)
      (pushInto (Iso.refl _) (singlePush T pt z w₄ w₄') (Iso.refl _)) (Iso.refl _)) (Iso.refl _))
        (Iso.refl _)) (by
      simp only [sixIso, pushPast_trans, pushPast_conj, pushInto_conj]
      exact s) hl hy hf hk)
  simp only [pushPast, pushInto, Iso.refl_hom, Iso.refl_inv, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Category.comp_id, Category.assoc]

/-- In its sheet the end leaves for the root. -/
theorem openSheet_exit_root (w₀ w₀' w₁ w₂ w₃ w₄ w₅ : List α)
    {H : pointsObj T pt [z] ⊗ pointsObj T pt w₀ ⟶ pointsObj T pt w₀'}
    (s : IsShuffle (fun a => pointObj T (pt a)) [z] w₀ w₀' H)
    (hl : (w₀' ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄ ++ w₅))))).Nodup)
    (hy : τ z ∈ w₀ ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄ ++ w₅)))))
    (hf : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ)
      ((w₀ ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄ ++ w₅))))).filter fun x => decide (x ≠ τ z)) f)
    (hk : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ)
      (w₀' ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄ ++ w₅))))) f) :
    openSheet hτ z (w₀ ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄ ++ w₅))))) (sixIso _ w₀ w₁ w₂ w₃ w₄ w₅) ≫
        (α_ _ _ _).inv ≫
          (pointsObj T pt w₀ ◁ (ρ_ (pointObj T (pt z))).inv ≫
            (β_ (pointsObj T pt [z]) (pointsObj T pt w₀)).inv ≫ H) ▷ _ =
      (if (w₀' ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄ ++ w₅))))).idxOf (τ z) <
          (w₀' ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄ ++ w₅))))).idxOf z then c else 1) •
        (wordCups hτ (w₀' ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄ ++ w₅))))) ≫
          (sixIso _ w₀' w₁ w₂ w₃ w₄ w₅).hom) := by
  have s₀ : IsShuffle (fun a => pointObj T (pt a)) [z] w₀ w₀'
      ((ρ_ (pointObj T (pt z))).hom ▷ _ ≫ (ρ_ (pointObj T (pt z))).inv ▷ _ ≫ H) := by
    rw [hom_inv_whiskerRight_assoc]
    exact s
  have s₁ := s₀.intoPart (w₁ ++ (w₂ ++ (w₃ ++ (w₄ ++ w₅))))
    (appendIso _ w₁ (w₂ ++ (w₃ ++ (w₄ ++ w₅))) ≪≫ whiskerLeftIso _
      (appendIso _ w₂ (w₃ ++ (w₄ ++ w₅)) ≪≫ whiskerLeftIso _
        (appendIso _ w₃ (w₄ ++ w₅) ≪≫ whiskerLeftIso _ (appendIso _ w₄ w₅))))
  rw [pushInto_conj] at s₁
  refine Eq.trans ?_ (openSheet_comp_pushInto hτ hτi hc s₁ hl hy hf hk)
  rw [← BraidedCategory.braiding_inv_naturality_right_assoc]
  rfl

end Sheets

section Frame

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  {R R' q j' K₀ A A' K₁ B B' K₂ : C × C} {S : C} (e : (tensor C).obj q ≅ S)
  (n : 𝟙_ (C × C) ⟶ R ⊗ (q ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))))))
  (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C)
  (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) (a b : C)

/-- An open vertex with its first leg changed. -/
theorem openVertex_map_fst (m : 𝟙_ (C × C) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))))) (g : A ⟶ A') :
    openVertex (m ≫ R ◁ K₀ ◁ (g ▷ (K₁ ⊗ (B ⊗ K₂)))) κ₀ κ₁ κ₂ a b =
      openVertex m κ₀ κ₁ κ₂ a b ≫ (tensor C).obj R ◁ (((tensor C).map g ▷ a) ▷ _) := by
  have h := openVertex_map m (𝟙 R) (𝟙 K₀) g (𝟙 K₁) (𝟙 B) (𝟙 K₂) κ₀ κ₁ κ₂ a b
  simpa [id_tensorHom, tensorHom_id] using h

/-- An open vertex with its second leg changed. -/
theorem openVertex_map_snd (m : 𝟙_ (C × C) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))))) (g : B ⟶ B') :
    openVertex (m ≫ R ◁ K₀ ◁ A ◁ K₁ ◁ (g ▷ K₂)) κ₀ κ₁ κ₂ a b =
      openVertex m κ₀ κ₁ κ₂ a b ≫ (tensor C).obj R ◁ (_ ◁ ((tensor C).map g ▷ b)) := by
  have h := openVertex_map m (𝟙 R) (𝟙 K₀) (𝟙 A) (𝟙 K₁) g (𝟙 K₂) κ₀ κ₁ κ₂ a b
  simpa [id_tensorHom, tensorHom_id] using h

/-- An open vertex with its root side changed. -/
theorem openVertex_map_root (m : 𝟙_ (C × C) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))))) (g : R ⟶ R') :
    openVertex (m ≫ g ▷ _) κ₀ κ₁ κ₂ a b =
      openVertex m κ₀ κ₁ κ₂ a b ≫ (tensor C).map g ▷ _ := by
  have h := openVertex_map m g (𝟙 K₀) (𝟙 A) (𝟙 K₁) (𝟙 B) (𝟙 K₂) κ₀ κ₁ κ₂ a b
  simpa [id_tensorHom, tensorHom_id] using h

/-- A word split off and put back is changed as a word. -/
theorem split_comp_put {p : C × C} {x : S ⟶ (tensor C).obj j'} {j : q ⟶ j'} {p' : C × C}
    (hx : e.hom ≫ x = (tensor C).map j) (g : j' ⊗ p ⟶ p') (c : C) :
    split q p c ≫ e.hom ▷ ((tensor C).obj p ⊗ c) ≫ (α_ S _ c).inv ≫
        (x ▷ (tensor C).obj p ≫ μ (tensor C) j' p ≫ (tensor C).map g) ▷ c =
      (tensor C).map (j ▷ p ≫ g) ▷ c := by
  calc
    _ = (δ (tensor C) q p ≫ (e.hom ≫ x) ▷ (tensor C).obj p ≫ μ (tensor C) j' p ≫
          (tensor C).map g) ▷ c := by
      rw [split]; monoidal
    _ = _ := by
      rw [hx, μ_natural_left_assoc, Functor.Monoidal.δ_μ_assoc, Functor.map_comp]

/-- An end leaves for the first leg and is put in its place there. -/
theorem frontVertex_exit_fst {x : S ⟶ (tensor C).obj j'} {j : q ⟶ j'}
    (hx : e.hom ≫ x = (tensor C).map j) (g : j' ⊗ A ⟶ A') :
    frontVertex e n κ₀ κ₁ κ₂ a b ≫ (tensor C).obj R ◁ ((α_ S _ _).inv ≫
        (((α_ S _ a).inv ≫ (x ▷ (tensor C).obj A ≫ μ (tensor C) j' A ≫ (tensor C).map g) ▷ a) ⊗ₘ
          (ρ_ ((tensor C).obj B ⊗ b)).hom)) =
      openVertex (n ≫ R ◁ ((shift q K₀ _).hom ≫
        K₀ ◁ ((α_ q A _).inv ≫ (j ▷ A ≫ g) ▷ _))) κ₀ κ₁ κ₂ a b := by
  have key : ∀ {Q W A₁ B₁ X : C} (f : Q ⟶ W) (y : W ⊗ A₁ ⟶ X),
      (f ▷ (A₁ ⊗ B₁) ≫ W ◁ (A₁ ◁ (ρ_ B₁).inv)) ≫ (α_ W A₁ _).inv ≫ (y ⊗ₘ (ρ_ B₁).hom) =
        (α_ Q A₁ B₁).inv ≫ (f ▷ A₁ ≫ y) ▷ B₁ := by
    intros
    simp only [tensorHom_def]
    monoidal
  rw [frontVertex, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, key,
    MonoidalCategory.whiskerLeft_comp, reassoc_of% markedVertex_firstLeg n κ₀ κ₁ κ₂ a b,
    ← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight, split_comp_put e hx,
    ← openVertex_map_fst]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- An end leaves for the second leg and is put in its place there. -/
theorem frontVertex_exit_snd {o : Bool}
    (he : ∀ y : C, (half q y).hom ≫ y ◁ e.hom = e.hom ▷ y ≫ (BraidSlide.crossing o S y).hom)
    {x : S ⟶ (tensor C).obj j'} {j : q ⟶ j'} (hx : e.hom ≫ x = (tensor C).map j)
    (g : j' ⊗ B ⟶ B') :
    frontVertex e n κ₀ κ₁ κ₂ a b ≫ (tensor C).obj R ◁
        ((BraidSlide.place o S [(tensor C).obj A ⊗ a, (tensor C).obj B ⊗ b] 1).hom ≫
          _ ◁ (S ◁ (ρ_ _).hom ≫ (α_ S _ b).inv ≫
            (x ▷ (tensor C).obj B ≫ μ (tensor C) j' B ≫ (tensor C).map g) ▷ b)) =
      openVertex (n ≫ R ◁ ((shift q K₀ _).hom ≫ K₀ ◁ ((shift q A _).hom ≫
        A ◁ ((shift q K₁ _).hom ≫ K₁ ◁ ((α_ q B K₂).inv ≫ (j ▷ B ≫ g) ▷ _)))))
        κ₀ κ₁ κ₂ a b := by
  have key : ∀ (y : C) {Z X : C} (f : S ⊗ Z ⟶ X),
      (e.hom ▷ (y ⊗ Z) ≫ S ◁ (y ◁ (ρ_ Z).inv)) ≫
          (BraidSlide.place o S [y, Z] 1).hom ≫ y ◁ (S ◁ (ρ_ Z).hom ≫ f) =
        pass q y Z ≫ y ◁ (e.hom ▷ Z ≫ f) := by
    intro y Z X f
    change _ ≫ ((BraidSlide.pass o S y (Z ⊗ 𝟙_ C)).hom ≫ y ◁ 𝟙 (S ⊗ (Z ⊗ 𝟙_ C))) ≫ _ = _
    rw [MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.assoc,
      BraidSlide.pass_naturality_assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← whiskerLeft_comp_assoc S, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, MonoidalCategory.whiskerLeft_comp, pass]
    simp only [Category.assoc]
    rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, he]
    simp only [BraidSlide.pass, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc,
      comp_whiskerRight, associator_inv_naturality_left_assoc]
  rw [frontVertex, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, key,
    MonoidalCategory.whiskerLeft_comp, reassoc_of% markedVertex_secondLeg n κ₀ κ₁ κ₂ a b,
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
    split_comp_put e hx, ← openVertex_map_snd]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- An end leaves for the root, where it is capped with the bundle of the root edge. -/
theorem frontVertex_exit_root {Z Z₁ W X : C} {κR : Z ⊗ (tensor C).obj R ⟶ 𝟙_ C}
    {κR' : W ⊗ (tensor C).obj R' ⟶ 𝟙_ C} {κ : Z₁ ⊗ (tensor C).obj j' ⟶ 𝟙_ C}
    {sh : Z₁ ⊗ Z ⟶ W} {g : R ⊗ j' ⟶ R'} {i : X ⟶ Z₁} {cap : X ⊗ S ⟶ 𝟙_ C} {j : q ⟶ j'}
    (hR : (sh ⊗ₘ (tensor C).map g) ≫ κR' = (Z₁ ⊗ Z) ◁ δ (tensor C) R j' ≫ (α_ _ _ _).hom ≫
      Z₁ ◁ ((α_ _ _ _).inv ≫ κR ▷ _ ≫ (λ_ _).hom) ≫ κ)
    (hi : (i ⊗ₘ (tensor C).map j) ≫ κ = X ◁ e.hom ≫ cap) :
    (α_ X Z (a ⊗ b)).hom ≫ X ◁ (Z ◁ (frontVertex e n κ₀ κ₁ κ₂ a b ≫
          (tensor C).obj R ◁ (S ◁ (_ ◁ (ρ_ ((tensor C).obj B ⊗ b)).hom))) ≫
        (α_ _ _ _).inv ≫ κR ▷ _ ≫ (λ_ _).hom) ≫ (α_ _ _ _).inv ≫ cap ▷ _ ≫ (λ_ _).hom =
      (i ▷ Z ≫ sh) ▷ (a ⊗ b) ≫ W ◁ openVertex (n ≫ (α_ R q _).inv ≫ (R ◁ j ≫ g) ▷ _)
          κ₀ κ₁ κ₂ a b ≫ (α_ _ _ _).inv ≫ κR' ▷ _ ≫ (λ_ _).hom := by
  have h₀ : frontVertex e n κ₀ κ₁ κ₂ a b ≫
      (tensor C).obj R ◁ (S ◁ (_ ◁ (ρ_ ((tensor C).obj B ⊗ b)).hom)) =
        markedVertex n κ₀ κ₁ κ₂ a b ≫ (tensor C).obj R ◁ (e.hom ▷ _) := by
    rw [frontVertex, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp S, ← MonoidalCategory.whiskerLeft_comp,
      Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  rw [h₀, markedVertex_root, ← Category.assoc n, openVertex_map_root]
  generalize openVertex _ κ₀ κ₁ κ₂ a b = ov
  symm
  calc
    _ = (X ⊗ Z) ◁ ov ≫ (α_ _ _ _).inv ≫
        (((i ▷ Z ≫ sh) ⊗ₘ (tensor C).map (R ◁ j ≫ g)) ≫ κR') ▷ _ ≫ (λ_ _).hom := by
      rw [← whisker_exchange_assoc, tensorHom_def']
      monoidal
    _ = (X ⊗ Z) ◁ ov ≫ (α_ _ _ _).inv ≫
        ((X ⊗ Z) ◁ (δ (tensor C) R q ≫ _ ◁ e.hom) ≫ (α_ _ _ _).hom ≫
          X ◁ ((α_ _ _ _).inv ≫ κR ▷ _ ≫ (λ_ _).hom) ≫ cap) ▷ _ ≫ (λ_ _).hom := by
      congr 4
      calc
        _ = (i ▷ Z ⊗ₘ (tensor C).map (R ◁ j)) ≫ (sh ⊗ₘ (tensor C).map g) ≫ κR' := by
          rw [tensorHom_comp_tensorHom_assoc, Functor.map_comp]
        _ = (X ⊗ Z) ◁ δ (tensor C) R q ≫ (α_ _ _ _).hom ≫
            X ◁ ((α_ _ _ _).inv ≫ κR ▷ _ ≫ (λ_ _).hom) ≫ (i ⊗ₘ (tensor C).map j) ≫ κ := by
          rw [hR, tensorHom_def', Category.assoc, ← whisker_exchange_assoc,
            ← whiskerLeft_comp_assoc, ← δ_natural_right, whiskerLeft_comp_assoc,
            associator_naturality_left_assoc, ← whisker_exchange_assoc,
            associator_naturality_right_assoc, ← whiskerLeft_comp_assoc X,
            associator_inv_naturality_right_assoc]
          have hin : (Z ⊗ _) ◁ (tensor C).map j ≫ κR ▷ _ ≫ (λ_ _).hom =
              (κR ▷ _ ≫ (λ_ _).hom) ≫ (tensor C).map j := by
            rw [whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]
          rw [hin, tensorHom_def']
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        _ = _ := by
          have hin : Z ◁ _ ◁ e.hom ≫ (α_ _ _ _).inv ≫ κR ▷ S ≫ (λ_ S).hom =
              ((α_ _ _ _).inv ≫ κR ▷ _ ≫ (λ_ _).hom) ≫ e.hom := by
            rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
              leftUnitor_naturality, Category.assoc, Category.assoc]
          have hmove : (X ⊗ Z) ◁ _ ◁ e.hom ≫ (α_ X Z _).hom ≫
              X ◁ ((α_ _ _ _).inv ≫ κR ▷ S ≫ (λ_ S).hom) ≫ cap =
              (α_ X Z _).hom ≫ X ◁ ((α_ _ _ _).inv ≫ κR ▷ _ ≫ (λ_ _).hom) ≫ X ◁ e.hom ≫ cap := by
            rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc X, hin,
              MonoidalCategory.whiskerLeft_comp, Category.assoc]
          rw [hi, MonoidalCategory.whiskerLeft_comp (X ⊗ Z), Category.assoc, hmove]
    _ = _ := by rw [split]; monoidal

end Frame

variable {σ τ : α → α}

/-- A scalar in the sheets of an open vertex comes out. -/
theorem openVertex_smul (B : T.Braiding) {R K₀ A K₁ B' K₂ : T.Obj × T.Obj} {c : ℂ}
    {n m : 𝟙_ (T.Obj × T.Obj) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B' ⊗ K₂))))}
    (h : (n.1 ⊗ₘ n.2) = c • (m.1 ⊗ₘ m.2))
    (κ₀ : (tensor T.Obj).obj K₀ ⟶ 𝟙_ T.Obj) (κ₁ : (tensor T.Obj).obj K₁ ⟶ 𝟙_ T.Obj)
    (κ₂ : (tensor T.Obj).obj K₂ ⟶ 𝟙_ T.Obj) (a b : T.Obj) :
    letI := B.braidedCategory
    openVertex n κ₀ κ₁ κ₂ a b = c • openVertex m κ₀ κ₁ κ₂ a b := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have hm : (tensor T.Obj).map n = c • (tensor T.Obj).map m := h
  simp only [openVertex, create, hm, Linear.comp_smul, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp]

variable (hσ : ∀ a, pt (σ a) = opposite (pt a)) (B : T.Braiding)

/-- A scalar behind the root side comes out. -/
theorem capRoot_smul (w : Bool → List α) {X Y : T.Obj} (c : ℂ)
    (f : letI := B.braidedCategory
      X ⟶ (tensor T.Obj).obj (pointsPair T pt (fun top => ((w top).map σ).reverse)) ⊗ Y) :
    capRoot hσ B w (c • f) = c • capRoot hσ B w f := by
  simp only [capRoot, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]

variable (T pt) in
/-- An end as a word of one point in its sheet. -/
noncomputable def endPush (z : α) :
    ∀ t : Bool, endPair T pt z t ⟶ pointsPair T pt (singleWords t z)
  | true => ((𝟙 (𝟙_ T.Obj), (ρ_ (pointObj T (pt z))).inv) : (_, _) ⟶ (_, _))
  | false => (((ρ_ (pointObj T (pt z))).inv, 𝟙 (𝟙_ T.Obj)) : (_, _) ⟶ (_, _))

/-- The end read as a bundle of one point. -/
theorem endIso_comp_singleBundle (z : α) : ∀ t : Bool,
    (endIso (T := T) (rfl : pt z = pt z) t).hom ≫ (pointEq rfl).inv ≫
      (singleBundle T pt z t).hom = (tensor T.Obj).map (endPush T pt z t)
  | true => by
    change ((λ_ _).hom ≫ 𝟙 _) ≫ 𝟙 _ ≫ (ρ_ _).inv ≫ (λ_ _).inv =
      𝟙 (𝟙_ T.Obj) ⊗ₘ (ρ_ (pointObj T (pt z))).inv
    monoidal
  | false => by
    change ((ρ_ _).hom ≫ 𝟙 _) ≫ 𝟙 _ ≫ (ρ_ _).inv ≫ (ρ_ _).inv =
      (ρ_ (pointObj T (pt z))).inv ⊗ₘ 𝟙 (𝟙_ T.Obj)
    monoidal

/-- The end passes an object as the string does. -/
theorem half_endPair (z : α) (y : T.Obj) : ∀ t : Bool,
    letI := B.braidedCategory
    (half (endPair T pt z t) y).hom ≫ y ◁ (endIso (T := T) (rfl : pt z = pt z) t).hom =
      (endIso (T := T) (rfl : pt z = pt z) t).hom ▷ y ≫
        (BraidSlide.crossing t (pointObj T (pt z)) y).hom := by
  intro t
  let _ : BraidedCategory T.Obj := B.braidedCategory
  cases t <;>
    simp only [half, endPair, endIso, pointEq, eqToIso_refl, Iso.trans_refl, Iso.trans_hom,
      Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, BraidSlide.crossing,
      braiding_tensorUnit_left, braiding_inv_tensorUnit_right] <;>
    monoidal

variable (T pt σ) in
/-- An end as the word opposite a word of one point at the root. -/
noncomputable def rootPush (z : α) : ∀ t : Bool, endPair T pt (σ z) t ⟶
    pointsPair T pt (fun top => ((singleWords t z top).map σ).reverse)
  | true => ((𝟙 (𝟙_ T.Obj), (ρ_ (pointObj T (pt (σ z)))).inv) : (_, _) ⟶ (_, _))
  | false => (((ρ_ (pointObj T (pt (σ z)))).inv, 𝟙 (𝟙_ T.Obj)) : (_, _) ⟶ (_, _))

/-- The cap of a bundle of one point is the cap of that point. -/
theorem singleBundle_comp_bundleCap (z : α) : ∀ t : Bool,
    letI := B.braidedCategory
    ((singleBundle T pt z t).hom ⊗ₘ (tensor T.Obj).map (rootPush T pt σ z t)) ≫
        bundleCap hσ B (singleWords t z) =
      pointObj T (pt z) ◁ (endIso (T := T) (rfl : pt (σ z) = pt (σ z)) t).hom ≫ capAt hσ z := by
  intro t
  let _ : BraidedCategory T.Obj := B.braidedCategory
  cases t
  · change (((ρ_ _).inv ≫ (ρ_ _).inv) ⊗ₘ ((ρ_ (pointObj T (pt (σ z)))).inv ⊗ₘ 𝟙 (𝟙_ T.Obj))) ≫
      tensorμ (pointObj T (pt z) ⊗ 𝟙_ T.Obj) (𝟙_ T.Obj) (pointObj T (pt (σ z)) ⊗ 𝟙_ T.Obj)
        (𝟙_ T.Obj) ≫
      (((α_ _ _ _).hom ≫ _ ◁ (λ_ _).hom ≫ (α_ _ _ _).inv ≫ capAt hσ z ▷ _ ≫ (λ_ _).hom) ⊗ₘ
        (λ_ _).hom) ≫ (λ_ (𝟙_ T.Obj)).hom = _ ◁ ((ρ_ _).hom ≫ 𝟙 _) ≫ capAt hσ z
    simp only [tensorμ, braiding_tensorUnit_left]
    monoidal
  · change (((ρ_ _).inv ≫ (λ_ _).inv) ⊗ₘ (𝟙 (𝟙_ T.Obj) ⊗ₘ (ρ_ (pointObj T (pt (σ z)))).inv)) ≫
      tensorμ (𝟙_ T.Obj) (pointObj T (pt z) ⊗ 𝟙_ T.Obj) (𝟙_ T.Obj)
        (pointObj T (pt (σ z)) ⊗ 𝟙_ T.Obj) ≫
      ((λ_ _).hom ⊗ₘ
        ((α_ _ _ _).hom ≫ _ ◁ (λ_ _).hom ≫ (α_ _ _ _).inv ≫ capAt hσ z ▷ _ ≫ (λ_ _).hom)) ≫
        (λ_ (𝟙_ T.Obj)).hom = _ ◁ ((λ_ _).hom ≫ 𝟙 _) ≫ capAt hσ z
    simp only [tensorμ, braiding_tensorUnit_right]
    monoidal

variable (hτ : ∀ a, pt (τ a) = opposite (pt a)) [DecidableEq α] (hτi : Function.Involutive τ)
  {z : α} {p : M × Bool} (hz : pt z = p) (t : Bool) {R R' F F' S S' : Bool → List α}
  {C : Fin 3 → List α}

/-- The end leaves for the first leg. -/
theorem endVertex_exit_fst (hs : ∀ top, Splits (singleWords t z top) (F top) (F' top)) {c : ℂ}
    (hc : letI := B.braidedCategory
      cupAt hτ z ≫ (BraidSlide.crossing t (pointObj T (pt z)) (pointObj T (pt (τ z)))).hom =
      c • (cupAt hτ (τ z) ≫
        pointObj T (pt (τ z)) ◁ eqToHom (congrArg (fun a => pointObj T (pt a)) (hτi z))))
    (hy : τ z ∈ (VertexWords.mk R F S C).word σ t)
    (hf : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ)
      (((VertexWords.mk R F S C).word σ t).filter fun x => decide (x ≠ τ z)) f)
    (hW : (VertexWords.mk R F' S C).HasCups T σ hτ) (a b : T.Obj) :
    letI := B.braidedCategory
    capRoot hσ B R (endVertex hσ hτ B ⟨R, F, S, C⟩ hz t a b) ≫
        (α_ (pointObj T p) _ _).inv ≫
        (((α_ _ _ _).inv ≫ ((((pointEq hz).inv ≫ (singleBundle T pt z t).hom) ▷ wordBundle T pt F) ≫
          bundleShuffle B pt (singleWords t z) F F') ▷ a) ⊗ₘ (ρ_ (wordBundle T pt S ⊗ b)).hom) =
      (if ((VertexWords.mk R F' S C).word σ t).idxOf (τ z) <
          ((VertexWords.mk R F' S C).word σ t).idxOf z then c else 1) •
        (wordFamily hσ hτ B ⟨R, F', S, C⟩).app a b := by
  subst hz
  let _ : BraidedCategory T.Obj := B.braidedCategory
  rw [capRoot_comp, wordFamily_eq_capRoot]
  refine Eq.trans (congrArg (capRoot hσ B R) ?_) (capRoot_smul hσ B R _ _)
  refine (frontVertex_exit_fst _ _ _ _ _ a b (endIso_comp_singleBundle z t)
    ((@wordShuffle _ _ _ T _ (reverseBraiding T.Obj) pt _ _ _, wordShuffle pt _ _ _) :
      pointsPair T pt (singleWords t z) ⊗ pointsPair T pt F ⟶ pointsPair T pt F')).trans
    (openVertex_smul B ?_ _ _ _ a b)
  simp only [sixSplit_eq]
  cases t
  · refine (congrArg₂ (· ⊗ₘ ·) ?_ (closedSheet_exit_fst hτ _ _ _ _ _ _ _ (hs true))).trans
      (smul_tensorHom _ _ _)
    let _ := reverseBraiding T.Obj
    exact openSheet_exit_fst hτ hτi hc _ _ _ _ _ _ _ (hs false) (hW false).1 hy hf (hW false).2
  · refine (congrArg₂ (· ⊗ₘ ·) ?_ (openSheet_exit_fst hτ hτi hc _ _ _ _ _ _ _ (hs true)
      (hW true).1 hy hf (hW true).2)).trans (tensorHom_smul _ _ _)
    let _ := reverseBraiding T.Obj
    exact closedSheet_exit_fst hτ _ _ _ _ _ _ _ (hs false)

/-- The end leaves for the second leg. -/
theorem endVertex_exit_snd (hs : ∀ top, Splits (singleWords t z top) (S top) (S' top)) {c : ℂ}
    (hc : letI := B.braidedCategory
      cupAt hτ z ≫ (BraidSlide.crossing t (pointObj T (pt z)) (pointObj T (pt (τ z)))).hom =
      c • (cupAt hτ (τ z) ≫
        pointObj T (pt (τ z)) ◁ eqToHom (congrArg (fun a => pointObj T (pt a)) (hτi z))))
    (hy : τ z ∈ (VertexWords.mk R F S C).word σ t)
    (hf : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ)
      (((VertexWords.mk R F S C).word σ t).filter fun x => decide (x ≠ τ z)) f)
    (hW : (VertexWords.mk R F S' C).HasCups T σ hτ) (a b : T.Obj) :
    letI := B.braidedCategory
    capRoot hσ B R (endVertex hσ hτ B ⟨R, F, S, C⟩ hz t a b) ≫
        (BraidSlide.place t (pointObj T p)
          [wordBundle T pt F ⊗ a, wordBundle T pt S ⊗ b] 1).hom ≫
        (_ ◁ (pointObj T p ◁ (ρ_ _).hom ≫ (α_ _ _ _).inv ≫
          ((((pointEq hz).inv ≫ (singleBundle T pt z t).hom) ▷ wordBundle T pt S) ≫
            bundleShuffle B pt (singleWords t z) S S') ▷ b)) =
      (if ((VertexWords.mk R F S' C).word σ t).idxOf (τ z) <
          ((VertexWords.mk R F S' C).word σ t).idxOf z then c else 1) •
        (wordFamily hσ hτ B ⟨R, F, S', C⟩).app a b := by
  subst hz
  let _ : BraidedCategory T.Obj := B.braidedCategory
  rw [capRoot_comp, wordFamily_eq_capRoot]
  refine Eq.trans (congrArg (capRoot hσ B R) ?_) (capRoot_smul hσ B R _ _)
  refine (frontVertex_exit_snd _ _ _ _ _ a b (fun y => half_endPair B z y t)
    (endIso_comp_singleBundle z t)
    ((@wordShuffle _ _ _ T _ (reverseBraiding T.Obj) pt _ _ _, wordShuffle pt _ _ _) :
      pointsPair T pt (singleWords t z) ⊗ pointsPair T pt S ⟶ pointsPair T pt S')).trans
    (openVertex_smul B ?_ _ _ _ a b)
  simp only [sixSplit_eq]
  cases t
  · refine (congrArg₂ (· ⊗ₘ ·) ?_ (closedSheet_exit_snd hτ _ _ _ _ _ _ _ (hs true))).trans
      (smul_tensorHom _ _ _)
    let _ := reverseBraiding T.Obj
    exact openSheet_exit_snd hτ hτi hc _ _ _ _ _ _ _ (hs false) (hW false).1 hy hf (hW false).2
  · refine (congrArg₂ (· ⊗ₘ ·) ?_ (openSheet_exit_snd hτ hτi hc _ _ _ _ _ _ _ (hs true)
      (hW true).1 hy hf (hW true).2)).trans (tensorHom_smul _ _ _)
    let _ := reverseBraiding T.Obj
    exact closedSheet_exit_snd hτ _ _ _ _ _ _ _ (hs false)

/-- The end leaves for the root. -/
theorem endVertex_exit_root {z' : α} (hzz : σ z' = z)
    (hs : ∀ top, Splits (singleWords t z' top) (R top) (R' top)) {c : ℂ}
    (hc : letI := B.braidedCategory
      cupAt hτ z ≫ (BraidSlide.crossing t (pointObj T (pt z)) (pointObj T (pt (τ z)))).hom =
      c • (cupAt hτ (τ z) ≫
        pointObj T (pt (τ z)) ◁ eqToHom (congrArg (fun a => pointObj T (pt a)) (hτi z))))
    (hy : τ z ∈ (VertexWords.mk R F S C).word σ t)
    (hf : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ)
      (((VertexWords.mk R F S C).word σ t).filter fun x => decide (x ≠ τ z)) f)
    (hW : (VertexWords.mk R' F S C).HasCups T σ hτ) (a b : T.Obj) :
    letI := B.braidedCategory
    (α_ (pointObj T (pt z')) (wordBundle T pt R) _).hom ≫
        pointObj T (pt z') ◁ (capRoot hσ B R (endVertex hσ hτ B ⟨R, F, S, C⟩ hz t a b) ≫
          pointObj T p ◁ (_ ◁ (ρ_ (wordBundle T pt S ⊗ b)).hom)) ≫
        (α_ _ _ _).inv ≫
        (pointObj T (pt z') ◁ ((pointEq hz).inv ≫
            eqToHom (congrArg (fun a => pointObj T (pt a)) hzz.symm)) ≫ capAt hσ z') ▷ _ ≫
          (λ_ _).hom =
      (if ((VertexWords.mk R' F S C).word σ t).idxOf (τ z) <
          ((VertexWords.mk R' F S C).word σ t).idxOf z then c else 1) •
        (((singleBundle T pt z' t).hom ▷ wordBundle T pt R ≫
            bundleShuffle B pt (singleWords t z') R R') ▷ (a ⊗ b) ≫
          (wordFamily hσ hτ B ⟨R', F, S, C⟩).app a b) := by
  subst hzz hz
  let _ : BraidedCategory T.Obj := B.braidedCategory
  obtain ⟨Hb, Ht, hb, ht, eR⟩ := exists_shuffle_bundleCap hσ B
    (l := singleWords t z') (r := R) (w := R')
    (sb := @Splits.isShuffle _ _ _ T _ (reverseBraiding T.Obj) pt _ _ _ (hs false))
    (st := (hs true).isShuffle)
  have hpinv : ∀ (q : M × Bool),
      (pointEq (T := T) (rfl : q = q)).inv ≫ eqToHom rfl = 𝟙 (pointObj T q) :=
    fun q => Category.comp_id _
  rw [capRoot_comp, wordFamily_eq_capRoot]
  erw [hpinv, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  refine (frontVertex_exit_root _ _ _ _ _ a b
    (κR := bundleCap hσ B R) (κR' := bundleCap hσ B R')
    (sh := bundleShuffle B pt (singleWords t z') R R') eR
    (singleBundle_comp_bundleCap hσ B z' t)).trans ?_
  have key : ∀ {U W X Y Z : T.Obj} (p : U ⟶ W ⊗ X) {f g : X ⟶ Y} (q : W ⊗ Y ⟶ Z) {k : ℂ},
      f = k • g → p ≫ W ◁ f ≫ q = k • (p ≫ W ◁ g ≫ q) := by
    rintro U W X Y Z p f g q k rfl
    simp
  refine key _ _ (openVertex_smul B ?_ _ _ _ a b)
  simp only [sixSplit_eq]
  cases t
  · refine (congrArg₂ (· ⊗ₘ ·) ?_ (closedSheet_exit_root hτ _ _ _ _ _ _ _ ht)).trans
      (smul_tensorHom _ _ _)
    let _ := reverseBraiding T.Obj
    exact openSheet_exit_root hτ hτi hc _ _ _ _ _ _ _ hb (hW false).1 hy hf (hW false).2
  · refine (congrArg₂ (· ⊗ₘ ·) ?_ (openSheet_exit_root hτ hτi hc _ _ _ _ _ _ _ ht
      (hW true).1 hy hf (hW true).2)).trans (tensorHom_smul _ _ _)
    let _ := reverseBraiding T.Obj
    exact closedSheet_exit_root hτ _ _ _ _ _ _ _ hb

end LatticeConjectures.Modular
