import Canon.Lemmas.LatticeConjectures.Modular.ParallelWord
import Canon.Lemmas.LatticeConjectures.Modular.Planar

/-!
# Two layers of the strands of one word

Two words with the same points, the left one passing over, are merged point by point; this carries
the cups of a matching in each layer to the cups of their products. Two layers of labels `s` and
`t` are then projected to a channel at every point.

## Main definitions and results

* `LatticeConjectures.Modular.wordProduct`, `LatticeConjectures.Modular.IsCups.wordProduct`
* `LatticeConjectures.Modular.wordProduct_append`
* `LatticeConjectures.Modular.pointChannel`, `LatticeConjectures.Modular.wordChannel`,
  `LatticeConjectures.Modular.IsCups.wordChannel`,
  `LatticeConjectures.Modular.IsCups.wordChannel_eq_zero`
-/

open CategoryTheory MonoidalCategory FusionTheory

universe w v u

namespace LatticeConjectures.Modular

section Generic

variable {α : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  (o₁ o₂ : α → C)

/-- Two words with the same points merged point by point, the left one passing over. -/
def wordProduct : ∀ l : List α,
    wordObj o₁ l ⊗ wordObj o₂ l ⟶ wordObj (fun a => o₁ a ⊗ o₂ a) l
  | [] => (λ_ (𝟙_ C)).hom
  | a :: l => tensorμ (o₁ a) (wordObj o₁ l) (o₂ a) (wordObj o₂ l) ≫
      (o₁ a ⊗ o₂ a) ◁ wordProduct l

variable {o₁ o₂}

/-- The merge of a concatenation is the merge of the two blocks. -/
theorem wordProduct_append : ∀ l₁ l₂ : List α,
    wordProduct o₁ o₂ (l₁ ++ l₂) ≫ (appendIso (fun a => o₁ a ⊗ o₂ a) l₁ l₂).hom =
      ((appendIso o₁ l₁ l₂).hom ⊗ₘ (appendIso o₂ l₁ l₂).hom) ≫
        tensorμ (wordObj o₁ l₁) (wordObj o₁ l₂) (wordObj o₂ l₁) (wordObj o₂ l₂) ≫
          (wordProduct o₁ o₂ l₁ ⊗ₘ wordProduct o₁ o₂ l₂)
  | [], l => by
    change wordProduct o₁ o₂ l ≫ (λ_ _).inv =
      ((λ_ (wordObj o₁ l)).inv ⊗ₘ (λ_ (wordObj o₂ l)).inv) ≫
        tensorμ (𝟙_ C) (wordObj o₁ l) (𝟙_ C) (wordObj o₂ l) ≫
          ((λ_ (𝟙_ C)).hom ⊗ₘ wordProduct o₁ o₂ l)
    rw [← cancel_epi ((λ_ (wordObj o₁ l)).hom ⊗ₘ (λ_ (wordObj o₂ l)).hom),
      tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Iso.hom_inv_id, id_tensorHom_id,
      Category.id_comp, leftUnitor_monoidal, tensorHom_def]
    simp
  | a :: l₁, l₂ => by
    have h := wordProduct_append l₁ l₂
    change (tensorμ (o₁ a) (wordObj o₁ (l₁ ++ l₂)) (o₂ a) (wordObj o₂ (l₁ ++ l₂)) ≫
        (o₁ a ⊗ o₂ a) ◁ wordProduct o₁ o₂ (l₁ ++ l₂)) ≫
      (o₁ a ⊗ o₂ a) ◁ (appendIso (fun a => o₁ a ⊗ o₂ a) l₁ l₂).hom ≫ (α_ _ _ _).inv =
        ((o₁ a ◁ (appendIso o₁ l₁ l₂).hom ≫ (α_ _ _ _).inv) ⊗ₘ
          (o₂ a ◁ (appendIso o₂ l₁ l₂).hom ≫ (α_ _ _ _).inv)) ≫
        tensorμ (o₁ a ⊗ wordObj o₁ l₁) (wordObj o₁ l₂) (o₂ a ⊗ wordObj o₂ l₁) (wordObj o₂ l₂) ≫
          ((tensorμ (o₁ a) (wordObj o₁ l₁) (o₂ a) (wordObj o₂ l₁) ≫
            (o₁ a ⊗ o₂ a) ◁ wordProduct o₁ o₂ l₁) ⊗ₘ wordProduct o₁ o₂ l₂)
    rw [Category.assoc, ← whiskerLeft_comp_assoc, h, whiskerLeft_comp, whiskerLeft_comp]
    simp only [Category.assoc, ← id_tensorHom (o₁ a), ← id_tensorHom (o₂ a)]
    rw [← tensorHom_comp_tensorHom_assoc, ← id_tensorHom (o₁ a ⊗ o₂ a), ← id_tensorHom_id (o₁ a),
      ← tensorμ_natural_assoc]
    congr 1
    have key := associator_monoidal (o₁ a) (wordObj o₁ l₁) (wordObj o₁ l₂) (o₂ a)
      (wordObj o₂ l₁) (wordObj o₂ l₂)
    rw [← cancel_epi ((α_ (o₁ a) (wordObj o₁ l₁) (wordObj o₁ l₂)).hom ⊗ₘ
      (α_ (o₂ a) (wordObj o₂ l₁) (wordObj o₂ l₂)).hom)]
    simp only [id_tensorHom, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id]
    rw [← reassoc_of% key]
    simp only [tensorHom_def, comp_whiskerRight, Category.assoc]
    monoidal

variable {σ : α → α} (c₁ : ∀ a, 𝟙_ C ⟶ o₁ a ⊗ o₁ (σ a)) (c₂ : ∀ a, 𝟙_ C ⟶ o₂ a ⊗ o₂ (σ a))

/-- The cups of two layers merged. -/
def cupProduct (a : α) : 𝟙_ C ⟶ (o₁ a ⊗ o₂ a) ⊗ (o₁ (σ a) ⊗ o₂ (σ a)) :=
  (λ_ (𝟙_ C)).inv ≫ (c₁ a ⊗ₘ c₂ a) ≫ tensorμ (o₁ a) (o₁ (σ a)) (o₂ a) (o₂ (σ a))

variable {c₁ c₂}

/-- An adjacent pair in both layers is one in the merged word. -/
theorem Insertion.exists_product {a : α} {l l' : List α} {h : wordObj o₁ l ⟶ wordObj o₁ l'}
    (hi : Insertion σ c₁ a l l' h) :
    ∃ k m, Insertion σ c₂ a l l' k ∧ Insertion σ (cupProduct c₁ c₂) a l l' m ∧
      (h ⊗ₘ k) ≫ LatticeConjectures.Modular.wordProduct o₁ o₂ l' =
        LatticeConjectures.Modular.wordProduct o₁ o₂ l ≫ m := by
  induction hi with
  | here l =>
    refine ⟨_, _, .here l, .here l, ?_⟩
    simp only [insertPair, cupProduct]
    change (((λ_ (wordObj o₁ l)).inv ≫ c₁ a ▷ _ ≫ (α_ _ _ _).hom) ⊗ₘ
        ((λ_ (wordObj o₂ l)).inv ≫ c₂ a ▷ _ ≫ (α_ _ _ _).hom)) ≫
      tensorμ (o₁ a) (o₁ (σ a) ⊗ wordObj o₁ l) (o₂ a) (o₂ (σ a) ⊗ wordObj o₂ l) ≫
        (o₁ a ⊗ o₂ a) ◁ (tensorμ (o₁ (σ a)) (wordObj o₁ l) (o₂ (σ a)) (wordObj o₂ l) ≫
          (o₁ (σ a) ⊗ o₂ (σ a)) ◁ LatticeConjectures.Modular.wordProduct o₁ o₂ l) = _
    rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc, whiskerLeft_comp,
      ← reassoc_of% associator_monoidal (o₁ a) (o₁ (σ a)) (wordObj o₁ l) (o₂ a) (o₂ (σ a))
        (wordObj o₂ l), ← tensorHom_id (c₁ a), ← tensorHom_id (c₂ a), tensorμ_natural_assoc]
    have hu : ((λ_ (wordObj o₁ l)).inv ⊗ₘ (λ_ (wordObj o₂ l)).inv) ≫
        tensorμ (𝟙_ C) (wordObj o₁ l) (𝟙_ C) (wordObj o₂ l) =
      (λ_ (wordObj o₁ l ⊗ wordObj o₂ l)).inv ≫
        (λ_ (𝟙_ C)).inv ▷ (wordObj o₁ l ⊗ wordObj o₂ l) := by
      rw [← cancel_epi ((λ_ (wordObj o₁ l)).hom ⊗ₘ (λ_ (wordObj o₂ l)).hom),
        tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Iso.hom_inv_id, id_tensorHom_id,
        Category.id_comp, leftUnitor_monoidal]
      simp
    rw [reassoc_of% hu, id_tensorHom_id, tensorHom_id]
    simp only [comp_whiskerRight, Category.assoc]
    rw [← associator_naturality_right, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
      ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]
  | cons x _ ih =>
    obtain ⟨k, m, hk, hm, heq⟩ := ih
    refine ⟨_, _, hk.cons x, hm.cons x, ?_⟩
    change (o₁ x ◁ _ ⊗ₘ o₂ x ◁ k) ≫ tensorμ (o₁ x) _ (o₂ x) _ ≫ _ ◁ _ =
      (tensorμ (o₁ x) _ (o₂ x) _ ≫ _ ◁ _) ≫ (o₁ x ⊗ o₂ x) ◁ m
    simp only [← id_tensorHom, tensorμ_natural_assoc, id_tensorHom_id, tensorHom_comp_tensorHom,
      Category.assoc, Category.id_comp, heq]

/-- **Cups in two layers.** The cups of a matching in two layers, merged point by point, are the
cups of the merged pairs. -/
theorem IsCups.wordProduct {l : List α} (hl : l.Nodup)
    {f : 𝟙_ C ⟶ wordObj o₁ l} {g : 𝟙_ C ⟶ wordObj o₂ l}
    (hf : IsCups σ c₁ l f) (hg : IsCups σ c₂ l g) :
    IsCups σ (cupProduct c₁ c₂) l
      ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ LatticeConjectures.Modular.wordProduct o₁ o₂ l) := by
  suffices h : ∃ g', IsCups σ c₂ l g' ∧ IsCups σ (cupProduct c₁ c₂) l
      ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g') ≫ LatticeConjectures.Modular.wordProduct o₁ o₂ l) by
    obtain ⟨g', hg', h⟩ := h
    rwa [hg'.unique hl hg]
  refine IsCups.induction_insertion (P := fun l f => ∃ g', IsCups σ c₂ l g' ∧
      IsCups σ (cupProduct c₁ c₂) l
        ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g') ≫ LatticeConjectures.Modular.wordProduct o₁ o₂ l))
    ⟨_, .nil, ?_⟩ (fun _ hi ih => ?_) hf
  · change IsCups σ (cupProduct c₁ c₂) []
      ((λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom)
    rw [id_tensorHom_id, Category.id_comp, Iso.inv_hom_id]
    exact .nil
  · obtain ⟨g', hg', hm'⟩ := ih
    obtain ⟨k, m, hk, hm, heq⟩ := hi.exists_product
    refine ⟨_, hg'.insert hk, ?_⟩
    rw [← tensorHom_comp_tensorHom_assoc, heq]
    simpa only [Category.assoc] using hm'.insert hm

/-- Merged pairs whose right ends change sides are nested. -/
theorem cup_tensor_cross_right {A B A' B' : C} (c : 𝟙_ C ⟶ A ⊗ B) (c' : 𝟙_ C ⟶ A' ⊗ B') :
    ((λ_ (𝟙_ C)).inv ≫ (c ⊗ₘ c') ≫ tensorμ A B A' B') ≫ (A ⊗ A') ◁ (β_ B B').hom =
      c ≫ A ◁ ((λ_ B).inv ≫ c' ▷ B ≫ (α_ A' B' B).hom) ≫ (α_ A A' _).inv := by
  simp only [tensorμ, tensorHom_def, Category.assoc]
  calc
    _ = c ⊗≫ A ◁ (B ◁ c' ≫ (β_ B (A' ⊗ B')).hom) ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_tensor_right_hom]; monoidal
    _ = _ := by
      rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]; monoidal

/-- Merged pairs whose left ends change sides are nested, the right pair outside. -/
theorem cup_tensor_cross_left {A B A' B' : C} (c : 𝟙_ C ⟶ A ⊗ B) (c' : 𝟙_ C ⟶ A' ⊗ B') :
    ((λ_ (𝟙_ C)).inv ≫ (c ⊗ₘ c') ≫ tensorμ A B A' B') ≫ (β_ A A').hom ▷ (B ⊗ B') =
      c' ≫ A' ◁ ((λ_ B').inv ≫ c ▷ B' ≫ (α_ A B B').hom) ≫ (α_ A' A _).inv := by
  simp only [tensorμ, tensorHom_def', Category.assoc]
  calc
    _ = c' ⊗≫ (c ▷ A' ≫ (β_ (A ⊗ B) A').hom) ▷ B' ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_tensor_left_hom]; monoidal
    _ = _ := by
      rw [BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left]; monoidal

end Generic

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} [BraidedCategory T.Obj]
  {α : Type w}

/-- Two layers of a point projected to a channel. The first layer is pushed to the right of the
second as seen at an exit: at an exit it passes over to the right before the two are fused. -/
noncomputable def pointChannel {s t : M} (k : Σ u, T.V t s u) :
    ∀ e : Bool, pointObj T (s, e) ⊗ pointObj T (t, e) ⟶ pointObj T (k.1, e)
  | true => (β_ _ _).hom ≫ adjointHom (pointFuse k.2 true)
  | false => adjointHom (pointFuse k.2 false)

variable {σ : α → α} {dir : α → Bool} (hdir : ∀ a, dir (σ a) = !dir a) {s t : M}

/-- The cups of two layers seen in channels. -/
theorem cupProduct_comp_pointChannel (a : α) (k k' : Σ u, T.V t s u) :
    cupProduct (o₁ := fun a => pointObj T (s, dir a)) (o₂ := fun a => pointObj T (t, dir a))
        (cupAt (pt := fun a => (s, dir a)) fun a => by simp [opposite, hdir a])
        (cupAt (pt := fun a => (t, dir a)) fun a => by simp [opposite, hdir a]) a ≫
        (pointChannel k (dir a) ⊗ₘ pointChannel k' (dir (σ a))) =
      if hk : k' = k then cup (k.1, dir a) ≫
        _ ◁ eqToHom (congrArg (pointObj T)
          (by rw [hk, hdir a] : opposite (k.1, dir a) = (k'.1, dir (σ a)))) else 0 := by
  have key : ∀ (e e' : Bool) (h : e' = !e) (hs : opposite (s, e) = (s, e'))
      (ht : opposite (t, e) = (t, e')),
      ((λ_ (𝟙_ T.Obj)).inv ≫ ((cup (s, e) ≫ _ ◁ eqToHom (congrArg (pointObj T) hs)) ⊗ₘ
          (cup (t, e) ≫ _ ◁ eqToHom (congrArg (pointObj T) ht))) ≫
          tensorμ (pointObj T (s, e)) (pointObj T (s, e')) (pointObj T (t, e))
            (pointObj T (t, e'))) ≫ (pointChannel k e ⊗ₘ pointChannel k' e') =
        pairCup T t s e e' h ≫
          (adjointHom (pointFuse k.2 e) ⊗ₘ adjointHom (pointFuse k'.2 e')) := by
    intro e e' h hs ht
    cases e <;> subst h
    · simp only [pairCup, eqToHom_refl, whiskerLeft_id, Category.comp_id]
      change _ ≫ (adjointHom (pointFuse k.2 false) ⊗ₘ
        ((β_ _ _).hom ≫ adjointHom (pointFuse k'.2 true))) = _
      rw [tensorHom_def' (adjointHom (pointFuse k.2 false)), whiskerLeft_comp,
        Category.assoc (_ ◁ _), ← tensorHom_def', ← Category.assoc]
      exact congrArg (· ≫ _) (cup_tensor_cross_right (cup (s, false)) (cup (t, false)))
    · simp only [pairCup, eqToHom_refl, whiskerLeft_id, Category.comp_id]
      change _ ≫ (((β_ _ _).hom ≫ adjointHom (pointFuse k.2 true)) ⊗ₘ
        adjointHom (pointFuse k'.2 false)) = _
      rw [tensorHom_def ((β_ _ _).hom ≫ _), comp_whiskerRight, Category.assoc (_ ▷ _),
        ← tensorHom_def, ← Category.assoc]
      exact congrArg (· ≫ _) (cup_tensor_cross_left (cup (s, true)) (cup (t, true)))
  refine Eq.trans ?_ (pairCup_comp_fuse (hdir a) k k')
  exact key _ _ (hdir a) (by simp [opposite, hdir a]) (by simp [opposite, hdir a])

/-- Two layers of a word projected to channels, one at each point. -/
noncomputable def wordChannel (ch : α → Σ u, T.V t s u) (dir : α → Bool) (l : List α) :
    wordObj (fun a => pointObj T (s, dir a)) l ⊗ wordObj (fun a => pointObj T (t, dir a)) l ⟶
      wordObj (fun a => pointObj T ((ch a).1, dir a)) l :=
  LatticeConjectures.Modular.wordProduct _ _ l ≫
    mapWord (fun a => pointChannel (ch a) (dir a)) l

/-- **Two layers in a constant channel.** When the channel is constant on every chord, two layers
of cups projected to it are its cups. -/
theorem IsCups.wordChannel {l : List α} (hl : l.Nodup)
    {f : 𝟙_ T.Obj ⟶ wordObj (fun a => pointObj T (s, dir a)) l}
    {g : 𝟙_ T.Obj ⟶ wordObj (fun a => pointObj T (t, dir a)) l}
    (hf : IsCups σ (cupAt (pt := fun a => (s, dir a)) fun a => by simp [opposite, hdir a]) l f)
    (hg : IsCups σ (cupAt (pt := fun a => (t, dir a)) fun a => by simp [opposite, hdir a]) l g)
    (ch : α → Σ u, T.V t s u) (hch : ∀ a, ch (σ a) = ch a) :
    IsCups (obj := fun a => pointObj T ((ch a).1, dir a)) σ
      (cupAt (pt := fun a => ((ch a).1, dir a)) fun a => by simp [hch a, hdir a, opposite]) l
      ((λ_ (𝟙_ T.Obj)).inv ≫ (f ⊗ₘ g) ≫ LatticeConjectures.Modular.wordChannel ch dir l) := by
  have h := (IsCups.wordProduct hl hf hg).map (fun a => pointChannel (ch a) (dir a))
    (cup' := cupAt (pt := fun a => ((ch a).1, dir a)) fun a => by
      simp [hch a, hdir a, opposite]) fun a => by
      rw [cupProduct_comp_pointChannel hdir a, dif_pos (hch a)]
      rfl
  simpa only [LatticeConjectures.Modular.wordChannel, Category.assoc] using! h

/-- **Two layers in channels that change along a chord** vanish. -/
theorem IsCups.wordChannel_eq_zero (hσ : Function.Involutive σ) {l : List α} (hl : l.Nodup)
    {f : 𝟙_ T.Obj ⟶ wordObj (fun a => pointObj T (s, dir a)) l}
    {g : 𝟙_ T.Obj ⟶ wordObj (fun a => pointObj T (t, dir a)) l}
    (hf : IsCups σ (cupAt (pt := fun a => (s, dir a)) fun a => by simp [opposite, hdir a]) l f)
    (hg : IsCups σ (cupAt (pt := fun a => (t, dir a)) fun a => by simp [opposite, hdir a]) l g)
    (ch : α → Σ u, T.V t s u) {x : α} (hx : x ∈ l) (hne : ch (σ x) ≠ ch x) :
    (λ_ (𝟙_ T.Obj)).inv ≫ (f ⊗ₘ g) ≫ LatticeConjectures.Modular.wordChannel ch dir l = 0 := by
  have h := (IsCups.wordProduct hl hf hg).map_eq_zero
    (obj' := fun a => pointObj T ((ch a).1, dir a)) (fun a => pointChannel (ch a) (dir a)) hσ hx
    ((cupProduct_comp_pointChannel hdir x _ _).trans (dif_neg hne))
    ((cupProduct_comp_pointChannel hdir (σ x) _ _).trans
      (dif_neg (by rw [hσ x]; exact hne.symm)))
  simpa only [LatticeConjectures.Modular.wordChannel, Category.assoc] using! h

end LatticeConjectures.Modular
