import Canon.Lemmas.LatticeConjectures.Modular.ChannelRim

/-!
# Two layers capped against the partners of their bundle

A bundle of channels taken back to two layers and capped against the partners in two layers is
capped against the partners projected to the channels. Nested caps of the two bundles are their
caps layer by layer, after the partners have changed places.

## Main results

* `LatticeConjectures.Modular.sum_pointChannel_comp_adjointHom`: the channels of a point are
  complete.
* `LatticeConjectures.Modular.wordChannel_comp_nestedCap`: the root caps in channels.
* `LatticeConjectures.Modular.nested_eq_layers`: nested caps layer by layer.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe w v u

namespace LatticeConjectures.Modular

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Reading two layers in two blocks is natural. -/
theorem tensorδ_natural {X₁ X₂ Y₁ Y₂ U₁ U₂ V₁ V₂ : C} (f₁ : X₁ ⟶ U₁) (f₂ : X₂ ⟶ U₂)
    (g₁ : Y₁ ⟶ V₁) (g₂ : Y₂ ⟶ V₂) :
    tensorδ X₁ X₂ Y₁ Y₂ ≫ ((f₁ ⊗ₘ f₂) ⊗ₘ (g₁ ⊗ₘ g₂)) =
      ((f₁ ⊗ₘ g₁) ⊗ₘ (f₂ ⊗ₘ g₂)) ≫ tensorδ U₁ U₂ V₁ V₂ := by
  calc
    _ = tensorδ X₁ X₂ Y₁ Y₂ ≫ ((f₁ ⊗ₘ f₂) ⊗ₘ (g₁ ⊗ₘ g₂)) ≫ tensorμ U₁ U₂ V₁ V₂ ≫
        tensorδ U₁ U₂ V₁ V₂ := by rw [tensorμ_tensorδ, Category.comp_id]
    _ = _ := by rw [tensorμ_natural_assoc, ← Category.assoc (tensorδ X₁ X₂ Y₁ Y₂),
          tensorδ_tensorμ, Category.id_comp]

/-- Two layers of three blocks in either bracketing. -/
theorem tensorδ_associator (X₁ X₂ X₃ Y₁ Y₂ Y₃ : C) :
    tensorδ (X₁ ⊗ X₂) X₃ (Y₁ ⊗ Y₂) Y₃ ≫ ((α_ X₁ X₂ X₃).hom ⊗ₘ (α_ Y₁ Y₂ Y₃).hom) =
      tensorμ X₁ X₂ Y₁ Y₂ ▷ (X₃ ⊗ Y₃) ≫ (α_ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂) (X₃ ⊗ Y₃)).hom ≫
        (X₁ ⊗ Y₁) ◁ tensorδ X₂ X₃ Y₂ Y₃ ≫ tensorδ X₁ (X₂ ⊗ X₃) Y₁ (Y₂ ⊗ Y₃) := by
  calc
    _ = tensorδ (X₁ ⊗ X₂) X₃ (Y₁ ⊗ Y₂) Y₃ ≫ (((α_ X₁ X₂ X₃).hom ⊗ₘ (α_ Y₁ Y₂ Y₃).hom) ≫
        tensorμ X₁ (X₂ ⊗ X₃) Y₁ (Y₂ ⊗ Y₃) ≫ (X₁ ⊗ Y₁) ◁ tensorμ X₂ X₃ Y₂ Y₃) ≫
          (X₁ ⊗ Y₁) ◁ tensorδ X₂ X₃ Y₂ Y₃ ≫ tensorδ X₁ (X₂ ⊗ X₃) Y₁ (Y₂ ⊗ Y₃) := by
      simp only [Category.assoc]
      rw [← whiskerLeft_comp_assoc, tensorμ_tensorδ, whiskerLeft_id, Category.id_comp,
        tensorμ_tensorδ, Category.comp_id]
    _ = _ := by
      rw [← associator_monoidal]
      simp only [Category.assoc]
      rw [← Category.assoc (tensorδ _ _ _ _) (tensorμ _ _ _ _), tensorδ_tensorμ, Category.id_comp]

/-- Two unit blocks beside two others. -/
theorem tensorδ_leftUnitor (R R' : C) :
    tensorδ (𝟙_ C) R (𝟙_ C) R' ≫ ((λ_ R).hom ⊗ₘ (λ_ R').hom) =
      (λ_ (𝟙_ C)).hom ▷ (R ⊗ R') ≫ (λ_ (R ⊗ R')).hom := by
  rw [leftUnitor_monoidal, ← Category.assoc, tensorδ_tensorμ, Category.id_comp]

/-- One more cap in each of two layers: the inner caps act first, the outer two as the pair of
the merged points. -/
theorem layers_step {A W L B R A' W' L' B' R' : C} (n : W ⊗ L ⟶ B ⊗ R) (c : A ⊗ B ⟶ 𝟙_ C)
    (n' : W' ⊗ L' ⟶ B' ⊗ R') (c' : A' ⊗ B' ⟶ 𝟙_ C) :
    tensorδ A W A' W' ▷ (L ⊗ L') ≫ tensorδ (A ⊗ W) L (A' ⊗ W') L' ≫
        (((α_ A W L).hom ≫ A ◁ n ≫ (α_ A B R).inv ≫ c ▷ R ≫ (λ_ R).hom) ⊗ₘ
          ((α_ A' W' L').hom ≫ A' ◁ n' ≫ (α_ A' B' R').inv ≫ c' ▷ R' ≫ (λ_ R').hom)) =
      (α_ (A ⊗ A') (W ⊗ W') (L ⊗ L')).hom ≫
        (A ⊗ A') ◁ (tensorδ W L W' L' ≫ (n ⊗ₘ n') ≫ tensorμ B R B' R') ≫
          (α_ (A ⊗ A') (B ⊗ B') (R ⊗ R')).inv ≫
            (tensorδ A B A' B' ≫ (c ⊗ₘ c') ≫ (λ_ (𝟙_ C)).hom) ▷ (R ⊗ R') ≫
              (λ_ (R ⊗ R')).hom := by
  have h₂ : tensorδ A (B ⊗ R) A' (B' ⊗ R') ≫ ((α_ A B R).inv ⊗ₘ (α_ A' B' R').inv) =
      (A ⊗ A') ◁ tensorμ B R B' R' ≫ (α_ _ _ _).inv ≫ tensorδ A B A' B' ▷ (R ⊗ R') ≫
        tensorδ (A ⊗ B) R (A' ⊗ B') R' := by
    calc
      _ = (A ⊗ A') ◁ tensorμ B R B' R' ≫ (α_ _ _ _).inv ≫ tensorδ A B A' B' ▷ (R ⊗ R') ≫
          (tensorμ A B A' B' ▷ (R ⊗ R') ≫ (α_ _ _ _).hom ≫ (A ⊗ A') ◁ tensorδ B R B' R' ≫
            tensorδ A (B ⊗ R) A' (B' ⊗ R')) ≫ ((α_ A B R).inv ⊗ₘ (α_ A' B' R').inv) := by
        simp only [← comp_whiskerRight_assoc, tensorδ_tensorμ, id_whiskerRight,
          Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
          tensorμ_tensorδ, whiskerLeft_id]
      _ = _ := by
        rw [← tensorδ_associator, Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id,
          Iso.hom_inv_id, id_tensorHom_id, Category.comp_id]
  simp only [← tensorHom_comp_tensorHom]
  rw [reassoc_of% tensorδ_associator, ← comp_whiskerRight_assoc, tensorδ_tensorμ,
    id_whiskerRight, Category.id_comp, ← id_tensorHom A, ← id_tensorHom A',
    reassoc_of% tensorδ_natural (𝟙 A) n (𝟙 A') n', reassoc_of% h₂, ← tensorHom_id c,
    ← tensorHom_id c', reassoc_of% tensorδ_natural c (𝟙 R) c' (𝟙 R'), tensorδ_leftUnitor]
  simp only [id_whiskerRight, id_tensorHom, tensorHom_id, whiskerLeft_comp, comp_whiskerRight,
    Category.assoc]

omit [BraidedCategory C] in
/-- Channels of an outer point and of the inner caps are channels of the longer caps. -/
theorem layers_channel {U X WW Wk LL Lk BB Bk RR Rk : C} (a : X ⟶ U) (w : Wk ⟶ WW)
    (y : WW ⊗ LL ⟶ BB ⊗ RR) (c : U ⊗ BB ⟶ 𝟙_ C) (q : BB ⟶ Bk) (Q : RR ⟶ Rk)
    (ck : X ⊗ Bk ⟶ 𝟙_ C) {Qw : LL ⟶ Lk} (n : Wk ⊗ Lk ⟶ Bk ⊗ Rk)
    (hp : a ▷ BB ≫ c = X ◁ q ≫ ck) (ih : w ▷ LL ≫ y ≫ (q ⊗ₘ Q) = Wk ◁ Qw ≫ n) :
    (a ⊗ₘ w) ▷ LL ≫ (α_ U WW LL).hom ≫ U ◁ y ≫ (α_ U BB RR).inv ≫ c ▷ RR ≫
        (λ_ RR).hom ≫ Q =
      (X ⊗ Wk) ◁ Qw ≫ (α_ X Wk Lk).hom ≫ X ◁ n ≫ (α_ X Bk Rk).inv ≫ ck ▷ Rk ≫ (λ_ Rk).hom := by
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (w ▷ LL) ⊗≫ (a ▷ (WW ⊗ LL) ≫ U ◁ y) ⊗≫ (c ▷ RR ≫ 𝟙_ C ◁ Q) ⊗≫ 𝟙 _ := by
      simp only [tensorHom_def']; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (w ▷ LL ≫ y) ⊗≫ ((a ▷ BB) ▷ RR ≫ (U ⊗ BB) ◁ Q) ⊗≫ c ▷ Rk ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (w ▷ LL ≫ y ≫ BB ◁ Q) ⊗≫ (a ▷ BB ≫ c) ▷ Rk ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (w ▷ LL ≫ y ≫ (q ⊗ₘ Q)) ⊗≫ ck ▷ Rk ⊗≫ 𝟙 _ := by
      rw [hp, tensorHom_def']; monoidal
    _ = _ := by rw [ih]; monoidal

/-- **Nested caps layer by layer.** The cap of the first layer outside that of the second: the
partners change places, the first over, and each layer is capped by itself. -/
theorem nested_eq_layers {W W' L L' : C} (n : W ⊗ L ⟶ 𝟙_ C) (n' : W' ⊗ L' ⟶ 𝟙_ C) :
    (α_ W W' (L' ⊗ L)).hom ≫ W ◁ ((α_ W' L' L).inv ≫ n' ▷ L ≫ (λ_ L).hom) ≫ n =
      (W ⊗ W') ◁ (β_ L L').inv ≫ tensorδ W L W' L' ≫ (n ⊗ₘ n') ≫ (λ_ (𝟙_ C)).hom := by
  symm
  calc
    _ = 𝟙 _ ⊗≫ W ◁ (W' ◁ (β_ L L').inv ⊗≫ (β_ L W').inv ▷ L' ⊗≫ L ◁ n') ⊗≫ n ⊗≫ 𝟙 _ := by
      simp only [tensorδ, tensorHom_def']
      monoidal
    _ = 𝟙 _ ⊗≫ W ◁ ((β_ L (W' ⊗ L')).inv ≫ L ◁ n') ⊗≫ n ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_tensor_right_inv]; monoidal
    _ = _ := by
      rw [← BraidedCategory.braiding_inv_naturality_left, braiding_inv_tensorUnit_right]
      monoidal

end Generic

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The crossings of the other sheet are unitary as well. -/
theorem adjointHom_reverse_braiding (B : T.Braiding) (X Y : T.Obj) :
    letI := B.braidedCategory
    letI := reverseBraiding T.Obj
    adjointHom (β_ X Y).hom = (β_ X Y).inv := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  exact adjointHom_braiding_inv B Y X

variable [BraidedCategory T.Obj]
  (hu : ∀ X Y : T.Obj, adjointHom (β_ X Y).hom = (β_ X Y).inv)
  {α : Type w} {σ : α → α} {dir : α → Bool} (hdir : ∀ a, dir (σ a) = !dir a) {s t : M}

include hu

/-- The channels of a point are complete. -/
theorem sum_pointChannel_comp_adjointHom (s t : M) (e : Bool) :
    ∑ k : Σ u, T.V t s u, pointChannel k e ≫ adjointHom (pointChannel k e) =
      𝟙 (pointObj T (s, e) ⊗ pointObj T (t, e)) := by
  have h : ∑ k : Σ u, T.V t s u, adjointHom (pointFuse k.2 e) ≫ pointFuse k.2 e =
      𝟙 (pointObj T (parallelLeft t s e) ⊗ pointObj T (parallelRight t s e)) := by
    rw [Fintype.sum_sigma]
    exact sum_adjointHom_pointFuse_comp (T := T) t s e
  cases e
  · simpa only [pointChannel, adjointHom_adjointHom] using! h
  · calc
      _ = ∑ k : Σ u, T.V t s u, (β_ _ _).hom ≫
          (adjointHom (pointFuse k.2 true) ≫ pointFuse k.2 true) ≫ (β_ _ _).inv := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [pointChannel, adjointHom_comp, adjointHom_adjointHom, hu, Category.assoc]
        rfl
      _ = (β_ (pointObj T (s, true)) (pointObj T (t, true))).hom ≫
          (∑ k : Σ u, T.V t s u, adjointHom (pointFuse k.2 true) ≫ pointFuse k.2 true) ≫
            (β_ _ _).inv := by
        simp only [Preadditive.comp_sum, Preadditive.sum_comp]
        rfl
      _ = _ := by rw [h]; exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Iso.hom_inv_id _)

include hdir

/-- A channel taken back to two layers and capped is the cap of the channels. -/
theorem pointChannel_comp_cap (a : α) (k k' : Σ u, T.V t s u) (hk : k' = k) :
    adjointHom (pointChannel k (dir a)) ▷ (pointObj T (s, dir (σ a)) ⊗ pointObj T (t, dir (σ a))) ≫
        tensorδ (pointObj T (s, dir a)) (pointObj T (s, dir (σ a))) (pointObj T (t, dir a))
            (pointObj T (t, dir (σ a))) ≫
          (adjointHom (cupAt (pt := fun a => (s, dir a)) (σ := σ)
              (fun a => by simp [opposite, hdir a]) a) ⊗ₘ
            adjointHom (cupAt (pt := fun a => (t, dir a)) (σ := σ)
              (fun a => by simp [opposite, hdir a]) a)) ≫ (λ_ (𝟙_ T.Obj)).hom =
      pointObj T (k.1, dir a) ◁ pointChannel k' (dir (σ a)) ≫
        adjointHom (cup (k.1, dir a) ≫ _ ◁ eqToHom (congrArg (pointObj T)
          (by rw [hk, hdir a] : opposite (k.1, dir a) = (k'.1, dir (σ a))))) := by
  have h := fun l => congrArg adjointHom (cupProduct_comp_pointChannel hdir a k l)
  simp only [cupProduct, adjointHom_comp, adjointHom_tensorHom, adjointHom_leftUnitor_inv,
    adjointHom_tensorμ_of_unitary hu, Category.assoc] at h
  calc
    _ = ∑ l : Σ u, T.V t s u, pointObj T (k.1, dir a) ◁ pointChannel l (dir (σ a)) ≫
        (adjointHom (pointChannel k (dir a)) ⊗ₘ adjointHom (pointChannel l (dir (σ a)))) ≫
          tensorδ _ _ _ _ ≫ (adjointHom (cupAt (pt := fun a => (s, dir a)) (σ := σ)
              (fun a => by simp [opposite, hdir a]) a) ⊗ₘ
            adjointHom (cupAt (pt := fun a => (t, dir a)) (σ := σ)
              (fun a => by simp [opposite, hdir a]) a)) ≫ (λ_ (𝟙_ T.Obj)).hom := by
      simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp,
        ← Preadditive.sum_comp, ← tensor_sum, sum_pointChannel_comp_adjointHom hu, tensorHom_id]
    _ = _ := by
      rw [Finset.sum_eq_single k' (fun l _ hl => ?_) (by simp)]
      · rw [h, dif_pos hk, adjointHom_comp]
      · rw [h, dif_neg fun e => hl (e.trans hk.symm)]
        have h0 : ∀ X Y : T.Obj, adjointHom (0 : X ⟶ Y) = 0 := fun X Y =>
          (congrArg adjointHom (zero_smul ℂ (0 : X ⟶ Y)).symm).trans
            (by rw [adjointHom_smul, star_zero, zero_smul])
        rw [h0, Limits.comp_zero]

/-- **Channels capped against the partners.** A bundle of channels taken back to two layers and
capped in each layer is capped against the partners projected to the channels. -/
theorem wordChannel_comp_nestedCap (ch : α → Σ u, T.V t s u) (hch : ∀ a, ch (σ a) = ch a) :
    ∀ w acc : List α,
      adjointHom (wordChannel ch dir w) ▷
          (pointsObj T (fun a => (s, dir a)) ((w.map σ).reverseAux acc) ⊗
            pointsObj T (fun a => (t, dir a)) ((w.map σ).reverseAux acc)) ≫
          tensorδ (pointsObj T (fun a => (s, dir a)) w)
              (pointsObj T (fun a => (s, dir a)) ((w.map σ).reverseAux acc))
              (pointsObj T (fun a => (t, dir a)) w)
              (pointsObj T (fun a => (t, dir a)) ((w.map σ).reverseAux acc)) ≫
            (nestedCap (pt := fun a => (s, dir a)) (fun a => by simp [opposite, hdir a]) w acc ⊗ₘ
              nestedCap (pt := fun a => (t, dir a)) (fun a => by simp [opposite, hdir a]) w acc) ≫
              wordChannel ch dir acc =
        pointsObj T (fun a => ((ch a).1, dir a)) w ◁
            wordChannel ch dir ((w.map σ).reverseAux acc) ≫
          nestedCap (pt := fun a => ((ch a).1, dir a))
            (fun a => by simp [opposite, hch a, hdir a]) w acc
  | [], acc => by
    change adjointHom ((λ_ (𝟙_ T.Obj)).hom ≫ 𝟙 (𝟙_ T.Obj)) ▷ _ ≫
        tensorδ (𝟙_ T.Obj) (pointsObj T (fun a => (s, dir a)) acc) (𝟙_ T.Obj)
            (pointsObj T (fun a => (t, dir a)) acc) ≫
          ((λ_ _).hom ⊗ₘ (λ_ _).hom) ≫ wordChannel ch dir acc =
      𝟙_ T.Obj ◁ wordChannel ch dir acc ≫ (λ_ _).hom
    rw [reassoc_of% tensorδ_leftUnitor, Category.comp_id, adjointHom_leftUnitor,
      ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
      leftUnitor_naturality]
  | a :: w, acc => by
    have ih := wordChannel_comp_nestedCap ch hch w (σ a :: acc)
    have hQ : ∀ x l, wordChannel ch dir (x :: l) =
        tensorμ (pointObj T (s, dir x)) (pointsObj T (fun a => (s, dir a)) l)
            (pointObj T (t, dir x)) (pointsObj T (fun a => (t, dir a)) l) ≫
          (pointChannel (ch x) (dir x) ⊗ₘ wordChannel ch dir l) := fun x l =>
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (whiskerLeft_comp_tensorHom _ _ _))
    have hp := pointChannel_comp_cap hu hdir a (ch a) (ch (σ a)) (hch a)
    rw [hQ (σ a) acc] at ih
    have hs : ∀ x, (s, dir (σ x)) = opposite (s, dir x) := fun x => by simp [opposite, hdir x]
    have ht : ∀ x, (t, dir (σ x)) = opposite (t, dir x) := fun x => by simp [opposite, hdir x]
    change _ ≫ _ ≫ (nestedCap (T := T) (pt := fun x => (s, dir x)) (σ := σ) hs (a :: w) acc ⊗ₘ
        nestedCap (T := T) (pt := fun x => (t, dir x)) (σ := σ) ht (a :: w) acc) ≫ _ = _
    have hn : ∀ {r : M} (hr : ∀ x, (r, dir (σ x)) = opposite (r, dir x)),
        nestedCap (T := T) (pt := fun x => (r, dir x)) (σ := σ) hr (a :: w) acc =
          (α_ (pointObj T (r, dir a)) (pointsObj T (fun a => (r, dir a)) w) _).hom ≫
            pointObj T (r, dir a) ◁ nestedCap (T := T) (pt := fun x => (r, dir x)) (σ := σ) hr w
                (σ a :: acc) ≫
              (α_ (pointObj T (r, dir a)) (pointObj T (r, dir (σ a))) _).inv ≫
                adjointHom (cupAt (T := T) (pt := fun x => (r, dir x)) (σ := σ) hr a) ▷ _ ≫
                    (λ_ (pointsObj T (fun a => (r, dir a)) acc)).hom :=
      fun _ => rfl
    have hstep := layers_step (nestedCap (T := T) (pt := fun x => (s, dir x)) (σ := σ) hs w
        (σ a :: acc)) (adjointHom (cupAt (T := T) (pt := fun x => (s, dir x)) (σ := σ) hs a))
      (nestedCap (T := T) (pt := fun x => (t, dir x)) (σ := σ) ht w (σ a :: acc))
          (adjointHom (cupAt (T := T) (pt := fun x => (t, dir x)) (σ := σ) ht a))
    rw [hn hs, hn ht, hQ a w, adjointHom_comp, adjointHom_tensorμ_of_unitary hu,
      adjointHom_tensorHom, comp_whiskerRight, Category.assoc]
    erw [reassoc_of% hstep]
    refine layers_channel _ _ _ _ _ _ _ _ hp ?_
    exact (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).trans ih

end LatticeConjectures.Modular
