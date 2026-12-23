import Canon.Lemmas.LatticeConjectures.Modular.ChannelRim
import Canon.Lemmas.LatticeConjectures.Modular.PairCaps
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.MirrorNet
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.PointPairs

/-!
# The corners of a mirrored vertex in the objects of signed points

A cup of folds on a corner, capped against the partner pairs of its two sheets, is the cap of the
folds of the partners.

## Main definitions

* `LatticeConjectures.Modular.rimCups`: cups of a word in two sheets, pair by pair.
* `LatticeConjectures.Skein.rimPartners`: the partners of a word in two sheets as a word of
  partners beside its partners.

## Main results

* `LatticeConjectures.Modular.map_rimCups`: cups of a word in two sheets go to those of its image.
* `LatticeConjectures.Skein.cornerCap_rimCups`: cups of folds become caps of folds.
* `LatticeConjectures.Skein.Splittings.Vacuum.cornerCap_rimCupImage`: the corners of a mirrored
  vertex.
-/

universe w v u t

open CategoryTheory MonoidalCategory BraidedCategory Limits Functor.LaxMonoidal
  Functor.OplaxMonoidal FusionTheory

noncomputable section

namespace LatticeConjectures.Modular

variable {α : Type t} {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

section Pairs

variable {k : C × C}

/-- A cap beside the empty one. -/
theorem pairCap_unit_left (κ : (tensor C).obj k ⟶ 𝟙_ C) :
    (tensor C).map (λ_ k).inv ≫ pairCap (λ_ (𝟙_ C)).hom κ = κ := by
  have h := Functor.OplaxMonoidal.left_unitality (F := tensor C) k
  rw [pairCap, tensorHom_def]
  calc
    _ = ((tensor C).map (λ_ k).inv ≫ δ (tensor C) _ k ≫ η (tensor C) ▷ _) ≫
        𝟙_ C ◁ κ ≫ (λ_ _).hom := by simp
    _ = _ := by rw [← h, leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The empty cap behind another one. -/
theorem pairCap_unit_right (κ : (tensor C).obj k ⟶ 𝟙_ C) :
    (tensor C).map (ρ_ k).inv ≫ pairCap κ (λ_ (𝟙_ C)).hom = κ := by
  have h := Functor.OplaxMonoidal.right_unitality (F := tensor C) k
  rw [pairCap, tensorHom_def', unitors_equal]
  calc
    _ = ((tensor C).map (ρ_ k).inv ≫ δ (tensor C) k _ ≫ _ ◁ η (tensor C)) ≫
        κ ▷ 𝟙_ C ≫ (ρ_ _).hom := by simp [unitors_equal]
    _ = _ := by rw [← h, rightUnitor_naturality, Iso.inv_hom_id_assoc]

end Pairs

variable {obj : α → C} {σ : α → α}

omit [BraidedCategory C] in
/-- Splitting is natural in an equal first word. -/
theorem eqToHom_appendIso_whiskerRight (obj : α → C) {L l₁ l₁' l₂ : List α} (e : l₁ = l₁')
    (h : L = l₁ ++ l₂) (h' : L = l₁' ++ l₂) :
    (eqToHom (congrArg (wordObj obj) h) ≫ (appendIso obj l₁ l₂).hom) ≫
        eqToHom (congrArg (wordObj obj) e) ▷ _ =
      eqToHom (congrArg (wordObj obj) h') ≫ (appendIso obj l₁' l₂).hom := by
  subst e
  simp

/-- Cups of the points of a word, each with its partner in the other sheet. -/
def rimCups (g : ∀ a, 𝟙_ C ⟶ obj a ⊗ obj (σ a)) :
    ∀ w : List α, 𝟙_ C ⟶ (tensor C).obj (wordObj obj w, wordObj obj (w.map σ))
  | [] => (λ_ (𝟙_ C)).inv
  | a :: w => (λ_ (𝟙_ C)).inv ≫ (g a ⊗ₘ rimCups g w) ≫
      μ (tensor C) (obj a, obj (σ a)) (wordObj obj w, wordObj obj (w.map σ))

/-- A word of one point in two sheets. -/
theorem rimCups_singleton (g : ∀ a, 𝟙_ C ⟶ obj a ⊗ obj (σ a)) (a : α) :
    rimCups g [a] = g a ≫
      (tensor C).map (((ρ_ (obj a)).inv, (ρ_ (obj (σ a))).inv) :
        (obj a, obj (σ a)) ⟶ (obj a, obj (σ a)) ⊗ (𝟙_ (C × C))) := by
  have h := Functor.LaxMonoidal.right_unitality_inv (F := tensor C) (obj a, obj (σ a))
  refine Eq.trans ?_ (congrArg (g a ≫ ·) h)
  change (λ_ (𝟙_ C)).inv ≫ (g a ⊗ₘ ε (tensor C)) ≫ _ = _
  rw [tensorHom_def, Category.assoc, unitors_inv_equal, ← rightUnitor_inv_naturality_assoc]
  rfl

variable {M : Type w} {X : M × Bool → C} (ev : ∀ p, X p ⊗ X (opposite p) ⟶ 𝟙_ C)
  {pt : α → M × Bool} (hσ : ∀ a, pt (σ a) = opposite (pt a))

/-- A word of one point folded. -/
theorem rimEval_singleton (a : α) :
    rimEval ev hσ [a] = (tensor C).map (((ρ_ (X (pt a))).hom, (ρ_ (X (pt (σ a)))).hom) :
        (X (pt a), X (pt (σ a))) ⊗ 𝟙_ (C × C) ⟶ (X (pt a), X (pt (σ a)))) ≫
      X (pt a) ◁ eqToHom (congrArg X (hσ a)) ≫ foldEval ev (pt a) := by
  conv_rhs => rw [← pairCap_unit_right (k := (X (pt a), X (pt (σ a))))
    (X (pt a) ◁ eqToHom (congrArg X (hσ a)) ≫ foldEval ev (pt a)), ← Category.assoc,
    ← Functor.map_comp]
  refine (Category.id_comp _).symm.trans (congrArg (· ≫ _) ?_)
  exact ((tensor C).map_id _).symm.trans (congrArg (tensor C).map
    (Iso.hom_inv_id (ρ_ ((X (pt a), X (pt (σ a))) : C × C))).symm)

/-- The folds of a concatenation. -/
theorem rimEval_append : ∀ l₁ l₂ : List α,
    rimEval ev hσ (l₁ ++ l₂) =
      (tensor C).map (((appendIso (fun a => X (pt a)) l₁ l₂).hom,
          eqToHom (congrArg (wordObj fun a => X (pt a)) List.map_append) ≫
            (appendIso (fun a => X (pt a)) (l₁.map σ) (l₂.map σ)).hom) :
          (wordObj (fun a => X (pt a)) (l₁ ++ l₂),
              wordObj (fun a => X (pt a)) ((l₁ ++ l₂).map σ)) ⟶
            (wordObj (fun a => X (pt a)) l₁, wordObj (fun a => X (pt a)) (l₁.map σ)) ⊗
              (wordObj (fun a => X (pt a)) l₂, wordObj (fun a => X (pt a)) (l₂.map σ))) ≫
        pairCap (rimEval ev hσ l₁) (rimEval ev hσ l₂)
  | [], l₂ => by
    refine (pairCap_unit_left (k := (wordObj (fun a => X (pt a)) l₂,
      wordObj (fun a => X (pt a)) (l₂.map σ))) (rimEval ev hσ l₂)).symm.trans
      (congrArg (fun f => (tensor C).map f ≫ _) ?_)
    exact Prod.ext rfl (Category.id_comp _).symm
  | a :: l₁, l₂ => by
    change pairCap (k' := (X (pt a), X (pt (σ a))))
      (k := (wordObj (fun a => X (pt a)) (l₁ ++ l₂),
        wordObj (fun a => X (pt a)) ((l₁ ++ l₂).map σ)))
      (X (pt a) ◁ eqToHom (congrArg X (hσ a)) ≫ foldEval ev (pt a))
      (rimEval ev hσ (l₁ ++ l₂)) = _
    rw [rimEval_append l₁ l₂, ← map_whiskerLeft_pairCap, ← pairCap_assoc_inv,
      ← Functor.map_comp_assoc]
    refine congrArg (fun f => (tensor C).map f ≫ _) (Prod.ext rfl ?_)
    simp only [prod_comp, prodMonoidal_whiskerLeft, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    exact congrArg (· ≫ X (pt (σ a)) ◁ _ ≫ (α_ _ _ _).inv)
      (whiskerLeft_wordObj_eqToHom (obj := fun a => X (pt a)) (σ a) List.map_append)

section Images

variable {A : Type*} [Category A] [MonoidalCategory A] [BraidedCategory A] (F : A ⥤ C) [F.Monoidal]
  (hbr : ∀ Y Z : A, μ F Y Z ≫ F.map (β_ Y Z).hom = (β_ (F.obj Y) (F.obj Z)).hom ≫ μ F Z Y)
include hbr

/-- Two pairs made sheet by sheet go to the same composite of the images. -/
theorem map_cup_step {P P' W R : A} {p p' o r : C} (fP : F.obj P ⟶ p) (fP' : F.obj P' ⟶ p')
    (fW : F.obj W ⟶ o) (fR : F.obj R ⟶ r) {c : 𝟙_ A ⟶ P ⊗ P'} {c' : 𝟙_ C ⟶ p ⊗ p'}
    {k : 𝟙_ A ⟶ W ⊗ R} {k' : 𝟙_ C ⟶ o ⊗ r}
    (hc : ε F ≫ F.map c ≫ δ F P P' ≫ (fP ⊗ₘ fP') = c')
    (hk : ε F ≫ F.map k ≫ δ F W R ≫ (fW ⊗ₘ fR) = k') :
    ε F ≫ F.map ((λ_ (𝟙_ A)).inv ≫ (c ⊗ₘ k) ≫ tensorμ P P' W R) ≫ δ F (P ⊗ W) (P' ⊗ R) ≫
        ((δ F P W ≫ (fP ⊗ₘ fW)) ⊗ₘ (δ F P' R ≫ (fP' ⊗ₘ fR))) =
      (λ_ (𝟙_ C)).inv ≫ (c' ⊗ₘ k') ≫ tensorμ p p' o r := by
  have hu : ε F ≫ F.map (λ_ (𝟙_ A)).inv = (λ_ (𝟙_ C)).inv ≫ (ε F ⊗ₘ ε F) ≫ μ F _ _ := by
    rw [Functor.Monoidal.map_leftUnitor_inv, leftUnitor_inv_naturality_assoc, tensorHom_def',
      Category.assoc]
  have ht : μ F (P ⊗ P') (W ⊗ R) ≫ F.map (tensorμ P P' W R) =
      (δ F P P' ⊗ₘ δ F W R) ≫ tensorμ _ _ _ _ ≫ (μ F P W ⊗ₘ μ F P' R) ≫ μ F _ _ := by
    rw [← map_tensorμ F hbr, tensorHom_comp_tensorHom_assoc, Functor.Monoidal.δ_μ,
      Functor.Monoidal.δ_μ, id_tensorHom_id, Category.id_comp]
  simp only [F.map_comp, Category.assoc, reassoc_of% hu, ← μ_natural_assoc, reassoc_of% ht,
    Functor.Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc,
    Functor.Monoidal.μ_δ_assoc, ← hc, ← hk]
  rw [← tensorμ_natural]
  simp only [tensorHom_comp_tensorHom_assoc, Category.assoc]

/-- Cups of a word in two sheets go to the cups of its image. -/
theorem map_rimCups {α : Type*} {obj : α → A} {obj' : α → C} {σ : α → α}
    (e : ∀ x, F.obj (obj x) ≅ obj' x) {g : ∀ a, 𝟙_ A ⟶ obj a ⊗ obj (σ a)}
    {g' : ∀ a, 𝟙_ C ⟶ obj' a ⊗ obj' (σ a)}
    (hg : ∀ a, ε F ≫ F.map (g a) ≫ δ F _ _ ≫ ((e a).hom ⊗ₘ (e (σ a)).hom) = g' a) :
    ∀ w, ε F ≫ F.map (rimCups g w) ≫ δ F _ _ ≫
        ((mapWordIso F e w).hom ⊗ₘ (mapWordIso F e (w.map σ)).hom) = rimCups g' w
  | [] => by
    change ε F ≫ F.map (λ_ (𝟙_ A)).inv ≫ δ F _ _ ≫ (η F ⊗ₘ η F) = (λ_ (𝟙_ C)).inv
    rw [Functor.Monoidal.map_leftUnitor_inv]
    simp [tensorHom_def]
  | a :: w => map_cup_step F hbr _ _ _ _ (hg a) (map_rimCups e hg w)

end Images

end LatticeConjectures.Modular

namespace LatticeConjectures.Skein

open Modular

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

section Corner

variable {k' k l' l r : C × C}

/-- A corner cap read through morphisms of the two legs. -/
theorem cornerCap_map (g : l' ⟶ k') (f : l ⟶ k) (e : k' ⊗ k ⟶ 𝟙_ (C × C))
    (γ : 𝟙_ C ⟶ (tensor C).obj l) :
    cornerCap ((g ⊗ₘ f) ≫ e) γ =
      (tensor C).map g ≫ cornerCap e (γ ≫ (tensor C).map f) := by
  have h : mapCap (tensor C) ((g ⊗ₘ f) ≫ e) =
      ((tensor C).map g ⊗ₘ (tensor C).map f) ≫ mapCap (tensor C) e := by
    rw [mapCap, mapCap, Functor.map_comp, Category.assoc, μ_natural_assoc]
  rw [cornerCap, cornerCap, h, tensorHom_def, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]

/-- A corner cap of a right leg read through a morphism. -/
theorem cornerCap_map_right (f : r ⟶ k) (e : k' ⊗ k ⟶ 𝟙_ (C × C))
    (γ : 𝟙_ C ⟶ (tensor C).obj r) :
    cornerCap (k' ◁ f ≫ e) γ = cornerCap e (γ ≫ (tensor C).map f) := by
  rw [← MonoidalCategory.id_tensorHom, cornerCap_map, (tensor C).map_id, Category.id_comp]

/-- Two cups under nested caps are the two corner caps, in the opposite order. -/
theorem cornerCap_nestEval (e₁ : k' ⊗ k ⟶ 𝟙_ (C × C)) (e₂ : l' ⊗ l ⟶ 𝟙_ (C × C))
    (γ₁ : 𝟙_ C ⟶ (tensor C).obj k) (γ₂ : 𝟙_ C ⟶ (tensor C).obj l) :
    cornerCap (nestEval e₁ e₂) ((λ_ (𝟙_ C)).inv ≫ (γ₁ ⊗ₘ γ₂) ≫ μ (tensor C) k l) =
      pairCap (cornerCap e₂ γ₂) (cornerCap e₁ γ₁) := by
  have h := μ_mapCap_nestEval e₁ e₂
  unfold IsMate at h
  have hx : ∀ {P' P Q' Q : C} (x : 𝟙_ C ⟶ P) (y : 𝟙_ C ⟶ Q) (s : P' ⊗ P ⟶ 𝟙_ C)
      (t : Q' ⊗ Q ⟶ 𝟙_ C),
      (ρ_ (Q' ⊗ P')).inv ≫ (Q' ⊗ P') ◁ ((λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y)) ≫ nestEval s t =
        (((ρ_ Q').inv ≫ Q' ◁ y ≫ t) ⊗ₘ ((ρ_ P').inv ≫ P' ◁ x ≫ s)) ≫ (λ_ _).hom := by
    intro P' P Q' Q x y s t
    simp only [nestEval, tensorHom_def]
    calc
      _ = 𝟙 _ ⊗≫ Q' ◁ ((P' ◁ x ≫ s) ▷ 𝟙_ C ≫ 𝟙_ C ◁ y) ⊗≫ t := by
        calc
          _ = 𝟙 _ ⊗≫ Q' ◁ (P' ◁ x) ▷ 𝟙_ C ⊗≫ Q' ◁ ((P' ⊗ P) ◁ y ≫ s ▷ Q) ⊗≫ t := by monoidal
          _ = _ := by rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ Q' ◁ ((ρ_ P').inv ≫ P' ◁ x ≫ s) ⊗≫ (Q' ◁ y ≫ t) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (Q' ◁ ((ρ_ P').inv ≫ P' ◁ x ≫ s) ≫ ((ρ_ Q').inv ≫ Q' ◁ y ≫ t) ▷ 𝟙_ C) ⊗≫
          𝟙 _ := by monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  rw [pairCap, cornerCap, cornerCap, cornerCap, ← hx]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← h, whisker_exchange_assoc, whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]

/-- The corner cap of two nested parts, each known. -/
theorem cornerCap_nestEval_eq {K' K L : C × C} {e : K' ⊗ K ⟶ 𝟙_ (C × C)}
    {γ : 𝟙_ C ⟶ (tensor C).obj K} {g : K' ⟶ l' ⊗ k'} {f : K ⟶ k ⊗ l}
    {e₁ : k' ⊗ k ⟶ 𝟙_ (C × C)} {e₂ : l' ⊗ l ⟶ 𝟙_ (C × C)}
    {γ₁ : 𝟙_ C ⟶ (tensor C).obj k} {γ₂ : 𝟙_ C ⟶ (tensor C).obj l}
    (he : e = (g ⊗ₘ f) ≫ nestEval e₁ e₂)
    (hγ : γ ≫ (tensor C).map f = (λ_ (𝟙_ C)).inv ≫ (γ₁ ⊗ₘ γ₂) ≫ μ (tensor C) k l)
    {κ₁ : (tensor C).obj k' ⟶ 𝟙_ C} (h₁ : cornerCap e₁ γ₁ = κ₁) {f₂ : l' ⟶ L}
    {κ₂ : (tensor C).obj L ⟶ 𝟙_ C} (h₂ : cornerCap e₂ γ₂ = (tensor C).map f₂ ≫ κ₂) :
    cornerCap e γ = (tensor C).map (g ≫ f₂ ▷ k') ≫ pairCap κ₂ κ₁ := by
  subst he
  rw [cornerCap_map, hγ, cornerCap_nestEval, h₁, h₂, Functor.map_comp, Category.assoc,
    ← tensorHom_id, pairCap_map, (tensor C).map_id, Category.id_comp]

/-- A corner cap is the zigzag in one sheet under the cap of the other, after a crossing. -/
theorem cornerCap_eq_zigzag {P' P Q' Q : C} (e : P' ⊗ P ⟶ 𝟙_ C) (e' : Q' ⊗ Q ⟶ 𝟙_ C)
    (c : 𝟙_ C ⟶ P ⊗ Q) :
    cornerCap (k' := (P', Q')) (k := (P, Q)) (e, e') c =
      (β_ Q' P').inv ≫
        Q' ◁ ((ρ_ P').inv ≫ P' ◁ c ≫ (α_ _ _ _).inv ≫ e ▷ Q ≫ (λ_ Q).hom) ≫ e' := by
  rw [cornerCap, show mapCap (tensor C) (X := (P', Q')) (Y := (P, Q)) (e, e') =
    (β_ Q' P').inv ▷ _ ≫ nestEval e e' from tensorμ_comp_caps e e']
  change (ρ_ (P' ⊗ Q')).inv ≫ (P' ⊗ Q') ◁ c ≫ (β_ Q' P').inv ▷ (P ⊗ Q) ≫ nestEval e e' = _
  rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, nestEval]
  refine congrArg ((β_ Q' P').inv ≫ ·) ?_
  monoidal

/-- The corner cap of words of one point. -/
theorem cornerCap_rightUnitor {P' P Q' Q : C} (e : P' ⊗ P ⟶ 𝟙_ C) (e' : Q' ⊗ Q ⟶ 𝟙_ C)
    (c : 𝟙_ C ⟶ P ⊗ Q) :
    cornerCap (k' := (P' ⊗ 𝟙_ C, Q' ⊗ 𝟙_ C)) (k := (P ⊗ 𝟙_ C, Q ⊗ 𝟙_ C))
        (((ρ_ P').hom ⊗ₘ (ρ_ P).hom) ≫ e, ((ρ_ Q').hom ⊗ₘ (ρ_ Q).hom) ≫ e')
        (c ≫ (tensor C).map (((ρ_ P).inv, (ρ_ Q).inv) : (P, Q) ⟶ (P ⊗ 𝟙_ C, Q ⊗ 𝟙_ C))) =
      (tensor C).map (((ρ_ P').hom, (ρ_ Q').hom) : (P' ⊗ 𝟙_ C, Q' ⊗ 𝟙_ C) ⟶ (P', Q')) ≫
        cornerCap (k' := (P', Q')) (k := (P, Q)) (e, e') c := by
  refine (cornerCap_map
    (((ρ_ P').hom, (ρ_ Q').hom) : (P' ⊗ 𝟙_ C, Q' ⊗ 𝟙_ C) ⟶ (P', Q'))
    (((ρ_ P).hom, (ρ_ Q).hom) : (P ⊗ 𝟙_ C, Q ⊗ 𝟙_ C) ⟶ (P, Q))
    ((e, e') : ((P', Q') : C × C) ⊗ (P, Q) ⟶ 𝟙_ (C × C)) _).trans ?_
  refine congrArg (fun x => _ ≫ cornerCap _ x) ?_
  simp [tensorHom_comp_tensorHom]

end Corner

section Rims

variable {α : Type t} {M : Type w} {X : M × Bool → C}
  (ev : ∀ p, X p ⊗ X (opposite p) ⟶ 𝟙_ C) {pt : α → M × Bool} {σ : α → α}
  (hσ : ∀ a, pt (σ a) = opposite (pt a))
  (cap : ∀ w : List α, wordObj (fun a => X (pt a)) (w.map σ).reverse ⊗
    wordObj (fun a => X (pt a)) w ⟶ 𝟙_ C)
  (g : ∀ a, 𝟙_ C ⟶ X (pt a) ⊗ X (pt (σ a)))

/-- The partners of a word in two sheets, read as the two sheets of a word of partners. -/
def rimPartners (w : List α) :
    ((wordObj (fun a => X (pt a)) (w.map σ).reverse,
      wordObj (fun a => X (pt a)) ((w.map σ).map σ).reverse) : C × C) ⟶
      (wordObj (fun a => X (pt a)) (w.map σ).reverse,
        wordObj (fun a => X (pt a)) ((w.map σ).reverse.map σ)) :=
  (𝟙 _, eqToHom (congrArg (wordObj fun a => X (pt a)) List.map_reverse.symm))

/-- The folds read equal words. -/
theorem rimEval_congr {l l' : List α} (e : l = l') :
    rimEval ev hσ l = (tensor C).map
        ((eqToHom (congrArg (wordObj fun a => X (pt a)) e),
          eqToHom (congrArg (fun l => wordObj (fun a => X (pt a)) (l.map σ)) e)) :
          (wordObj (fun a => X (pt a)) l, wordObj (fun a => X (pt a)) (l.map σ)) ⟶
            (wordObj (fun a => X (pt a)) l', wordObj (fun a => X (pt a)) (l'.map σ))) ≫
      rimEval ev hσ l' := by
  subst e
  exact (Category.id_comp _).symm.trans (congrArg (· ≫ _)
    ((tensor C).map_id (wordObj (fun a => X (pt a)) l,
      wordObj (fun a => X (pt a)) (l.map σ))).symm)

/-- **Cups of folds become caps of folds.** -/
theorem cornerCap_rimCups
    (hnil : cap [] = (λ_ (𝟙_ C)).hom)
    (hcons : ∀ a w, cap (a :: w) =
      ((mirrorAppend (fun a => X (pt a)) σ [a] w).hom ⊗ₘ
        (appendIso (fun a => X (pt a)) [a] w).hom) ≫ nestEval (cap [a]) (cap w))
    (hone : ∀ a, cornerCap
        (k' := (wordObj (fun a => X (pt a)) [σ a], wordObj (fun a => X (pt a)) [σ (σ a)]))
        (k := (wordObj (fun a => X (pt a)) [a], wordObj (fun a => X (pt a)) [σ a]))
        (cap [a], cap [σ a]) (rimCups g [a]) = rimEval ev hσ [σ a]) :
    ∀ w : List α,
      cornerCap (k := (wordObj (fun a => X (pt a)) w, wordObj (fun a => X (pt a)) (w.map σ)))
          (cap w, cap (w.map σ)) (rimCups g w) =
        (tensor C).map (rimPartners (pt := pt) w) ≫ rimEval ev hσ (w.map σ).reverse
  | [] => by
    refine Eq.trans ?_ ((congrArg (· ≫ _) ((tensor C).map_id _)).trans (Category.id_comp _)).symm
    change cornerCap (k' := 𝟙_ (C × C)) (k := 𝟙_ (C × C)) (cap [], cap []) (λ_ (𝟙_ C)).inv =
      (λ_ (𝟙_ C)).hom
    rw [hnil]
    change cornerCap (k' := (𝟙_ C, 𝟙_ C)) (k := (𝟙_ C, 𝟙_ C)) ((λ_ (𝟙_ C)).hom, (λ_ _).hom) _ = _
    rw [cornerCap_eq_zigzag, braiding_inv_tensorUnit_left]
    monoidal
  | a :: w => by
    have ih := cornerCap_rimCups hnil hcons hone w
    have hap : ((a :: w).map σ).reverse = (w.map σ).reverse ++ [σ a] := by simp
    have he : (cap (a :: w), cap ((a :: w).map σ)) =
        ((((mirrorAppend (fun a => X (pt a)) σ [a] w).hom,
            (mirrorAppend (fun a => X (pt a)) σ [σ a] (w.map σ)).hom) :
            ((wordObj (fun a => X (pt a)) ((a :: w).map σ).reverse,
              wordObj (fun a => X (pt a)) (((a :: w).map σ).map σ).reverse) : C × C) ⟶
            (wordObj (fun a => X (pt a)) (w.map σ).reverse,
                wordObj (fun a => X (pt a)) ((w.map σ).map σ).reverse) ⊗
              (wordObj (fun a => X (pt a)) [σ a], wordObj (fun a => X (pt a)) [σ (σ a)])) ⊗ₘ
          (((appendIso (fun a => X (pt a)) [a] w).hom,
              (appendIso (fun a => X (pt a)) [σ a] (w.map σ)).hom) :
            (wordObj (fun a => X (pt a)) (a :: w), wordObj (fun a => X (pt a)) ((a :: w).map σ)) ⟶
              (wordObj (fun a => X (pt a)) [a], wordObj (fun a => X (pt a)) [σ a]) ⊗
                (wordObj (fun a => X (pt a)) w, wordObj (fun a => X (pt a)) (w.map σ)))) ≫
          nestEval (C := C × C) (cap [a], cap [σ a]) (cap w, cap (w.map σ)) :=
      Prod.ext (hcons a w) (hcons (σ a) (w.map σ))
    have hg : rimCups g (a :: w) ≫ (tensor C).map
        (((appendIso (fun a => X (pt a)) [a] w).hom,
            (appendIso (fun a => X (pt a)) [σ a] (w.map σ)).hom) :
          (wordObj (fun a => X (pt a)) (a :: w), wordObj (fun a => X (pt a)) ((a :: w).map σ)) ⟶
            (wordObj (fun a => X (pt a)) [a], wordObj (fun a => X (pt a)) [σ a]) ⊗
              (wordObj (fun a => X (pt a)) w, wordObj (fun a => X (pt a)) (w.map σ))) =
        (λ_ (𝟙_ C)).inv ≫ (rimCups g [a] ⊗ₘ rimCups g w) ≫ μ (tensor C) _ _ := by
      rw [rimCups_singleton, ← Category.comp_id (rimCups g w),
        ← CategoryTheory.Functor.map_id (tensor C), ← tensorHom_comp_tensorHom]
      change ((λ_ _).inv ≫ _ ≫ _) ≫ _ = _
      simp only [Category.assoc]
      refine congrArg (fun f => (λ_ _).inv ≫ _ ≫ f) ?_
      refine Eq.trans ?_ (μ_natural (tensor C)
        (((ρ_ (X (pt a))).inv, (ρ_ (X (pt (σ a)))).inv) :
          (X (pt a), X (pt (σ a))) ⟶ (X (pt a), X (pt (σ a))) ⊗ 𝟙_ (C × C))
        (𝟙 (wordObj (fun a => X (pt a)) w, wordObj (fun a => X (pt a)) (w.map σ)))).symm
      refine congrArg (fun f => μ (tensor C) _ _ ≫ (tensor C).map f) (Prod.ext ?_ ?_)
      · simp only [prodMonoidal_tensorObj, List.cons_append, List.nil_append, appendIso,
          List.append_eq, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, prodMonoidal_tensorUnit,
          prod_id, prodMonoidal_tensorHom, tensorHom_id]
        dsimp only [wordObj]
        monoidal
      · simp only [prodMonoidal_tensorObj, List.cons_append, List.nil_append, appendIso,
          List.append_eq, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, prodMonoidal_tensorUnit,
          prod_id, prodMonoidal_tensorHom, tensorHom_id]
        dsimp only [wordObj]
        monoidal
    refine (cornerCap_nestEval_eq he hg (hone a) ih).trans ?_
    conv_rhs => rw [rimEval_congr ev hσ hap, rimEval_append, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc]
    refine congrArg (fun f => (tensor C).map f ≫ _) (Prod.ext ?_ ?_)
    · simp only [prod_comp, rimPartners, prodMonoidal_whiskerRight, mirrorAppend, id_whiskerRight,
        Category.id_comp, Iso.trans_hom, eqToIso.hom]
      exact Category.comp_id _
    · simp only [prod_comp, rimPartners, prodMonoidal_whiskerRight, mirrorAppend, Iso.trans_hom,
        eqToIso.hom, eqToHom_trans, eqToHom_trans_assoc]
      exact eqToHom_appendIso_whiskerRight (fun a => X (pt a)) List.map_reverse.symm
        (by simp [List.reverseAux_eq]) (by simp [List.reverseAux_eq])

end Rims

section Partner

variable {M : Type w} [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S : M → C} {α : Type t}
  {pt : α → M × Bool} {τ : α → α} (hτ : ∀ x, pt (τ x) = opposite (pt x))
  (hτ' : Function.Involutive τ)

/-- The partner caps of a word with a first point are nested. -/
theorem partnerCap_cons (a : α) (w : List α) :
    partnerCap θ S hτ hτ' (a :: w) =
      ((mirrorAppend (fun a => pointColour S (pt a)) τ [a] w).hom ⊗ₘ
          (appendIso (fun a => pointColour S (pt a)) [a] w).hom) ≫
        nestEval (partnerCap θ S hτ hτ' [a]) (partnerCap θ S hτ hτ' w) := by
  have key : ∀ (L : List α) (e : L = (w.map τ).reverse ++ [τ a])
      (h : a :: w = (L.map τ).reverseAux []),
      _ ◁ eqToHom (congrArg (wordObj fun a => pointColour S (pt a)) h) ≫
          nestedEval (pointCap θ S) hτ L [] =
        ((eqToHom (congrArg (wordObj fun a => pointColour S (pt a)) e) ≫
            (appendIso (fun a => pointColour S (pt a)) (w.map τ).reverse [τ a]).hom) ⊗ₘ
          (appendIso (fun a => pointColour S (pt a)) [a] w).hom) ≫
          nestEval (partnerCap θ S hτ hτ' [a]) (partnerCap θ S hτ hτ' w) := by
    intro L e h
    subst e
    simp only [eqToHom_refl, Category.id_comp]
    refine (congrArg (_ ≫ ·) (nestEval_nestedEval (pointCap θ S) hτ _ _)).trans
      (nestEval_split ?_ _ _ _)
    refine Eq.trans ?_ (appendIso_congr (fun a => pointColour S (pt a))
      (wordObj_partner_partner hτ' [a]) (wordObj_partner_partner hτ' w))
    simp only [mirrorAppend, Iso.trans_hom, eqToIso.hom]
    erw [eqToHom_trans_assoc]
    rfl
  exact key _ (by simp) (wordObj_partner_partner hτ' (a :: w))

/-- The partner caps of one point. -/
theorem partnerCap_singleton (a : α) :
    partnerCap θ S hτ hτ' [a] =
      ((ρ_ (pointColour S (pt (τ a)))).hom ⊗ₘ (ρ_ (pointColour S (pt a))).hom) ≫
        pointColour S (pt (τ a)) ◁ eqToHom (congrArg (pointColour S)
          (congrArg pt (hτ' a).symm)) ≫ capEval (pointCap θ S) hτ (τ a) := by
  have hr : ∀ {P R R' : C} (x : R' = R) (d : P ⊗ R ⟶ 𝟙_ C),
      (P ⊗ 𝟙_ C) ◁ eqToHom (congrArg (· ⊗ 𝟙_ C) x) ≫ (α_ _ _ _).hom ≫ P ◁ (λ_ _).hom ≫
          (α_ _ _ _).inv ≫ d ▷ 𝟙_ C ≫ (λ_ _).hom =
        ((ρ_ P).hom ⊗ₘ (ρ_ R').hom) ≫ P ◁ eqToHom x ≫ d := by
    intro P R R' x d
    subst x
    simp only [eqToHom_refl]
    rw [tensorHom_def]
    monoidal
  exact hr _ _

end Partner

namespace Splittings.Vacuum

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M} [Preadditive C]
  [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RightRigidCategory C]
  [HasFiniteBiproducts C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C} {σ : Splittings B θ S}
  {α : Type t} {pt : α → M × Bool} {τ : α → α} (hτ : ∀ x, pt (τ x) = opposite (pt x))

variable (ν : Vacuum σ) (e : ∀ p, (realFunctor T S).obj (pointObj T p) ≅ pointColour S p)

omit [HasFiniteBiproducts C] in
/-- The corner cap of a fold of one point. -/
theorem cornerCap_foldCup (σ : Splittings B θ S) (hτ' : Function.Involutive τ) (a : α) :
    cornerCap
        (k' := (wordObj (fun a => pointColour S (pt a)) [τ a],
          wordObj (fun a => pointColour S (pt a)) [τ (τ a)]))
        (k := (wordObj (fun a => pointColour S (pt a)) [a],
          wordObj (fun a => pointColour S (pt a)) [τ a]))
        (partnerCap θ S hτ hτ' [a], partnerCap θ S hτ hτ' [τ a])
        (rimCups (fun a => star (bif (pt a).2 then T.topologicalSpin B (pt a).1 else 1) •
          pointCupAt θ S hτ a) [a]) =
      rimEval (pointCap θ S) hτ [τ a] := by
  have key : ∀ (p q r : M × Bool) (h : q = opposite p) (h' : r = opposite q) (x : q = opposite r),
      star (bif p.2 then T.topologicalSpin B p.1 else 1) •
          ((β_ (pointColour S r) (pointColour S q)).inv ≫
            pointColour S r ◁ eqToHom (congrArg (pointColour S) x) ≫ pointCap θ S r) =
        pointColour S q ◁ eqToHom (congrArg (pointColour S) h') ≫
          foldEval (pointCap θ S) q := by
    rintro ⟨s, b⟩ _ _ rfl rfl x
    cases b
    · simp only [opposite, cond_false, star_one, one_smul, eqToHom_refl,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
      rfl
    · simp only [opposite, eqToHom_refl, cond_true,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, foldEval, pointCap,
        ModifiedTrace.twistedEvaluation]
      change star (T.topologicalSpin B s) • ((β_ (S s) (S s)ᘁ).inv ≫ θ.hom.app (S s) ▷ (S s)ᘁ ≫
        (β_ (S s) (S s)ᘁ).hom ≫ ε_ (S s) (S s)ᘁ) = ε_ (S s) (S s)ᘁ
      rw [σ.twist, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul,
        B.star_topologicalSpin_mul, one_smul]
      erw [id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc]
  rw [rimCups_singleton, partnerCap_singleton, partnerCap_singleton, rimEval_singleton]
  refine (cornerCap_rightUnitor _ _ _).trans (congrArg (_ ≫ ·) ?_)
  have z := (pointCup_straight θ S (pt a) (pt (τ a)) (pt (τ (τ a))) (hτ a) (hτ (τ a))
    (congrArg pt (hτ' a).symm)).2
  rw [cornerCap_eq_zigzag]
  simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
  refine (congrArg (fun z => star (bif (pt a).2 then T.topologicalSpin B (pt a).1 else 1) •
    ((β_ _ _).inv ≫ _ ◁ z ≫ _)) z).trans ?_
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, capEval,
    ← MonoidalCategory.whiskerLeft_comp_assoc, eqToHom_trans]
  exact key _ _ _ (hτ a) (hτ (τ a)) ((congrArg pt (hτ' (τ a)).symm).trans (hτ (τ (τ a))))

/-- **The corners of a mirrored vertex**, folded on the partners of their points. -/
theorem cornerCap_rimCupImage (hτ' : Function.Involutive τ)
    (he : letI := ν.realMonoidal
      ∀ p, ε (realFunctor T S) ≫ (realFunctor T S).map (Modular.cup p) ≫
        δ (realFunctor T S) (pointObj T p) (pointObj T (opposite p)) ≫
          ((e p).hom ⊗ₘ (e (opposite p)).hom) = pointCup θ S p)
    (w : List α) :
    cornerCap (ν.rowCap e (partnerCap θ S hτ hτ') fun top => bif top then w.map τ else w)
        (ν.rimCupImage hτ w) =
      (tensor C).map (rimPartners w) ≫ rimEval (pointCap θ S) hτ (w.map τ).reverse := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  let _ := ν.realMonoidal
  let _ := ν.realBraided
  let F := realFunctor T S
  have hbr : ∀ Y Z : T.Obj, μ F Y Z ≫ F.map (β_ Y Z).hom =
      (β_ (F.obj Y) (F.obj Z)).hom ≫ μ F Z Y := fun Y Z => Functor.Braided.braided Y Z
  have hadj : ∀ w : List α, adjointHom (rimCap hτ B w) =
      rimCups (fun a => adjointHom (foldCap (T := T) hτ B a)) w := by
    intro w
    induction w with
    | nil => exact adjointHom_leftUnitor _
    | cons a w ih =>
      rw [show rimCap hτ B (a :: w) = δ (tensor T.Obj) (pointObj T (pt a), pointObj T (pt (τ a)))
          (pointsObj T pt w, pointsObj T pt (w.map τ)) ≫
          (foldCap hτ B a ⊗ₘ rimCap hτ B w) ≫ (λ_ _).hom from rfl, adjointHom_comp,
        adjointHom_comp, adjointHom_tensorHom,
        adjointHom_leftUnitor, adjointHom_δ, Category.assoc, ih]
      rfl
  have hg : ∀ a, ε F ≫ F.map (adjointHom (foldCap (T := T) hτ B a)) ≫ δ F _ _ ≫
        ((e (pt a)).hom ⊗ₘ (e (pt (τ a))).hom) =
      star (bif (pt a).2 then T.topologicalSpin B (pt a).1 else 1) • pointCupAt θ S hτ a := by
    intro a
    have key : ∀ (p q : M × Bool) (h : q = opposite p),
        ε F ≫ F.map (Modular.cup p ≫ pointObj T p ◁ eqToHom (congrArg (pointObj T) h.symm)) ≫
            δ F _ _ ≫ ((e p).hom ⊗ₘ (e q).hom) =
          pointCup θ S p ≫ pointColour S p ◁ eqToHom (congrArg (pointColour S) h).symm := by
      rintro p _ rfl
      simp only [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.comp_id]
      exact he p
    rw [foldCap, adjointHom_smul, capAt, adjointHom_adjointHom, F.map_smul, Linear.smul_comp,
      Linear.comp_smul]
    exact congrArg _ (key _ _ (hτ a))
  rw [rowCap, cornerCap_map_right, rimCupImage, cupImage]
  refine (congrArg (cornerCap _) ?_).trans
    (cornerCap_rimCups (pointCap θ S) hτ (partnerCap θ S hτ hτ') _ ?_
      (partnerCap_cons hτ hτ') (cornerCap_foldCup hτ σ hτ') w)
  · rw [hadj, Category.assoc, Category.assoc]
    exact map_rimCups F hbr (fun x => e (pt x)) hg w
  · change 𝟙_ C ◁ eqToHom rfl ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom
    simp

end Splittings.Vacuum

end LatticeConjectures.Skein
