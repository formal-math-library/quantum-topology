import Canon.Lemmas.LatticeConjectures.Modular.Matching
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Caps
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Turn
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.PivotalTwistBalanced

/-!
# Cups turned round

When the cups of the two orders of a pair differ by a crossing and a twist, the cups of a
noncrossing matching whose first points are turned round to the last places, in front of the
others or behind them and with the full twist of that side, are the cups of the turned word.

## Main definitions

* `LatticeConjectures.Modular.turnFront`, `LatticeConjectures.Modular.turnBehind`: a morphism
  out of the unit into a concatenation, with its first word turned to the last place.

## Main results

* `LatticeConjectures.Modular.IsCups.turn_front`, `LatticeConjectures.Modular.IsCups.turn_behind`:
  turned cups are cups.
* `LatticeConjectures.Skein.pointCup_turn_front`, `LatticeConjectures.Skein.pointCup_turn_behind`:
  the cups of the points of a ribbon category satisfy the hypothesis.
* `LatticeConjectures.Skein.isCups_rootRotate`: the cups of a word in two sheets with the root
  turned last, by `rootRotate`.
-/

universe w v u

open CategoryTheory MonoidalCategory BraidedCategory

noncomputable section

namespace LatticeConjectures.Modular

variable {α : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] {obj : α → C}
  {σ : α → α} {cup : ∀ a, 𝟙_ C ⟶ obj a ⊗ obj (σ a)}

/-- Cups of equal words are cups. -/
theorem IsCups.cast {l l' : List α} {f : 𝟙_ C ⟶ wordObj obj l} (h : IsCups σ cup l f)
    (e : l = l') : IsCups σ cup l' (f ≫ eqToHom (congrArg (wordObj obj) e)) := by
  subst e
  simpa using h

/-- A cast under a first point. -/
theorem whiskerLeft_wordObj_eqToHom (a : α) {l l' : List α} (e : l = l') :
    obj a ◁ eqToHom (congrArg (wordObj obj) e) =
      eqToHom (congrArg (fun m => wordObj obj (a :: m)) e) := by
  subst e
  simp
  rfl

/-- Splitting a word into three parts in two ways. -/
theorem appendIso_assoc : ∀ l₁ l₂ l₃ : List α,
    eqToHom (congrArg (wordObj obj) (List.append_assoc l₁ l₂ l₃)) ≫
        (appendIso obj l₁ (l₂ ++ l₃)).hom ≫ wordObj obj l₁ ◁ (appendIso obj l₂ l₃).hom =
      (appendIso obj (l₁ ++ l₂) l₃).hom ≫ (appendIso obj l₁ l₂).hom ▷ wordObj obj l₃ ≫
        (α_ _ _ _).hom
  | [], l₂, l₃ => by
    change 𝟙 _ ≫ (λ_ _).inv ≫ 𝟙_ C ◁ _ = _ ≫ (λ_ _).inv ▷ _ ≫ _
    rw [Category.id_comp, ← leftUnitor_inv_naturality]
    monoidal
  | a :: l₁, l₂, l₃ => by
    have e : eqToHom (congrArg (wordObj obj) (List.append_assoc (a :: l₁) l₂ l₃)) =
        obj a ◁ eqToHom (congrArg (wordObj obj) (List.append_assoc l₁ l₂ l₃)) :=
      (whiskerLeft_wordObj_eqToHom a (List.append_assoc l₁ l₂ l₃)).symm
    rw [e]
    change obj a ◁ _ ≫ (obj a ◁ (appendIso obj l₁ (l₂ ++ l₃)).hom ≫ (α_ _ _ _).inv) ≫
        (obj a ⊗ wordObj obj l₁) ◁ _ =
      (obj a ◁ (appendIso obj (l₁ ++ l₂) l₃).hom ≫ (α_ _ _ _).inv) ≫
        (obj a ◁ (appendIso obj l₁ l₂).hom ≫ (α_ _ _ _).inv) ▷ _ ≫ (α_ _ _ _).hom
    simp only [Category.assoc]
    rw [← associator_inv_naturality_right, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
      Category.assoc, appendIso_assoc l₁ l₂ l₃]
    monoidal

/-- A prefix from the unit stays one in front of a split word. -/
theorem prefixWith_append {l₁ : List α} (f : 𝟙_ C ⟶ wordObj obj l₁) (m n : List α) :
    prefixWith f (m ++ n) ≫ eqToHom (congrArg (wordObj obj) (List.append_assoc l₁ m n).symm) ≫
        (appendIso obj (l₁ ++ m) n).hom =
      (appendIso obj m n).hom ≫ prefixWith f m ▷ wordObj obj n := by
  have h := appendIso_assoc (obj := obj) l₁ m n
  rw [eqToHom_comp_iff] at h
  rw [← cancel_mono ((appendIso obj l₁ m).hom ▷ wordObj obj n ≫ (α_ _ _ _).hom)]
  simp only [Category.assoc, ← h, prefixWith, comp_whiskerRight, Iso.inv_hom_id_assoc,
    inv_hom_whiskerRight_assoc]
  rw [← whisker_exchange, ← leftUnitor_inv_naturality_assoc]
  monoidal

variable [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

variable (θ) in
/-- A morphism out of the unit into `r ++ q` with the word `r` turned to the last place, in
front of the word `q` and twisted. -/
def turnFront (r q : List α) (f : 𝟙_ C ⟶ wordObj obj (r ++ q)) :
    𝟙_ C ⟶ wordObj obj (q ++ r) :=
  f ≫ (appendIso obj r q).hom ≫ (β_ (wordObj obj r) (wordObj obj q)).hom ≫
    wordObj obj q ◁ θ.hom.app (wordObj obj r) ≫ (appendIso obj q r).inv

variable (θ) in
/-- A morphism out of the unit into `r ++ q` with the word `r` turned to the last place, behind
the word `q` and twisted back. -/
def turnBehind (r q : List α) (f : 𝟙_ C ⟶ wordObj obj (r ++ q)) :
    𝟙_ C ⟶ wordObj obj (q ++ r) :=
  f ≫ (appendIso obj r q).hom ≫ (β_ (wordObj obj q) (wordObj obj r)).inv ≫
    wordObj obj q ◁ θ.inv.app (wordObj obj r) ≫ (appendIso obj q r).inv

/-- A first point that leaves its arch by the front closes an arch at the end. -/
theorem IsCups.turn_point (hσ : Function.Involutive σ)
    (hcup : ∀ a, cup a ≫ (β_ (obj a) (obj (σ a))).hom ≫ obj (σ a) ◁ θ.hom.app (obj a) =
      cup (σ a) ≫ obj (σ a) ◁ eqToHom (congrArg obj (hσ a)))
    {a : α} {l : List α} {f : 𝟙_ C ⟶ wordObj obj (a :: l)} (hf : IsCups σ cup (a :: l) f) :
    IsCups σ cup (l ++ [a]) (f ≫ (β_ (obj a) (wordObj obj l)).hom ≫
      wordObj obj l ◁ (θ.hom.app (obj a) ≫ (ρ_ (obj a)).inv) ≫
        (appendIso obj l [a]).inv) := by
  cases hf with
  | @arch a' l₁ l₂ f₁ g hf₁ hg =>
    have key : ∀ (c : α) (e : c = a) (m : 𝟙_ C ⟶ obj (σ a) ⊗ obj c),
        cup a ≫ (β_ (obj a) (obj (σ a))).hom ≫ obj (σ a) ◁ θ.hom.app (obj a) =
          m ≫ obj (σ a) ◁ eqToHom (congrArg obj e) →
        IsCups σ cup (l₁ ++ σ a :: (l₂ ++ [c])) (m ≫ obj (σ a) ◁ ((ρ_ (obj c)).inv ≫
            prefixWith g [c]) ≫ prefixWith f₁ (σ a :: (l₂ ++ [c]))) →
        IsCups σ cup ((l₁ ++ σ a :: l₂) ++ [a]) (archHom σ cup a f₁ g ≫
          (β_ (obj a) (wordObj obj (l₁ ++ σ a :: l₂))).hom ≫
            wordObj obj (l₁ ++ σ a :: l₂) ◁ (θ.hom.app (obj a) ≫ (ρ_ (obj a)).inv) ≫
              (appendIso obj (l₁ ++ σ a :: l₂) [a]).inv) := by
      intro c e m hm hc
      cases e
      have hc' := hc.cast (List.append_assoc l₁ (σ a :: l₂) [a]).symm
      convert hc' using 1
      have hp := prefixWith_append f₁ (σ a :: l₂) [a]
      have hg' : prefixWith g [a] ≫ (appendIso obj l₂ [a]).hom =
          (λ_ (wordObj obj [a])).inv ≫ g ▷ wordObj obj [a] := by
        simp [prefixWith]
      rw [← cancel_mono (appendIso obj (l₁ ++ σ a :: l₂) [a]).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      erw [hp]
      rw [appendIso_cons_hom, archHom]
      simp only [Category.assoc, ← whiskerLeft_comp_assoc, hg']
      rw [braiding_naturality_right_assoc, ← whisker_exchange]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [reassoc_of% hm]
      generalize prefixWith f₁ (σ a :: l₂) = P
      simp only [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      monoidal
    exact key (σ (σ a)) (hσ a) (cup (σ a)) (hcup a) (by
      simpa [Modular.join, archHom, Category.assoc] using
        hf₁.join (IsCups.arch (σ a) hg IsCups.nil))

omit [BraidedCategory C] in
/-- A word of one point is its object. -/
theorem appendIso_singleton_inv (a : α) (l : List α) :
    (appendIso obj [a] l).inv = (α_ _ _ _).hom ≫ obj a ◁ (λ_ _).hom :=
  rfl

/-- Two factors turned one after the other are their product turned. -/
theorem turn_tensor (hθ : TensorCat.IsTwist θ) (A R Q : C) :
    (β_ A (R ⊗ Q)).hom ≫ (R ⊗ Q) ◁ θ.hom.app A ≫ (α_ _ _ _).hom ≫ (β_ R (Q ⊗ A)).hom ≫
        (Q ⊗ A) ◁ θ.hom.app R ≫ (α_ _ _ _).hom =
      (α_ _ _ _).inv ≫ (β_ (A ⊗ R) Q).hom ≫ Q ◁ θ.hom.app (A ⊗ R) := by
  rw [hθ A R]
  obtain ⟨u, hu⟩ : ∃ u : A ⟶ A, u = θ.hom.app A := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : R ⟶ R, v = θ.hom.app R := ⟨_, rfl⟩
  simp only [← hu, ← hv]
  dsimp only [Functor.id_obj]
  calc
    _ = (β_ A (R ⊗ Q)).hom ≫ (α_ R Q A).hom ≫
        (R ◁ (Q ◁ u) ≫ (β_ R (Q ⊗ A)).hom) ≫
          (Q ⊗ A) ◁ v ≫ (α_ _ _ _).hom := by monoidal
    _ = ((β_ A (R ⊗ Q)).hom ≫ (β_ R Q).hom ▷ A) ⊗≫ Q ◁ (β_ R A).hom ⊗≫
        Q ◁ (u ⊗ₘ v) := by
      rw [braiding_naturality_right, braiding_tensor_right_hom R Q A, tensorHom_def]
      monoidal
    _ = _ := by
      rw [← braiding_naturality_right, braiding_tensor_right_hom A Q R,
        braiding_tensor_left_hom A R Q]
      monoidal

/-- A point turned and then the points that followed it are all of them turned. -/
theorem turn_word (hθ : TensorCat.IsTwist θ) {A R Q X E : C} (e : X ≅ R ⊗ Q)
    (e' : E ≅ Q ⊗ (A ⊗ 𝟙_ C)) :
    (β_ A X).hom ≫ X ◁ (θ.hom.app A ≫ (ρ_ A).inv) ≫ e.hom ▷ _ ≫ (α_ _ _ _).hom ≫
        R ◁ e'.inv ≫ (β_ R E).hom ≫ E ◁ θ.hom.app R ≫ e'.hom ▷ R ≫ (α_ _ _ _).hom ≫
          Q ◁ ((α_ _ _ _).hom ≫ A ◁ (λ_ R).hom) =
      A ◁ e.hom ≫ (α_ _ _ _).inv ≫ (β_ (A ⊗ R) Q).hom ≫ Q ◁ θ.hom.app (A ⊗ R) := by
  dsimp only [Functor.id_obj]
  rw [braiding_naturality_right_assoc, ← whisker_exchange_assoc, ← comp_whiskerRight_assoc,
    Iso.inv_hom_id, id_whiskerRight, Category.id_comp, whisker_exchange_assoc,
    ← braiding_naturality_right_assoc A e.hom, ← turn_tensor hθ A R Q]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  refine congrArg (fun k => A ◁ e.hom ≫ (β_ A (R ⊗ Q)).hom ≫ (R ⊗ Q) ◁ θ.hom.app A ≫ k) ?_
  rw [associator_naturality_right_assoc, braiding_naturality_right_assoc,
    ← whisker_exchange_assoc]
  monoidal

/-- **Cups turned round in front**: the cups of a word with its first points turned to the last
places, in front of the others and twisted, are the cups of the turned word. -/
theorem IsCups.turn_front (hθ : TensorCat.IsTwist θ) (hσ : Function.Involutive σ)
    (hcup : ∀ a, cup a ≫ (β_ (obj a) (obj (σ a))).hom ≫ obj (σ a) ◁ θ.hom.app (obj a) =
      cup (σ a) ≫ obj (σ a) ◁ eqToHom (congrArg obj (hσ a))) :
    ∀ (r q : List α) {f : 𝟙_ C ⟶ wordObj obj (r ++ q)}, IsCups σ cup (r ++ q) f →
      IsCups σ cup (q ++ r) (turnFront θ r q f)
  | [], q, f, hf => by
    have h := hf.cast (List.append_nil q).symm
    convert h using 1
    have h' : ∀ l : List α, (appendIso obj l []).inv =
        (ρ_ (wordObj obj l)).hom ≫ eqToHom (congrArg (wordObj obj) (List.append_nil l).symm) := by
      intro l
      induction l with
      | nil => exact unitors_equal.trans (Category.comp_id _).symm
      | cons a l ih =>
        rw [appendIso_cons_inv, ih, MonoidalCategory.whiskerLeft_comp,
          whiskerLeft_wordObj_eqToHom a (List.append_nil l).symm]
        change _ = (ρ_ (obj a ⊗ wordObj obj l)).hom ≫ _
        rw [rightUnitor_tensor_hom, Category.assoc]
        rfl
    rw [turnFront, appendIso_nil_hom, h']
    dsimp only [wordObj]
    rw [TensorCat.IsTwist.app_unit hθ, braiding_tensorUnit_left]
    simp
  | a :: r, q, f, hf => by
    have h := IsCups.turn_front hθ hσ hcup r (q ++ [a])
      ((hf.turn_point hσ hcup).cast (List.append_assoc r q [a]))
    change IsCups σ cup (q ++ ([a] ++ r)) _
    convert h.cast (List.append_assoc q [a] r) using 1
    have e₁ := appendIso_assoc (obj := obj) r q [a]
    have e₂ := appendIso_assoc (obj := obj) q [a] r
    have k₁ : (appendIso obj (r ++ q) [a]).inv ≫
        eqToHom (congrArg (wordObj obj) (List.append_assoc r q [a])) ≫
          (appendIso obj r (q ++ [a])).hom =
        (appendIso obj r q).hom ▷ _ ≫ (α_ _ _ _).hom ≫
          wordObj obj r ◁ (appendIso obj q [a]).inv := by
      rw [← cancel_mono (wordObj obj r ◁ (appendIso obj q [a]).hom)]
      simp only [Category.assoc, e₁, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom]
      simp
    have k₂ : (appendIso obj (q ++ [a]) r).inv ≫
        eqToHom (congrArg (wordObj obj) (List.append_assoc q [a] r)) =
        (appendIso obj q [a]).hom ▷ _ ≫ (α_ _ _ _).hom ≫
          wordObj obj q ◁ (appendIso obj [a] r).inv ≫ (appendIso obj q (a :: r)).inv := by
      rw [← cancel_mono ((appendIso obj q ([a] ++ r)).hom ≫
        wordObj obj q ◁ (appendIso obj [a] r).hom)]
      simp only [Category.assoc, e₂, Iso.inv_hom_id_assoc]
      erw [Iso.inv_hom_id_assoc, whiskerLeft_inv_hom]
      simp
    unfold turnFront
    simp only [Category.assoc]
    rw [k₂]
    erw [reassoc_of% k₁]
    rw [appendIso_singleton_inv, appendIso_cons_hom]
    simp only [Category.assoc]
    have hk := turn_word hθ (A := obj a) (appendIso obj r q) (appendIso obj q [a])
    have hk' := congrArg (· ≫ (appendIso obj q (a :: r)).inv) hk.symm
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp] at hk' ⊢
    exact congrArg (f ≫ ·) hk'


/-- **Cups turned round behind**: the cups of a word with its first points turned to the last
places, behind the others and twisted back, are the cups of the turned word. -/
theorem IsCups.turn_behind (hθ : TensorCat.IsTwist θ) (hσ : Function.Involutive σ)
    (hcup : ∀ a, cup a ≫ (β_ (obj (σ a)) (obj a)).inv ≫ obj (σ a) ◁ θ.inv.app (obj a) =
      cup (σ a) ≫ obj (σ a) ◁ eqToHom (congrArg obj (hσ a)))
    (r q : List α) {f : 𝟙_ C ⟶ wordObj obj (r ++ q)} (hf : IsCups σ cup (r ++ q) f) :
    IsCups σ cup (q ++ r) (turnBehind θ r q f) :=
  @IsCups.turn_front α C _ _ obj σ cup (reverseBraiding C) θ.symm hθ.symm_reverseBraiding hσ hcup
    r q f hf

end LatticeConjectures.Modular

namespace LatticeConjectures.Skein

open Modular

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {M : Type w} {S : M → C} {α : Type*}
  {pt : α → M × Bool} {σ : α → α}

/-- The twist slides through the cup of a dual pair. -/
theorem coevaluation_twist_slide (hθ : TensorCat.IsRibbon θ) (X : C) :
    η_ X Xᘁ ≫ θ.inv.app X ▷ Xᘁ ≫ X ◁ θ.hom.app Xᘁ = η_ X Xᘁ := by
  have h := Pivotal.coevaluation_comp_whiskerLeft_inv_of_rightMate X (Xᘁ : C)
    (t := θ.app X) (t' := θ.app (Xᘁ : C)) (hθ.rightMate_app X (Xᘁ : C))
  simp only [Iso.app_inv] at h
  dsimp only [Functor.id_obj] at h ⊢
  rw [← reassoc_of% h, ← MonoidalCategory.whiskerLeft_comp]
  simp

variable (S) in
/-- The cup of a pair of opposite points, crossed in front and twisted, is the cup of the pair
in the other order. -/
theorem pointCup_turn_front (hθ : TensorCat.IsRibbon θ) (p : M × Bool) :
    pointCup θ S p ≫ (β_ (pointColour S p) (pointColour S (opposite p))).hom ≫
        pointColour S (opposite p) ◁ θ.hom.app (pointColour S p) =
      pointCup θ S (opposite p) ≫
        pointColour S (opposite p) ◁ eqToHom (congrArg (pointColour S)
          (Prod.ext rfl (Bool.not_not p.2) : opposite (opposite p) = p)) := by
  obtain ⟨s, _ | _⟩ := p
  · change leftCup θ (S s) ≫ (β_ (S s)ᘁ (S s)).hom ≫ S s ◁ θ.hom.app (S s)ᘁ =
      η_ (S s) (S s)ᘁ ≫ S s ◁ 𝟙 _
    rw [MonoidalCategory.whiskerLeft_id, Category.comp_id, leftCup, Category.assoc,
      Category.assoc]
    erw [BraidedCategory.braiding_naturality_right_assoc, Iso.inv_hom_id_assoc]
    exact coevaluation_twist_slide hθ (S s)
  · change η_ (S s) (S s)ᘁ ≫ (β_ (S s) (S s)ᘁ).hom ≫ (S s)ᘁ ◁ θ.hom.app (S s) =
      leftCup θ (S s) ≫ (S s)ᘁ ◁ 𝟙 _
    rw [MonoidalCategory.whiskerLeft_id, Category.comp_id, leftCup]
    exact (hθ.twistedPairing_coevaluation_eq (S s)).symm

variable (S) in
/-- The cup of a pair of opposite points, crossed behind and twisted back, is the cup of the pair
in the other order. -/
theorem pointCup_turn_behind (hθ : TensorCat.IsRibbon θ) (p : M × Bool) :
    pointCup θ S p ≫ (β_ (pointColour S (opposite p)) (pointColour S p)).inv ≫
        pointColour S (opposite p) ◁ θ.inv.app (pointColour S p) =
      pointCup θ S (opposite p) ≫
        pointColour S (opposite p) ◁ eqToHom (congrArg (pointColour S)
          (Prod.ext rfl (Bool.not_not p.2) : opposite (opposite p) = p)) := by
  obtain ⟨s, _ | _⟩ := p
  · change leftCup θ (S s) ≫ (β_ (S s) (S s)ᘁ).inv ≫ S s ◁ θ.inv.app (S s)ᘁ =
      η_ (S s) (S s)ᘁ ≫ S s ◁ 𝟙 _
    have h : leftCup θ (S s) =
        η_ (S s) (S s)ᘁ ≫ (β_ (S s) (S s)ᘁ).hom ≫ (S s)ᘁ ◁ θ.hom.app (S s) :=
      hθ.twistedPairing_coevaluation_eq (S s)
    rw [MonoidalCategory.whiskerLeft_id, Category.comp_id, h, Category.assoc, Category.assoc]
    erw [BraidedCategory.braiding_inv_naturality_right_assoc, Iso.hom_inv_id_assoc]
    refine (congrArg (· ≫ θ.hom.app (S s) ▷ (S s)ᘁ ≫ S s ◁ θ.inv.app (S s)ᘁ)
      (coevaluation_twist_slide hθ (S s)).symm).trans ?_
    simp only [Category.assoc]
    dsimp only [Functor.id_obj]
    rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id_app,
      ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id_app]
    simp
  · change η_ (S s) (S s)ᘁ ≫ (β_ (S s)ᘁ (S s)).inv ≫ (S s)ᘁ ◁ θ.inv.app (S s) =
      leftCup θ (S s) ≫ (S s)ᘁ ◁ 𝟙 _
    rw [MonoidalCategory.whiskerLeft_id, Category.comp_id, leftCup]

/-- **The rotated cups of a vertex**: for cups of points of a ribbon category, a word in two
sheets whose root is turned to the last place by `rootRotate` consists of the cups of the two
turned words. -/
theorem isCups_rootRotate (hθ : TensorCat.IsRibbon θ) (hσ : Function.Involutive σ)
    (hpt : ∀ a, pt (σ a) = opposite (pt a))
    {cup : ∀ a, 𝟙_ C ⟶ pointColour S (pt a) ⊗ pointColour S (pt (σ a))}
    (hcup : ∀ a, cup a = pointCup θ S (pt a) ≫
      pointColour S (pt a) ◁ eqToHom (congrArg (pointColour S) (hpt a)).symm)
    {rb qb rt qt : List α}
    {fb : 𝟙_ C ⟶ wordObj (fun a => pointColour S (pt a)) (rb ++ qb)}
    {ft : 𝟙_ C ⟶ wordObj (fun a => pointColour S (pt a)) (rt ++ qt)}
    (hb : IsCups σ cup (rb ++ qb) fb) (ht : IsCups σ cup (rt ++ qt) ft) :
    let n : 𝟙_ (C × C) ⟶ (wordObj (fun a => pointColour S (pt a)) rb, wordObj _ rt) ⊗
        (wordObj (fun a => pointColour S (pt a)) qb, wordObj _ qt) :=
      (fb ≫ (appendIso _ rb qb).hom, ft ≫ (appendIso _ rt qt).hom)
    IsCups σ cup (qb ++ rb) ((n ≫ rootRotate (θ := θ) _ _).1 ≫ (appendIso _ qb rb).inv) ∧
      IsCups σ cup (qt ++ rt) ((n ≫ rootRotate (θ := θ) _ _).2 ≫ (appendIso _ qt rt).inv) := by
  refine ⟨?_, ?_⟩
  · simpa [rootRotate, turnBehind] using IsCups.turn_behind hθ.1 hσ (fun a => by
      have key : ∀ (p q : M × Bool) (e : q = opposite p) (e' : opposite q = p),
          pointCup θ S p ≫ pointColour S p ◁ eqToHom (congrArg (pointColour S) e).symm ≫
            (β_ (pointColour S q) (pointColour S p)).inv ≫
              pointColour S q ◁ θ.inv.app (pointColour S p) =
          pointCup θ S q ≫ pointColour S q ◁ eqToHom (congrArg (pointColour S) e') := by
        rintro p _ rfl e'
        simpa using pointCup_turn_behind S hθ p
      have e' : opposite (pt (σ a)) = pt a := by rw [← hpt, hσ]
      rw [hcup, hcup, Category.assoc, key _ _ (hpt a) e', Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, eqToHom_trans]) rb qb hb
  · simpa [rootRotate, turnFront] using IsCups.turn_front hθ.1 hσ (fun a => by
      have key : ∀ (p q : M × Bool) (e : q = opposite p) (e' : opposite q = p),
          pointCup θ S p ≫ pointColour S p ◁ eqToHom (congrArg (pointColour S) e).symm ≫
            (β_ (pointColour S p) (pointColour S q)).hom ≫
              pointColour S q ◁ θ.hom.app (pointColour S p) =
          pointCup θ S q ≫ pointColour S q ◁ eqToHom (congrArg (pointColour S) e') := by
        rintro p _ rfl e'
        simpa using pointCup_turn_front S hθ p
      have e' : opposite (pt (σ a)) = pt a := by rw [← hpt, hσ]
      rw [hcup, hcup, Category.assoc, key _ _ (hpt a) e', Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, eqToHom_trans]) rt qt ht

end LatticeConjectures.Skein
