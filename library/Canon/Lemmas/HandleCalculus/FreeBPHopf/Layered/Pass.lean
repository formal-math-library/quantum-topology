/-
A chord passing several others, and the third move for three chords.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.Exchange
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Exchange

/-!
# Passing products and linear maps

Passing a tensor product of modules is passing one factor after the other, and linear maps are
passed.  Turned top first, a chord descends past the inputs of an operation and past its outputs
alike once the operation is linear for the actions at both ends of that chord.  The exchange of two
chords is linear in this sense, which gives the third move.

## Main results

* `RibbonData.pass_tensor`, `RibbonData.pass_natural`.
* `RibbonData.sink_join`, `sink_split`, `sink_close`, `sink_insert`: the sinking identities.
* `RibbonData.swap_linear`, `RibbonData.exch_braid`.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.ActionAlgebra
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.FreeBP

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The first of three factors descends past the two others turned lowest first. -/
theorem frontTwo_conj {X : C} (S T : X ⊗ X ⟶ X ⊗ X) :
    frontTwo ((β_ X X).hom ≫ S ≫ (β_ X X).inv) ≫ X ◁ ((β_ X X).hom ≫ T ≫ (β_ X X).inv) =
      X ◁ (β_ X X).hom ≫ (β_ X (X ⊗ X)).hom ≫
        ((α_ X X X).hom ≫ X ◁ S ≫ (α_ X X X).inv ≫ T ▷ X ≫ (α_ X X X).hom) ≫
        (β_ (X ⊗ X) X).inv ≫ (β_ X X).inv ▷ X ≫ (α_ X X X).hom := by
  set F : (X ⊗ X ⟶ X ⊗ X) → (X ⊗ (X ⊗ X) ⟶ X ⊗ (X ⊗ X)) := fun f => frontTwo f with hF
  have nS : ∀ {V : C} (g : X ⊗ (X ⊗ X) ⟶ V), F S ≫ X ◁ (β_ X X).hom ≫ F (β_ X X).hom ≫ g =
      X ◁ (β_ X X).hom ≫ F (β_ X X).hom ≫ X ◁ S ≫ g := fun g => by
    have := BraidedCategory.braiding_naturality_left S X
    simp only [BraidedCategory.braiding_tensor_left_hom, Category.assoc] at this
    simp only [hF, frontTwo, Category.assoc]
    rw [reassoc_of% this, Iso.inv_hom_id_assoc]
  have nT : ∀ {V : C} (g : X ⊗ (X ⊗ X) ⟶ V), X ◁ T ≫ F (β_ X X).hom ≫ X ◁ (β_ X X).hom ≫ g =
      F (β_ X X).hom ≫ X ◁ (β_ X X).hom ≫ F T ≫ g := fun g => by
    have := BraidedCategory.braiding_naturality_right X T
    simp only [BraidedCategory.braiding_tensor_right_hom, Category.assoc] at this
    have e := congrArg (· ≫ (α_ X X X).hom ≫ g) this
    simpa [hF, frontTwo] using e
  have yb : ∀ {V : C} (g : X ⊗ (X ⊗ X) ⟶ V),
      X ◁ (β_ X X).hom ≫ F (β_ X X).hom ≫ X ◁ (β_ X X).hom ≫ g =
        F (β_ X X).hom ≫ X ◁ (β_ X X).hom ≫ F (β_ X X).hom ≫ g := fun g => by
    have e := congrArg (· ≫ g) (BraidedCategory.yang_baxter X X X)
    simpa [hF, frontTwo] using e.symm
  have comp : ∀ (f g : X ⊗ X ⟶ X ⊗ X), F (f ≫ g) = F f ≫ F g := fun f g => by
    simp [hF, frontTwo]
  have cancel : ∀ {V : C} (g : X ⊗ (X ⊗ X) ⟶ V),
      F (β_ X X).inv ≫ F (β_ X X).hom ≫ g = g := fun g => by simp [hF, frontTwo]
  have tail : F (β_ X X).hom ≫ X ◁ (β_ X X).hom ≫ F (β_ X X).inv ≫ X ◁ (β_ X X).inv ≫
      F (β_ X X).inv = X ◁ (β_ X X).inv := by
    refine (cancel_epi (X ◁ (β_ X X).hom)).1 ?_
    rw [yb]
    simp [hF, frontTwo]
  symm
  calc _ = X ◁ (β_ X X).hom ≫ F (β_ X X).hom ≫ X ◁ (β_ X X).hom ≫ X ◁ S ≫ F T ≫
        F (β_ X X).inv ≫ X ◁ (β_ X X).inv ≫ F (β_ X X).inv := by
        simp [hF, frontTwo]
    _ = F (β_ X X).hom ≫ F S ≫ X ◁ (β_ X X).hom ≫ F (β_ X X).hom ≫ F T ≫
        F (β_ X X).inv ≫ X ◁ (β_ X X).inv ≫ F (β_ X X).inv := by
        rw [yb, nS]
    _ = F (β_ X X).hom ≫ F S ≫ F (β_ X X).inv ≫
        (F (β_ X X).hom ≫ X ◁ (β_ X X).hom ≫ F (β_ X X).hom ≫ F T ≫
          F (β_ X X).inv ≫ X ◁ (β_ X X).inv ≫ F (β_ X X).inv) := by
        rw [cancel]
    _ = F ((β_ X X).hom ≫ S ≫ (β_ X X).inv) ≫
        X ◁ (β_ X X).hom ≫ X ◁ T ≫ X ◁ (β_ X X).inv := by
        rw [← yb, ← nT, tail, comp, comp]
        simp only [Category.assoc]
    _ = _ := by simp [hF]

variable {X : C} [HopfObj X] {Y Z W : C}

namespace RibbonData

variable (K : RibbonData X)

/-- The inverse copairing winds around a tensor product one factor after the other. -/
theorem wind_wInv_tensorAct {a : X ⊗ Y ⟶ Y} {b : X ⊗ Z ⟶ Z} (ha : IsModule a) (hb : IsModule b) :
    wind K.wInv (tensorAct a b) =
      wind K.wInv (actLeft a Z) ≫ wind K.wInv (actRight Y b) := by
  have hl : IsModule (actLeft a Z) :=
    tensorAct_trivial_right (X := X) (Z := Z) a ▸ ha.tensor IsModule.trivial
  have hr : IsModule (actRight Y b) :=
    tensorAct_trivial_left (X := X) (Y := Y) b ▸ IsModule.trivial.tensor hb
  have h : wind K.w (tensorAct a b) ≫ wind K.wInv (actLeft a Z) ≫ wind K.wInv (actRight Y b) =
      𝟙 _ := by
    rw [tensorAct, K.wind_compAct, Category.assoc, ← Category.assoc (wind K.w (actLeft a Z)),
      wind_wind hl, K.w_wInv, wind_one hl, Category.id_comp, wind_wind hr, K.w_wInv, wind_one hr]
  calc _ = wind K.wInv (tensorAct a b) ≫ wind K.w (tensorAct a b) ≫
        wind K.wInv (actLeft a Z) ≫ wind K.wInv (actRight Y b) := by rw [h, Category.comp_id]
    _ = _ := by
        rw [← Category.assoc, wind_wind (ha.tensor hb), K.wInv_w, wind_one (ha.tensor hb),
          Category.id_comp]

/-- A free factor passes trivial actions by the inverse braiding. -/
theorem pass_trivial : K.pass (trivialAct X Y) (trivialAct X Y) = (β_ X Y).inv := by
  rw [pass, lift_trivial K.wInv_counit_right, K.cross_trivial]

/-- Passing a tensor product is passing one factor after the other. -/
theorem pass_tensor {a₁ : X ⊗ Y ⟶ Y} {b₁ : X ⊗ Z ⟶ Z} (ha : IsModule a₁) (hb : IsModule b₁)
    (a₂ : X ⊗ Y ⟶ Y) (b₂ : X ⊗ Z ⟶ Z) :
    K.pass (tensorAct a₁ b₁) (tensorAct a₂ b₂) = (α_ Y Z X).hom ≫ Y ◁ K.pass b₁ b₂ ≫
      (α_ Y X Z).inv ≫ K.pass a₁ a₂ ▷ Z ≫ (α_ X Y Z).hom := by
  have h : coact K.wInv (tensorAct a₁ b₁) = coact K.wInv (actLeft a₁ Z) ≫
      X ◁ coact K.wInv (actRight Y b₁) ≫ (α_ X X _).inv ≫ μ[X] ▷ (Y ⊗ Z) := by
    rw [← unitNext_wind, K.wind_wInv_tensorAct ha hb, wind_wind_eq, unitNext_mul]
  have inner : lift K.wInv (actRight Y b₁) (K.cross (tensorAct a₂ b₂)) = (α_ Y Z X).hom ≫
      Y ◁ K.pass b₁ b₂ ≫ (α_ Y X Z).inv ≫ K.cross a₂ ▷ Z ≫ (α_ X Y Z).hom := by
    rw [K.cross_tensor]
    simp only [lift, pass, coact_actRight]
    symm
    calc _ = 𝟙 _ ⊗≫ Y ◁ coact K.wInv b₁ ▷ X ⊗≫ (Y ⊗ X) ◁ K.cross b₂ ⊗≫
          (Y ◁ μ[X] ≫ K.cross a₂) ▷ Z ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ Y ◁ coact K.wInv b₁ ▷ X ⊗≫
          ((Y ⊗ X) ◁ K.cross b₂ ≫ (β_ X Y).inv ▷ (X ⊗ Z)) ⊗≫
          X ◁ K.cross a₂ ▷ Z ⊗≫ μ[X] ▷ (Y ⊗ Z) := by
          rw [K.mul_cross]
          monoidal
      _ = _ := by
          rw [whisker_exchange]
          monoidal
  rw [pass, lift_of_coact h, inner]
  simp only [lift, pass, coact_actLeft]
  calc _ = 𝟙 _ ⊗≫ (coact K.wInv a₁ ▷ (Z ⊗ X) ≫
        (X ⊗ Y) ◁ lift K.wInv b₁ (K.cross b₂)) ⊗≫ X ◁ K.cross a₂ ▷ Z ⊗≫ μ[X] ▷ (Y ⊗ Z) := by
        simp only [lift]
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [lift]
        monoidal

/-- Linear maps are passed. -/
theorem pass_natural {a₁ a₂ : X ⊗ Y ⟶ Y} {b₁ b₂ : X ⊗ Z ⟶ Z} {f : Y ⟶ Z}
    (h₁ : IsLinear a₁ b₁ f) (h₂ : IsLinear a₂ b₂ f) :
    f ▷ X ≫ K.pass b₁ b₂ = K.pass a₁ a₂ ≫ X ◁ f := by
  simp only [pass, lift]
  calc _ = 𝟙 _ ⊗≫ (f ≫ coact K.wInv b₁) ▷ X ⊗≫ X ◁ K.cross b₂ ⊗≫ μ[X] ▷ Z := by monoidal
    _ = 𝟙 _ ⊗≫ coact K.wInv a₁ ▷ X ⊗≫ X ◁ (f ▷ X ≫ K.cross b₂) ⊗≫ μ[X] ▷ Z := by
        rw [← coact_natural h₁]
        monoidal
    _ = 𝟙 _ ⊗≫ coact K.wInv a₁ ▷ X ⊗≫ X ◁ K.cross a₂ ⊗≫ ((X ⊗ X) ◁ f ≫ μ[X] ▷ Z) := by
        rw [K.cross_natural h₂]
        monoidal
    _ = _ := by
        rw [whisker_exchange]
        monoidal

/-- A chord descends past two chords to be joined and past the joined one alike. -/
theorem sink_join {a₁ a₂ b₁ b₂ j₁ j₂ : X ⊗ X ⟶ X} (ha : IsModule a₁) (hb : IsModule b₁)
    {m : X ⊗ X ⟶ X} (h₁ : IsLinear (tensorAct b₁ a₁) j₁ ((β_ X X).inv ≫ m))
    (h₂ : IsLinear (tensorAct b₂ a₂) j₂ ((β_ X X).inv ≫ m)) :
    frontTwo ((β_ X X).hom ≫ K.pass a₁ a₂ ≫ (β_ X X).inv) ≫
      X ◁ ((β_ X X).hom ≫ K.pass b₁ b₂ ≫ (β_ X X).inv) ≫ (α_ X X X).inv ≫ m ▷ X =
      X ◁ m ≫ (β_ X X).hom ≫ K.pass j₁ j₂ ≫ (β_ X X).inv := by
  rw [reassoc_of% (frontTwo_conj (K.pass a₁ a₂) (K.pass b₁ b₂))]
  rw [← reassoc_of% (K.pass_tensor hb ha b₂ a₂), Iso.hom_inv_id_assoc, ← comp_whiskerRight,
    ← BraidedCategory.braiding_inv_naturality_right, ← reassoc_of% (K.pass_natural h₁ h₂),
    ← reassoc_of% (BraidedCategory.braiding_naturality_right X ((β_ X X).inv ≫ m))]
  simp

/-- A chord descends past a chord to be split and past its two parts alike. -/
theorem sink_split {u₁ u₂ a₁ a₂ b₁ b₂ : X ⊗ X ⟶ X} (ha : IsModule a₁) (hb : IsModule b₁)
    {D : X ⟶ X ⊗ X} (h₁ : IsLinear u₁ (tensorAct b₁ a₁) (D ≫ (β_ X X).hom))
    (h₂ : IsLinear u₂ (tensorAct b₂ a₂) (D ≫ (β_ X X).hom)) :
    ((β_ X X).hom ≫ K.pass u₁ u₂ ≫ (β_ X X).inv) ≫ D ▷ X ≫ (α_ X X X).hom =
      X ◁ D ≫ frontTwo ((β_ X X).hom ≫ K.pass a₁ a₂ ≫ (β_ X X).inv) ≫
        X ◁ ((β_ X X).hom ≫ K.pass b₁ b₂ ≫ (β_ X X).inv) := by
  rw [frontTwo_conj, ← K.pass_tensor hb ha, ← MonoidalCategory.whiskerLeft_comp_assoc,
    reassoc_of% (BraidedCategory.braiding_naturality_right X (D ≫ (β_ X X).hom)),
    reassoc_of% (K.pass_natural h₁ h₂),
    reassoc_of% (BraidedCategory.braiding_inv_naturality_right (X := X) (D ≫ (β_ X X).hom))]
  simp

/-- A chord descends past a removed one. -/
theorem sink_close {u₁ u₂ : X ⊗ X ⟶ X} {f : X ⟶ 𝟙_ C}
    (h₁ : IsLinear u₁ (trivialAct X (𝟙_ C)) f) (h₂ : IsLinear u₂ (trivialAct X (𝟙_ C)) f) :
    ((β_ X X).hom ≫ K.pass u₁ u₂ ≫ (β_ X X).inv) ≫ f ▷ X ≫ (λ_ X).hom =
      X ◁ f ≫ (ρ_ X).hom := by
  simp only [Category.assoc]
  rw [← BraidedCategory.braiding_inv_naturality_right_assoc,
    ← reassoc_of% (K.pass_natural h₁ h₂), K.pass_trivial,
    ← BraidedCategory.braiding_naturality_right_assoc]
  simp [braiding_tensorUnit_right, braiding_inv_tensorUnit_right, braiding_inv_tensorUnit_left]

/-- A chord descends past an inserted one. -/
theorem sink_insert {u₁ u₂ : X ⊗ X ⟶ X} {e : 𝟙_ C ⟶ X}
    (h₁ : IsLinear (trivialAct X (𝟙_ C)) u₁ e) (h₂ : IsLinear (trivialAct X (𝟙_ C)) u₂ e) :
    (ρ_ X).inv ≫ X ◁ e ≫ (β_ X X).hom ≫ K.pass u₁ u₂ ≫ (β_ X X).inv =
      (λ_ X).inv ≫ e ▷ X := by
  rw [BraidedCategory.braiding_naturality_right_assoc, reassoc_of% (K.pass_natural h₁ h₂),
    K.pass_trivial, BraidedCategory.braiding_inv_naturality_right]
  simp [braiding_tensorUnit_right, braiding_inv_tensorUnit_right, braiding_inv_tensorUnit_left]

/-- The exchange of two chords is linear for the actions at every position. -/
theorem swap_linear {u w : Chord} (h : IsPair u w) (p : ℕ) :
    IsLinear (tensorAct (prefixAct X p u) (prefixAct X p w))
      (tensorAct (prefixAct X p w) (prefixAct X p u)) (K.swap u w) := by
  have up : ∀ {u w : Chord}, IsPair u w → w.1 < u.1 →
      IsLinear (tensorAct (prefixAct X p u) (prefixAct X p w))
        (tensorAct (prefixAct X p w) (prefixAct X p u)) (K.swap u w) := by
    intro u w h hlt
    obtain ⟨hu, hw, h₁, h₂, h₃, h₄⟩ := h
    rw [K.swap_of_gt hlt]
    rcases Nat.lt_or_ge p w.1 with g | g
    · rw [prefixAct_none g, prefixAct_none (by omega), tensorAct_trivial]
      exact trivialAct_linear _
    rcases Nat.lt_or_ge p w.2 with g' | g'
    · rw [prefixAct_left g g']
      rcases Nat.lt_or_ge p u.1 with k | k
      · rw [prefixAct_none k]
        exact K.cross_linear_trivial _
      rcases Nat.lt_or_ge p u.2 with k' | k'
      · rw [prefixAct_left k k']
        rcases Nat.lt_or_ge w.2 u.2 with e | e
        · rw [prefixAct_left (by omega) e]
          exact K.cross_linear IsModule.mul
        · rw [prefixAct_both (by omega) e]
          exact K.cross_linear_adjoint
      · rw [prefixAct_both k k', prefixAct_both (p := w.2) (by omega) (by omega)]
        exact K.cross_linear IsModule.adjoint
    · rw [prefixAct_both g g']
      rcases Nat.lt_or_ge w.2 u.1 with e | e
      · rw [prefixAct_none e, K.cross_trivial]
        exact K.braidingInv_linear (IsModule.prefix _ _)
      refine K.cross_linear_adjoint_right (IsModule.prefix _ _) ?_
      rcases Nat.lt_or_ge w.2 u.2 with e' | e'
      · rw [prefixAct_left e e']
        rcases Nat.lt_or_ge p u.2 with k | k
        · rw [prefixAct_left (by omega) k]
          exact IsModule.mul.act_linear
        · rw [prefixAct_both (by omega) k]
          exact mul_linear_adjoint_adjoint
      · rw [prefixAct_both e e', prefixAct_both (by omega) (by omega)]
        exact IsModule.adjoint.act_linear
  rcases Nat.lt_or_gt_of_ne h.apart.1 with g | g
  · exact (up h.symm g).inverse (K.swap_swap h.symm) (K.swap_swap h)
  · exact up h g

/-- The third move. -/
theorem exch_braid {a b c : Chord} (hbc : IsPair b c) :
    frontTwo (K.exch a b) ≫ X ◁ K.exch a c ≫ frontTwo (K.exch b c) =
      X ◁ K.exch b c ≫ frontTwo (K.exch a c) ≫ X ◁ K.exch a b := by
  simp only [exch, swap]
  rw [reassoc_of% (frontTwo_conj _ _), frontTwo_conj,
    ← reassoc_of% (K.pass_tensor (IsModule.prefix _ _) (IsModule.prefix _ _) _ _),
    ← K.pass_tensor (IsModule.prefix _ _) (IsModule.prefix _ _) _ _]
  have hn := K.pass_natural (K.swap_linear hbc.symm a.1) (K.swap_linear hbc.symm a.2)
  symm
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, MonoidalCategory.whiskerLeft_comp_assoc,
    BraidedCategory.braiding_naturality_right_assoc]
  simp only [swap] at hn
  rw [reassoc_of% hn, BraidedCategory.braiding_inv_naturality_right_assoc]
  simp [frontTwo]

end RibbonData

end HandleCalculus.FreeBP
