/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Contract
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.CouponLines
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.CouponSlide
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Sectors

/-!
# The weight of a coupon for the vectors of its strands

The strands at a coupon are between lines around it.

## Main definitions

* `FurtherTheory.GraphHQFT.besidePort`: the lines on the sides of a strand.
* `FurtherTheory.GraphHQFT.couponValue`: the weight of a coupon for the vectors of its strands.
-/

open CategoryTheory MonoidalCategory TensorCat Function

universe w v'' v u' u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {n : Bool → ℕ} {β : Type*}

/-- The lines on the left side (`true`) and the right side of the strand at a place of a coupon,
seen towards the coupon, for the lines at its bases from left to right. -/
def besidePort (line : ∀ top, Fin (n top + 1) → β) (p : Port n) (o : Bool) : β :=
  line p.1 (bif o ^^ p.1 then p.2.castSucc else p.2.succ)

/-- **The lines around a coupon** may be numbered by the strands on their left. -/
theorem exists_line (hn : 0 < n false + n true) : ∃ line : ∀ top, Fin (n top + 1) → Port n,
    line true 0 = line false 0 ∧ line false (Fin.last _) = line true (Fin.last _) ∧
      ∀ p o, besidePort line p o = bif o then (nextSide (p, false != p.1)).1 else p := by
  let z : Port n := if h : 0 < n true then ⟨true, 0, h⟩ else ⟨false, n false - 1, by omega⟩
  refine ⟨fun top => Fin.cons z fun i => bif top then (nextSide (⟨top, i⟩, true)).1 else ⟨top, i⟩,
    rfl, ?_, ?_⟩
  · have h : ∀ {top} (hm : 0 < n top) (x : Port n) (f : Fin (n top) → Port n),
        (Fin.cons x f : Fin (n top + 1) → Port n) (Fin.last _) = f ⟨n top - 1, by omega⟩ :=
      fun {top} hm x f => congrArg (Fin.cons x f : Fin (n top + 1) → Port n)
        (show Fin.last (n top) = Fin.succ ⟨n top - 1, by omega⟩ from Fin.ext (by simp; omega))
    have h₀ : ∀ {top} (hm : n top = 0) (x : Port n) (f : Fin (n top) → Port n),
        (Fin.cons x f : Fin (n top + 1) → Port n) (Fin.last _) = x := fun {top} hm x f =>
      congrArg (Fin.cons x f : Fin (n top + 1) → Port n)
        (show Fin.last (n top) = 0 from Fin.ext (by simp [hm]))
    rcases (n false).eq_zero_or_pos with h₁ | h₁ <;> rcases (n true).eq_zero_or_pos with h₂ | h₂
    · omega
    · have h₃ : ¬ n true - 1 + 1 < n true := by omega
      refine (h₀ h₁ _ _).trans ((h h₂ _ _).trans ?_).symm
      simp [z, nextSide, h₁, h₂, h₃]
    · refine (h h₁ _ _).trans ((h₀ h₂ _ _).trans ?_).symm
      simp [z, h₂]
    · have h₃ : ¬ n true - 1 + 1 < n true := by omega
      refine (h h₁ _ _).trans ((h h₂ _ _).trans ?_).symm
      simp [nextSide, h₁, h₃]
  · rintro ⟨top, i, hi⟩ o
    cases top <;> cases o
    · rfl
    · obtain _ | i := i
      · change z = (nextSide (⟨false, 0, hi⟩, false)).1
        simp only [z, nextSide, lt_irrefl, if_false, Bool.not_false]
        split_ifs <;> rfl
      · change (⟨false, i, _⟩ : Port n) = (nextSide (⟨false, i + 1, hi⟩, false)).1
        simp [nextSide]
    · obtain _ | i := i
      · change z = ⟨true, 0, hi⟩
        exact dif_pos hi
      · change (nextSide (⟨true, i, by omega⟩, true)).1 = ⟨true, i + 1, hi⟩
        simp [nextSide, hi]
    · rfl

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'}
  [Category.{v''} D] [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D] (F : D ⥤ C)
  [F.Monoidal]

theorem asOutput_whiskerLeft (U : D) (e : Bool) {i j j' : C}
    (x : i ⟶ F.obj (signed (e != false) U) ⊗ j) (b : j ⟶ j') :
    asOutput F U e (x ≫ _ ◁ b) = asOutput F U e x ≫ b := by
  simp only [asOutput, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]

theorem asOutput_natural (U : D) (e : Bool) {i i' j j' : C} (a : i' ⟶ i)
    (x : i ⟶ F.obj (signed (e != false) U) ⊗ j) (b : j ⟶ j') :
    asOutput F U e (a ≫ x ≫ _ ◁ b) = _ ◁ a ≫ asOutput F U e x ≫ b := by
  rw [← asOutput_whiskerLeft]
  simp only [asOutput, MonoidalCategory.whiskerLeft_comp, Category.assoc]

variable [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  (line : ∀ top, Fin (n top + 1) → β) {e : Port n → Bool} {U : Port n → D}
  (f : tensorObj (fun l => signed (e ⟨false, l⟩ != false) (U ⟨false, l⟩)) ⟶
    tensorObj fun l => signed (e ⟨true, l⟩ != true) (U ⟨true, l⟩))

variable (k) in
/-- **The weight of a coupon for the vectors of its strands**, with the objects `L` on the lines. -/
def couponValue (L : β → C) (x : ∀ p, L (besidePort line p true) ⟶
    F.obj (signed (e p != false) (U p)) ⊗ L (besidePort line p false)) : k :=
  couponWeight k F f (fun l => L (line false l)) (fun l => L (line true l)) (fun l => x ⟨false, l⟩)
    fun l => asOutput F (U ⟨true, l⟩) (e ⟨true, l⟩) (x ⟨true, l⟩)

/-- The weight of a coupon is multilinear. -/
theorem exists_couponValue (L : β → C) :
    ∃ Θ : MultilinearMap k (fun p => L (besidePort line p true) ⟶
      F.obj (signed (e p != false) (U p)) ⊗ L (besidePort line p false)) k,
      ∀ x, Θ x = couponValue k F line f L x := by
  obtain ⟨Θ, hΘ⟩ := exists_multilinearMap_prod (k := k) (V := fun p => L (besidePort line p true) ⟶
    F.obj (signed (e p != false) (U p)) ⊗ L (besidePort line p false)) (fun _ => ())
    (fun _ => couponValue k F line f L) (fun _ y y' h => congrArg _ (funext fun p => h p rfl)) (by
      intro _ y p
      obtain ⟨top, i⟩ := p
      have hi : Function.Injective fun i => (⟨top, i⟩ : Port n) := fun i j h => by simpa using h
      have h : ∀ v i', update y ⟨top, i⟩ v ⟨!top, i'⟩ = y ⟨!top, i'⟩ :=
        fun v i' => update_of_ne (by simp) _ _
      cases top
      · refine (congrArg (IsLinearMap k) (funext fun v => ?_)).mpr (isLinearMap_update
          (Φ := fun x => couponWeight k F f (fun l => L (line false l)) (fun l => L (line true l)) x
            fun l => asOutput F _ _ (y ⟨true, l⟩))
          (fun _ => isLinearMap_couponWeight_left F f (fun l => L (line false l))
            (fun l => L (line true l)) _ _) hi (g := fun _ => id)
          (fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) y i)
        exact congrArg (couponWeight k F f _ _ _) (funext fun i' => congrArg _ (h v i'))
      · refine (congrArg (IsLinearMap k) (funext fun v => ?_)).mpr (isLinearMap_update
          (Φ := couponWeight k F f (fun l => L (line false l)) (fun l => L (line true l))
            fun l => y ⟨false, l⟩)
          (fun _ => isLinearMap_couponWeight_right F f (fun l => L (line false l))
            (fun l => L (line true l)) _ _) hi
          (g := fun l => asOutput F (U ⟨true, l⟩) (e ⟨true, l⟩))
          (fun _ => isLinearMap_asOutput _ _ _ _) y i)
        exact congrArg (couponWeight k F f _ _ · _) (funext fun i' => h v i'))
  exact ⟨Θ, fun x => (hΘ x).trans (Fintype.prod_unique _)⟩

variable (h₀ : line true 0 = line false 0) (h₁ : line false (Fin.last _) = line true (Fin.last _))

include h₀ h₁ in
/-- **Morphisms on the lines around a coupon** pass from one side to the other. -/
theorem couponValue_dinatural (hn : 0 < n false + n true) {L L' : β → C} (a : ∀ b, L' b ⟶ L b)
    (c : ∀ b, L b ⟶ L' b) (x : ∀ p, L (besidePort line p true) ⟶
      F.obj (signed (e p != false) (U p)) ⊗ L (besidePort line p false)) :
    couponValue k F line f L' (fun p => a _ ≫ x p ≫ _ ◁ c _) =
      couponValue k F line f L fun p => x p ≫ _ ◁ (c _ ≫ a _) := by
  have h : ∀ {b b' : β} (h : b = b'),
      a b ≫ eqToHom (congrArg L h) = eqToHom (congrArg L' h) ≫ a b' := by
    rintro b _ rfl
    simp
  have key := couponWeight_dinatural (k := k) F f (fun l => a (line false l))
    (fun l => a (line true l)) (fun l => x ⟨false, l⟩ ≫ _ ◁ c _)
    (fun l => asOutput F _ _ (x ⟨true, l⟩) ≫ c _) hn (h h₀) (h h₁)
  refine Eq.trans ?_ (key.trans ?_)
  · exact congrArg (couponWeight k F f _ _ _) (funext fun l => asOutput_natural F _ _ _ _ _)
  · refine congrArg₂ (couponWeight k F f _ _) (funext fun l => ?_) (funext fun l => ?_)
    · exact (Category.assoc _ _ _).trans (congrArg _ (MonoidalCategory.whiskerLeft_comp _ _ _).symm)
    · exact (Category.assoc _ _ _).trans (asOutput_whiskerLeft F _ _ _ _).symm

end FurtherTheory.GraphHQFT

end
