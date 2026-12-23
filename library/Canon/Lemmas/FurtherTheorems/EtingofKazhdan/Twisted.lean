/-
The braided category of formal series given by an infinitesimal braiding and an associator.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.InfBraided
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.SeriesEval
import Canon.Lemmas.Quantization.DrinfeldYetter.Category

/-!
# The braided category of an infinitesimal braiding

Let `C` be a linear symmetric monoidal category over a commutative `ℚ`-algebra, with an
infinitesimal braiding `t`, and let `Φ` be a Drinfeld associator with parameter `1`.  The objects of
`C` and the formal series of its morphisms form a braided category: the associativity constraint is
the reassociation followed by `Φ(ħ t₁₂, ħ t₂₃)`, and the braiding is `exp(ħ t / 2)` followed by the
symmetry.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.Twisted`: the braided category.
* `FurtherTheorems.EtingofKazhdan.Series.twistedAssociator`,
  `FurtherTheorems.EtingofKazhdan.Series.twistedBraiding`: its constraints.
-/

noncomputable section

universe v u w

open CategoryTheory MonoidalCategory PowerSeries Associator

namespace FurtherTheorems.EtingofKazhdan

namespace InfBraidRel

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The sum of three endomorphisms that satisfy the infinitesimal braid relations commutes with the
first one. -/
theorem commute {V : C} {a b c : End V} (h : InfBraidRel a b c) : Commute (a + b + c) a := by
  have h' : Commute a (b + c) := h.left.symm
  rw [add_assoc]
  exact (Commute.refl a).add_left h'.symm

/-- The hexagon equation of the values of a Drinfeld associator on three endomorphisms that satisfy
the infinitesimal braid relations. -/
theorem eval_hexagon {k : Type w} [CommRing k] [Algebra ℚ k] [Linear k C]
    (Φ : LieBialgebra.UnitAssociator k) {V : Series C} {a b c : End V.obj}
    (h : InfBraidRel a b c) :
    (Series.ofPowerSeries (eval Φ.1 a b) : V ⟶ V) ≫ Series.ofPowerSeries (halfExp k (a + c)) ≫
        Series.ofPowerSeries (eval Φ.1 b c) =
      Series.ofPowerSeries (halfExp k a) ≫ Series.ofPowerSeries (eval Φ.1 a c) ≫
        Series.ofPowerSeries (halfExp k c) := by
  have h₂ : Commute (a + b + c) b := by
    have h' : Commute (b + c + a) b := h.rotate.rotate.commute
    rwa [add_comm, ← add_assoc] at h'
  have h₃ : Commute (a + b + c) c := by
    have h' : Commute (c + a + b) c := h.rotate.commute
    rwa [add_assoc, add_comm] at h'
  rw [← Series.ofPowerSeries_mul, ← Series.ofPowerSeries_mul, ← Series.ofPowerSeries_mul,
    ← Series.ofPowerSeries_mul]
  exact congrArg Series.ofPowerSeries (Φ.2.eval_hexagon a b c h.commute h₂ h₃)

end InfBraidRel

namespace Series

open InfBraided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]

/-- The tensor product of two objects of the category of formal series. -/
theorem tensorObj_obj (X Y : Series C) : (X ⊗ Y).obj = X.obj ⊗ Y.obj :=
  rfl

variable [MonoidalPreadditive C] [SymmetricCategory C]

/-- The exchange of the first two of three factors is constant in `ħ`. -/
theorem swapLeft_eq_const (X Y Z : Series C) :
    swapLeft X Y Z = const (swapLeft X.obj Y.obj Z.obj) := by
  have h : (β_ X Y).hom ▷ Z = const ((β_ X.obj Y.obj).hom ▷ Z.obj) := const_whiskerRight _ _
  rw [swapLeft, h]
  exact (congrArg (_ ≫ ·) (const_comp_const _ _)).trans (const_comp_const _ _)

variable [InfBraided C] {k : Type w} [CommRing k] [Algebra ℚ k] [Linear k C]

/-- The associativity constraint given by a Drinfeld associator. -/
@[simps]
def twistedAssociator (Φ : LieBialgebra.UnitAssociator k) (X Y Z : Series C) :
    (X ⊗ Y) ⊗ Z ≅ X ⊗ Y ⊗ Z where
  hom := (α_ X Y Z).hom ≫ ofPowerSeries (X := X ⊗ Y ⊗ Z)
    (eval Φ.1 (t₁₂ X.obj Y.obj Z.obj : End _) (X.obj ◁ t Y.obj Z.obj : End _))
  inv := ofPowerSeries (X := X ⊗ Y ⊗ Z)
    (eval Φ.1 (X.obj ◁ t Y.obj Z.obj : End _) (t₁₂ X.obj Y.obj Z.obj : End _)) ≫ (α_ X Y Z).inv
  hom_inv_id := by
    rw [Category.assoc, ← Category.assoc (ofPowerSeries _), ← ofPowerSeries_mul,
      Φ.2.eval_swap_mul, ofPowerSeries_one, Category.id_comp, Iso.hom_inv_id]
  inv_hom_id := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← ofPowerSeries_mul, Φ.2.eval_swap_mul,
      ofPowerSeries_one]

variable (k) in
/-- The braiding given by the exponential of half the infinitesimal braiding. -/
@[simps]
def twistedBraiding (X Y : Series C) : X ⊗ Y ≅ Y ⊗ X where
  hom := ofPowerSeries (X := X ⊗ Y) (halfExp k (t X.obj Y.obj : End _)) ≫ (β_ X Y).hom
  inv := (β_ X Y).inv ≫ ofPowerSeries (X := X ⊗ Y) (halfExp k (-t X.obj Y.obj : End _))
  hom_inv_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← ofPowerSeries_mul, halfExp_neg_mul,
      ofPowerSeries_one]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (ofPowerSeries _), ← ofPowerSeries_mul, halfExp_mul_neg,
      ofPowerSeries_one, Category.id_comp, Iso.inv_hom_id]

variable {Φ : LieBialgebra.UnitAssociator k}

/-- The associativity constraint is natural. -/
theorem twistedAssociator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Series C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (f₃ : X₃ ⟶ Y₃) : ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (twistedAssociator Φ Y₁ Y₂ Y₃).hom =
      (twistedAssociator Φ X₁ X₂ X₃).hom ≫ (f₁ ⊗ₘ f₂ ⊗ₘ f₃) := by
  have h₁ := eval_comp (X := X₁ ⊗ X₂ ⊗ X₃) (f := f₁ ▷ (X₂ ⊗ X₃))
    (fun n => (whiskerRight_t₁₂ (f₁.coeff n) X₂.obj X₃.obj).symm)
    (fun n => whisker_exchange (f₁.coeff n) (t X₂.obj X₃.obj)) Φ.1
  have h₂ := eval_comp (X := Y₁ ⊗ X₂ ⊗ X₃) (f := Y₁ ◁ f₂ ▷ X₃)
    (fun n => (whiskerLeft_whiskerRight_t₁₂ Y₁.obj (f₂.coeff n) X₃.obj).symm)
    (fun n => by
      rw [coeff_whiskerLeft, coeff_whiskerRight, ← MonoidalCategory.whiskerLeft_comp,
        ← whiskerRight_t, MonoidalCategory.whiskerLeft_comp]) Φ.1
  have h₃ := eval_comp (X := Y₁ ⊗ Y₂ ⊗ X₃) (f := Y₁ ◁ Y₂ ◁ f₃)
    (fun n => (whiskerLeft_whiskerLeft_t₁₂ Y₁.obj Y₂.obj (f₃.coeff n)).symm)
    (fun n => by
      rw [coeff_whiskerLeft, coeff_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp,
        ← whiskerLeft_t, MonoidalCategory.whiskerLeft_comp]) Φ.1
  rw [twistedAssociator_hom, twistedAssociator_hom, associator_naturality_assoc, Category.assoc]
  congr 1
  simp only [tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← h₃, ← reassoc_of% h₂, ← reassoc_of% h₁]

/-- The triangle identity. -/
theorem twisted_triangle (X Y : Series C) :
    (twistedAssociator Φ X (𝟙_ _) Y).hom ≫ X ◁ (λ_ Y).hom = (ρ_ X).hom ▷ Y := by
  have h₁ : t₁₂ X.obj (𝟙_ (Series C)).obj Y.obj = 0 := by
    change t₁₂ X.obj (𝟙_ C) Y.obj = 0
    simp [t₁₂, t_unit_right]
  have h₂ : X.obj ◁ t (𝟙_ (Series C)).obj Y.obj = 0 := by
    change X.obj ◁ t (𝟙_ C) Y.obj = 0
    simp [t_unit_left]
  have h₃ : (ofPowerSeries (eval Φ.1 (0 : End (X ⊗ 𝟙_ _ ⊗ Y).obj) 0) : X ⊗ 𝟙_ _ ⊗ Y ⟶ _) =
      𝟙 _ := by
    rw [eval_zero_zero Φ.2.groupLike.component_zero, ofPowerSeries_one]
  rw [twistedAssociator_hom, h₁, h₂, ← MonoidalCategory.triangle, Category.assoc]
  exact congrArg (_ ≫ ·) ((congrArg (· ≫ _) h₃).trans (Category.id_comp _))

/-- The braiding is natural in the second factor. -/
theorem twistedBraiding_naturality_right (X : Series C) {Y Z : Series C} (f : Y ⟶ Z) :
    X ◁ f ≫ (twistedBraiding k X Z).hom = (twistedBraiding k X Y).hom ≫ f ▷ X := by
  have h := halfExp_comp k (X := X ⊗ Y) (f := X ◁ f)
    fun n => (whiskerLeft_t X.obj (f.coeff n)).symm
  rw [twistedBraiding_hom, twistedBraiding_hom, ← reassoc_of% h,
    BraidedCategory.braiding_naturality_right, Category.assoc]

/-- The braiding is natural in the first factor. -/
theorem twistedBraiding_naturality_left {X Y : Series C} (f : X ⟶ Y) (Z : Series C) :
    f ▷ Z ≫ (twistedBraiding k Y Z).hom = (twistedBraiding k X Z).hom ≫ Z ◁ f := by
  have h := halfExp_comp k (X := X ⊗ Z) (f := f ▷ Z)
    fun n => (whiskerRight_t (f.coeff n) Z.obj).symm
  rw [twistedBraiding_hom, twistedBraiding_hom, ← reassoc_of% h,
    BraidedCategory.braiding_naturality_left, Category.assoc]

/-- The pentagon equation of the values of a Drinfeld associator on four factors. -/
theorem eval_pentagon (W X Y Z : Series C) :
    ofPowerSeries (X := W ⊗ X ⊗ Y ⊗ Z)
          (eval Φ.1 (t₁₂ W.obj X.obj (Y.obj ⊗ Z.obj)) (W.obj ◁ t₁₂ X.obj Y.obj Z.obj)) ≫
        ofPowerSeries (X := W ⊗ X ⊗ Y ⊗ Z)
          (eval Φ.1 (t₁₂ W.obj X.obj (Y.obj ⊗ Z.obj) + s₁₃ W.obj X.obj Y.obj Z.obj)
            (W.obj ◁ t₁₃ X.obj Y.obj Z.obj + W.obj ◁ X.obj ◁ t Y.obj Z.obj)) ≫
          ofPowerSeries (X := W ⊗ X ⊗ Y ⊗ Z)
            (eval Φ.1 (W.obj ◁ t₁₂ X.obj Y.obj Z.obj) (W.obj ◁ X.obj ◁ t Y.obj Z.obj)) =
      ofPowerSeries (X := W ⊗ X ⊗ Y ⊗ Z)
          (eval Φ.1 (s₁₃ W.obj X.obj Y.obj Z.obj + W.obj ◁ t₁₂ X.obj Y.obj Z.obj)
            (W.obj ◁ X.obj ◁ t Y.obj Z.obj)) ≫
        ofPowerSeries (X := W ⊗ X ⊗ Y ⊗ Z)
          (eval Φ.1 (t₁₂ W.obj X.obj (Y.obj ⊗ Z.obj)) (W.obj ◁ t X.obj (Y.obj ⊗ Z.obj))) := by
  rw [← ofPowerSeries_mul, ← ofPowerSeries_mul, ← ofPowerSeries_mul, t_tensor_right,
    MonoidalPreadditive.whiskerLeft_add]
  exact congrArg ofPowerSeries (Φ.2.eval_pentagon (strands W.obj X.obj Y.obj Z.obj)
    (strands_symm _ _ _ _) (strands_comm_add _ _ _ _) (strands_comm _ _ _ _))

variable [MonoidalLinear k C]

/-- The pentagon identity. -/
theorem twisted_pentagon (W X Y Z : Series C) :
    (twistedAssociator Φ W X Y).hom ▷ Z ≫ (twistedAssociator Φ W (X ⊗ Y) Z).hom ≫
        W ◁ (twistedAssociator Φ X Y Z).hom =
      (twistedAssociator Φ (W ⊗ X) Y Z).hom ≫ (twistedAssociator Φ W X (Y ⊗ Z)).hom := by
  have e₂ : W ◁ (α_ X Y Z).hom = const (W.obj ◁ (α_ X.obj Y.obj Z.obj).hom) :=
    whiskerLeft_const _ _
  have e₁ : (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom =
      const (assoc₃ W.obj X.obj Y.obj Z.obj) := by
    rw [e₂]
    exact const_comp_const _ _
  have h₁ := eval_comp_const (X := (W ⊗ X ⊗ Y) ⊗ Z) (Y := W ⊗ X ⊗ Y ⊗ Z)
    (t₁₂_whiskerRight W.obj X.obj Y.obj Z.obj) (t₂₃_whiskerRight W.obj X.obj Y.obj Z.obj) Φ.1
  have h₂ := eval_comp_const (X := W ⊗ (X ⊗ Y) ⊗ Z) (Y := W ⊗ X ⊗ Y ⊗ Z)
    (t₁₂_tensor_middle W.obj X.obj Y.obj Z.obj) (whiskerLeft_t_tensor_left W.obj X.obj Y.obj Z.obj)
    Φ.1
  have h₃ : _ ≫ (α_ W X (Y ⊗ Z)).hom = (α_ W X (Y ⊗ Z)).hom ≫ _ :=
    eval_comp_const (X := (W ⊗ X) ⊗ Y ⊗ Z) (Y := W ⊗ X ⊗ Y ⊗ Z)
      (t₁₂_tensor_left W.obj X.obj Y.obj Z.obj)
      (associator_naturality_right W.obj X.obj (t Y.obj Z.obj)) Φ.1
  rw [← e₁] at h₁
  rw [← e₂] at h₂
  simp only [twistedAssociator_hom, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [eval_whiskerRight, whiskerLeft_eval]
  dsimp only [tensorObj_obj]
  rw [reassoc_of% h₂, reassoc_of% h₁, eval_pentagon, reassoc_of% h₃,
    MonoidalCategory.pentagon_assoc]

/-- The first hexagon identity. -/
theorem twisted_hexagon_forward (X Y Z : Series C) :
    (twistedAssociator Φ X Y Z).hom ≫ (twistedBraiding k X (Y ⊗ Z)).hom ≫
        (twistedAssociator Φ Y Z X).hom =
      (twistedBraiding k X Y).hom ▷ Z ≫ (twistedAssociator Φ Y X Z).hom ≫
        Y ◁ (twistedBraiding k X Z).hom := by
  have hex := (infBraidRel X.obj Y.obj Z.obj).swap.eval_hexagon Φ (V := X ⊗ Y ⊗ Z)
  have e : const (swapLeft X.obj Y.obj Z.obj ≫ Y.obj ◁ (β_ X.obj Z.obj).hom) =
      swapLeft X Y Z ≫ Y ◁ (β_ X Z).hom := by
    have e' : Y ◁ (β_ X Z).hom = const (Y.obj ◁ (β_ X.obj Z.obj).hom) := whiskerLeft_const _ _
    rw [swapLeft_eq_const, e']
    exact (const_comp_const _ _).symm
  have e₁ : (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom = (α_ X Y Z).hom ≫ swapLeft X Y Z := by
    simp [swapLeft]
  have h₁ : _ ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ _ :=
    halfExp_comp_const k (X := (X ⊗ Y) ⊗ Z) (Y := X ⊗ Y ⊗ Z) (a := t X.obj Y.obj ▷ Z.obj)
      (a' := t₁₂ X.obj Y.obj Z.obj) (f := (α_ X.obj Y.obj Z.obj).hom) (by simp [t₁₂])
  have h₂ := eval_comp_const (X := X ⊗ Y ⊗ Z) (Y := Y ⊗ X ⊗ Z) (t₁₂_swapLeft X.obj Y.obj Z.obj)
    (t₁₃_swapLeft X.obj Y.obj Z.obj) Φ.1
  have h₃ := halfExp_comp_const k (X := X ⊗ Y ⊗ Z) (Y := Y ⊗ X ⊗ Z)
    (t₁₃_swapLeft X.obj Y.obj Z.obj)
  have h₄ := eval_comp_const (X := X ⊗ Y ⊗ Z) (Y := Y ⊗ Z ⊗ X) (t₂₃_rotate X.obj Y.obj Z.obj)
    (t₁₃_rotate X.obj Y.obj Z.obj) Φ.1
  rw [← swapLeft_eq_const] at h₂ h₃
  rw [e, Category.assoc] at h₄
  simp only [twistedAssociator_hom, twistedBraiding_hom, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [halfExp_whiskerRight, whiskerLeft_halfExp]
  dsimp only [tensorObj_obj]
  rw [t_tensor_right, reassoc_of% e₁, reassoc_of% h₁, ← reassoc_of% h₂, ← reassoc_of% h₃,
    ← reassoc_of% hex, ← swapLeft_whiskerLeft_braiding_assoc, ← h₄]

/-- The second hexagon identity. -/
theorem twisted_hexagon_reverse (X Y Z : Series C) :
    (twistedAssociator Φ X Y Z).inv ≫ (twistedBraiding k (X ⊗ Y) Z).hom ≫
        (twistedAssociator Φ Z X Y).inv =
      X ◁ (twistedBraiding k Y Z).hom ≫ (twistedAssociator Φ X Z Y).inv ≫
        (twistedBraiding k X Z).hom ▷ Y := by
  have hex := (infBraidRel X.obj Y.obj Z.obj).rotate.eval_hexagon Φ (V := X ⊗ Y ⊗ Z)
  have e₁ : (α_ X Y Z).inv ≫ (β_ (X ⊗ Y) Z).hom =
      const ((α_ X.obj Y.obj Z.obj).inv ≫ (β_ (X.obj ⊗ Y.obj) Z.obj).hom) := const_comp_const _ _
  have e₂ : X ◁ (β_ Y Z).hom = const (X.obj ◁ (β_ Y.obj Z.obj).hom) := whiskerLeft_const _ _
  have e₃ : X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv =
      const (X.obj ◁ (β_ Y.obj Z.obj).hom ≫ (α_ X.obj Z.obj Y.obj).inv) := by
    rw [e₂]
    exact const_comp_const _ _
  have h₁ : _ ≫ (α_ X Y Z).inv = (α_ X Y Z).inv ≫ _ :=
    halfExp_comp_const k (X := X ⊗ Y ⊗ Z) (Y := (X ⊗ Y) ⊗ Z)
      (a := t₁₃ X.obj Y.obj Z.obj + X.obj ◁ t Y.obj Z.obj)
      (a' := t (X.obj ⊗ Y.obj) Z.obj) (f := (α_ X.obj Y.obj Z.obj).inv)
      (by rw [← t_tensor_left]; simp)
  have h₂ := eval_comp_const (X := X ⊗ Y ⊗ Z) (Y := Z ⊗ X ⊗ Y) (t₁₂_braiding X.obj Y.obj Z.obj)
    (t₁₃_braiding X.obj Y.obj Z.obj) Φ.1
  have h₃ := halfExp_comp_const k (X := X ⊗ Y ⊗ Z) (Y := (X ⊗ Z) ⊗ Y)
    (t₁₃_braiding_associator X.obj Y.obj Z.obj)
  have h₄ := eval_comp_const (X := X ⊗ Y ⊗ Z) (Y := X ⊗ Z ⊗ Y) (a := X.obj ◁ t Y.obj Z.obj)
    (a' := X.obj ◁ t Z.obj Y.obj) (f := X.obj ◁ (β_ Y.obj Z.obj).hom)
    (by rw [← MonoidalCategory.whiskerLeft_comp, t_braiding, MonoidalCategory.whiskerLeft_comp])
    (whiskerLeft_braiding_t₁₂ X.obj Y.obj Z.obj).symm Φ.1
  rw [← e₁, Category.assoc] at h₂
  rw [← e₃, Category.assoc] at h₃
  rw [← e₂] at h₄
  simp only [twistedAssociator_inv, twistedBraiding_hom, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [halfExp_whiskerRight, whiskerLeft_halfExp]
  dsimp only [tensorObj_obj]
  rw [← reassoc_of% h₁, ← reassoc_of% h₄, ← reassoc_of% h₂, add_comm (t₁₃ _ _ _), ← reassoc_of% h₃,
    ← BraidedCategory.hexagon_reverse, reassoc_of% hex]

end Series

/-- An object of `C`, as an object of the braided category given by a Drinfeld associator. -/
def Twisted (C : Type u) {k : Type w} [CommRing k] [Algebra ℚ k]
    (_ : LieBialgebra.UnitAssociator k) : Type u :=
  Series C

namespace Twisted

open scoped Polynomial

variable {C : Type u} [Category.{v} C] [Preadditive C] {k : Type w} [CommRing k] [Algebra ℚ k]
  {Φ : LieBialgebra.UnitAssociator k}

instance : Category (Twisted C Φ) :=
  inferInstanceAs (Category (Series C))

instance : Preadditive (Twisted C Φ) :=
  inferInstanceAs (Preadditive (Series C))

variable [Linear k C]

instance : Linear k[X] (Twisted C Φ) :=
  inferInstanceAs (Linear k[X] (Series C))

variable [MonoidalCategory C] [SymmetricCategory C] [MonoidalPreadditive C] [InfBraided C]

instance : MonoidalCategoryStruct (Twisted C Φ) where
  tensorObj := tensorObj (C := Series C)
  whiskerLeft := whiskerLeft (C := Series C)
  whiskerRight := whiskerRight (C := Series C)
  tensorHom := tensorHom (C := Series C)
  tensorUnit := 𝟙_ (Series C)
  associator := Series.twistedAssociator Φ
  leftUnitor := leftUnitor (C := Series C)
  rightUnitor := rightUnitor (C := Series C)

variable [MonoidalLinear k C]

instance : MonoidalCategory (Twisted C Φ) where
  tensorHom_def := MonoidalCategory.tensorHom_def (C := Series C)
  id_tensorHom_id := MonoidalCategory.id_tensorHom_id (C := Series C)
  tensorHom_comp_tensorHom := MonoidalCategory.tensorHom_comp_tensorHom (C := Series C)
  whiskerLeft_id := MonoidalCategory.whiskerLeft_id (C := Series C)
  id_whiskerRight := MonoidalCategory.id_whiskerRight (C := Series C)
  associator_naturality := Series.twistedAssociator_naturality
  leftUnitor_naturality := MonoidalCategory.leftUnitor_naturality (C := Series C)
  rightUnitor_naturality := MonoidalCategory.rightUnitor_naturality (C := Series C)
  pentagon := Series.twisted_pentagon
  triangle := Series.twisted_triangle

instance : MonoidalPreadditive (Twisted C Φ) where
  whiskerLeft_zero := MonoidalPreadditive.whiskerLeft_zero (C := Series C)
  zero_whiskerRight := MonoidalPreadditive.zero_whiskerRight (C := Series C)
  whiskerLeft_add := MonoidalPreadditive.whiskerLeft_add (C := Series C)
  add_whiskerRight := MonoidalPreadditive.add_whiskerRight (C := Series C)

instance : MonoidalLinear k[X] (Twisted C Φ) where
  whiskerLeft_smul := MonoidalLinear.whiskerLeft_smul (C := Series C)
  smul_whiskerRight := MonoidalLinear.smul_whiskerRight (C := Series C)

instance : BraidedCategory (Twisted C Φ) where
  braiding := Series.twistedBraiding k
  braiding_naturality_right := Series.twistedBraiding_naturality_right
  braiding_naturality_left := Series.twistedBraiding_naturality_left
  hexagon_forward := Series.twisted_hexagon_forward
  hexagon_reverse := Series.twisted_hexagon_reverse

end Twisted

end FurtherTheorems.EtingofKazhdan

end
