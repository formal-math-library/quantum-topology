/-
Constant terms of morphisms of the braided category given by an associator.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Twisted

/-!
# Constant terms in the braided category of an infinitesimal braiding

The constant terms of the constraints of the braided category given by a Drinfeld associator are the
constraints of the given symmetric monoidal category.  The double braiding is `1 + ħ t` to first
order.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.Twisted.constantTerm`: the functor of constant terms.

## Main results

* `FurtherTheorems.EtingofKazhdan.Twisted.exists_braiding_braiding`: the double braiding to first
  order.
-/

noncomputable section

universe v u w

open CategoryTheory MonoidalCategory PowerSeries
open scoped Polynomial

namespace FurtherTheorems.EtingofKazhdan

open InfBraided

namespace Series

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The coefficient of a composite in degree one. -/
theorem coeff_comp_one {X Y Z : Series C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).coeff 1 = f.coeff 0 ≫ g.coeff 1 + f.coeff 1 ≫ g.coeff 0 := by
  rw [coeff_comp, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]

variable [MonoidalCategory C] [SymmetricCategory C] [InfBraided C] {k : Type w} [CommRing k]
  [Algebra ℚ k] [Linear k C] (Φ : LieBialgebra.UnitAssociator k)

/-- The constant term of the associativity constraint. -/
theorem coeff_twistedAssociator_hom (X Y Z : Series C) :
    (twistedAssociator Φ X Y Z).hom.coeff 0 = (α_ X.obj Y.obj Z.obj).hom := by
  rw [twistedAssociator_hom, coeff_comp_zero, coeff_ofPowerSeries, Φ.2.coeff_zero_eval]
  exact (Category.comp_id _).trans (coeff_const_zero _)

/-- The constant term of the inverse associativity constraint. -/
theorem coeff_twistedAssociator_inv (X Y Z : Series C) :
    (twistedAssociator Φ X Y Z).inv.coeff 0 = (α_ X.obj Y.obj Z.obj).inv := by
  rw [twistedAssociator_inv, coeff_comp_zero, coeff_ofPowerSeries, Φ.2.coeff_zero_eval]
  exact (Category.id_comp _).trans (coeff_const_zero _)

variable [MonoidalPreadditive C]

/-- The coefficients of the braiding. -/
theorem coeff_twistedBraiding (X Y : Series C) (n : ℕ) : (twistedBraiding k X Y).hom.coeff n =
    (coeff n (halfExp k (t X.obj Y.obj : End (X.obj ⊗ Y.obj))) : End (X.obj ⊗ Y.obj)) ≫
      (β_ X.obj Y.obj).hom :=
  coeff_comp_const _ _ n

/-- The constant term of the braiding. -/
theorem coeff_twistedBraiding_zero (X Y : Series C) :
    (twistedBraiding k X Y).hom.coeff 0 = (β_ X.obj Y.obj).hom := by
  rw [coeff_twistedBraiding, coeff_halfExp]
  simp

/-- The coefficient of the braiding in degree one. -/
theorem coeff_twistedBraiding_one (X Y : Series C) : (twistedBraiding k X Y).hom.coeff 1 =
    algebraMap ℚ k 2⁻¹ • (t X.obj Y.obj ≫ (β_ X.obj Y.obj).hom) := by
  rw [coeff_twistedBraiding, coeff_halfExp, pow_one, pow_one, Nat.factorial_one, Nat.cast_one,
    mul_one]
  exact Linear.smul_comp _ _ _ _ _ _

/-- The double braiding is `1 + ħ t` to first order. -/
theorem exists_twistedBraiding_twistedBraiding (X Y : Series C) : ∃ p : X ⊗ Y ⟶ X ⊗ Y,
    (twistedBraiding k X Y).hom ≫ (twistedBraiding k Y X).hom = 𝟙 _ + (Polynomial.X : k[X]) • p ∧
      p.coeff 0 = t X.obj Y.obj := by
  let b := (twistedBraiding k X Y).hom ≫ (twistedBraiding k Y X).hom
  obtain ⟨p, hp⟩ : ∃ p : X ⊗ Y ⟶ X ⊗ Y, ∀ n, p.coeff n = b.coeff (n + 1) := ⟨⟨_⟩, fun _ => rfl⟩
  refine ⟨p, ?_, ?_⟩
  · ext n
    rw [coeff_add, X_smul]
    cases n with
    | zero =>
      rw [coeff_shift_zero, add_zero, coeff_comp_zero, coeff_id_zero, coeff_twistedBraiding_zero,
        coeff_twistedBraiding_zero]
      exact SymmetricCategory.symmetry _ _
    | succ n =>
      rw [coeff_shift_succ, hp]
      exact ((congrArg (· + _) (coeff_const_succ (𝟙 (X ⊗ Y).obj) n)).trans (zero_add _)).symm
  · rw [hp, coeff_comp_one, coeff_twistedBraiding_zero, coeff_twistedBraiding_zero,
      coeff_twistedBraiding_one, coeff_twistedBraiding_one, Linear.comp_smul, Linear.smul_comp,
      ← t_braiding_assoc, Category.assoc, SymmetricCategory.symmetry, Category.comp_id, ← add_smul,
      ← map_add, ← two_mul, mul_inv_cancel₀ two_ne_zero, map_one, one_smul]

end Series

namespace Twisted

variable {C : Type u} {k : Type w} [CommRing k] [Algebra ℚ k] (Φ : LieBialgebra.UnitAssociator k)

/-- An object of `C`, as an object of the braided category given by an associator. -/
def of (X : C) : Twisted C Φ :=
  (⟨X⟩ : Series C)

variable [Category.{v} C] [Preadditive C]

variable (C) in
/-- The functor of constant terms. -/
def constantTerm : Twisted C Φ ⥤ C :=
  Series.constantTerm C

/-- The object that belongs to an object of `C`. -/
@[simp]
theorem constantTerm_obj_of (X : C) : (constantTerm C Φ).obj (of Φ X) = X :=
  rfl

variable {Φ} [MonoidalCategory C] [SymmetricCategory C] [InfBraided C] [Linear k C]
  {X Y Z X' Y' : Twisted C Φ}

/-- The functor of constant terms preserves tensor products of objects. -/
@[simp]
theorem constantTerm_obj_tensor (X Y : Twisted C Φ) : (constantTerm C Φ).obj (X ⊗ Y) =
    (constantTerm C Φ).obj X ⊗ (constantTerm C Φ).obj Y :=
  rfl

/-- The constant term of a morphism, whiskered on the left. -/
@[simp]
theorem constantTerm_whiskerLeft (X : Twisted C Φ) (f : Y ⟶ Z) :
    (constantTerm C Φ).map (X ◁ f) = (constantTerm C Φ).obj X ◁ (constantTerm C Φ).map f :=
  rfl

/-- The constant term of a morphism, whiskered on the right. -/
@[simp]
theorem constantTerm_whiskerRight (f : Y ⟶ Z) (X : Twisted C Φ) :
    (constantTerm C Φ).map (f ▷ X) = (constantTerm C Φ).map f ▷ (constantTerm C Φ).obj X :=
  rfl

/-- The constant term of the associativity constraint. -/
@[simp]
theorem constantTerm_associator_hom (X Y Z : Twisted C Φ) : (constantTerm C Φ).map (α_ X Y Z).hom =
    (α_ ((constantTerm C Φ).obj X) ((constantTerm C Φ).obj Y) ((constantTerm C Φ).obj Z)).hom :=
  Series.coeff_twistedAssociator_hom Φ X Y Z

/-- The constant term of the inverse associativity constraint. -/
@[simp]
theorem constantTerm_associator_inv (X Y Z : Twisted C Φ) : (constantTerm C Φ).map (α_ X Y Z).inv =
    (α_ ((constantTerm C Φ).obj X) ((constantTerm C Φ).obj Y) ((constantTerm C Φ).obj Z)).inv :=
  Series.coeff_twistedAssociator_inv Φ X Y Z

/-- The constant term of the left unitor. -/
@[simp]
theorem constantTerm_leftUnitor_hom (X : Twisted C Φ) :
    (constantTerm C Φ).map (λ_ X).hom = (λ_ ((constantTerm C Φ).obj X)).hom :=
  Series.coeff_const_zero _

/-- The constant term of the right unitor. -/
@[simp]
theorem constantTerm_rightUnitor_hom (X : Twisted C Φ) :
    (constantTerm C Φ).map (ρ_ X).hom = (ρ_ ((constantTerm C Φ).obj X)).hom :=
  Series.coeff_const_zero _

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The constant term of a tensor product of morphisms. -/
@[simp]
theorem constantTerm_tensorHom (f : X ⟶ Y) (g : X' ⟶ Y') : (constantTerm C Φ).map (f ⊗ₘ g) =
    (constantTerm C Φ).map f ⊗ₘ (constantTerm C Φ).map g := by
  rw [tensorHom_def, tensorHom_def, Functor.map_comp]
  rfl

/-- The constant term of the braiding. -/
@[simp]
theorem constantTerm_braiding (X Y : Twisted C Φ) : (constantTerm C Φ).map (β_ X Y).hom =
    (β_ ((constantTerm C Φ).obj X) ((constantTerm C Φ).obj Y)).hom :=
  Series.coeff_twistedBraiding_zero X Y

/-- The constant term of the exchange of the two middle factors. -/
@[simp]
theorem constantTerm_tensorμ (X Y Z W : Twisted C Φ) : (constantTerm C Φ).map (tensorμ X Y Z W) =
    tensorμ ((constantTerm C Φ).obj X) ((constantTerm C Φ).obj Y) ((constantTerm C Φ).obj Z)
      ((constantTerm C Φ).obj W) := by
  simp [tensorμ]

/-- The double braiding is `1 + ħ t` to first order. -/
theorem exists_braiding_braiding (X Y : Twisted C Φ) : ∃ p : X ⊗ Y ⟶ X ⊗ Y,
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ + (Polynomial.X : k[X]) • p ∧
      (constantTerm C Φ).map p = t ((constantTerm C Φ).obj X) ((constantTerm C Φ).obj Y) :=
  Series.exists_twistedBraiding_twistedBraiding X Y

end Twisted

end FurtherTheorems.EtingofKazhdan

end
