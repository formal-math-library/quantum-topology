/-
Power series of endomorphisms of an object as formal series of morphisms.
-/
import Canon.Lemmas.DrinfeldCategory.AssociatorEval
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Series
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Power series of endomorphisms

A power series with coefficients in the algebra of endomorphisms of an object is an endomorphism in
the category of formal series.  This file treats the values `Φ(ħ a, ħ b)` of a series in two
variables and the exponential series `exp(ħ a / 2)`: they are intertwined by every series whose
coefficients intertwine the endomorphisms, and linear functors preserve them.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.Series.ofPowerSeries`: a power series as an endomorphism.
* `FurtherTheorems.EtingofKazhdan.endAlgHom`: the action of a linear functor on endomorphisms.

## Main results

* `FurtherTheorems.EtingofKazhdan.Series.eval_comp`, `FurtherTheorems.EtingofKazhdan.Series.halfExp_comp`.
-/

noncomputable section

universe v u v' u'

open CategoryTheory MonoidalCategory Finset PowerSeries Associator

namespace FurtherTheorems.EtingofKazhdan

variable {C : Type u} [Category.{v} C] [Preadditive C] {k : Type*} [CommRing k] [Linear k C]

/-- A morphism that intertwines two pairs of endomorphisms intertwines their noncommutative
polynomials. -/
theorem lift_pair_comp {V W : C} {a b : End V} {a' b' : End W} {f : V ⟶ W}
    (ha : a ≫ f = f ≫ a') (hb : b ≫ f = f ≫ b') (x : FreeAlgebra k (Fin 2)) :
    FreeAlgebra.lift k ![a, b] x ≫ f = f ≫ FreeAlgebra.lift k ![a', b'] x := by
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one]
    change (r • 𝟙 V) ≫ f = f ≫ (r • 𝟙 W)
    simp
  | grade1 i => fin_cases i <;> simpa
  | mul x y hx hy =>
    rw [map_mul, map_mul, End.mul_def, End.mul_def, Category.assoc, hx, reassoc_of% hy]
  | add x y hx hy =>
    rw [map_add, map_add]
    exact (Preadditive.add_comp _ _ _ _ _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans (Preadditive.comp_add _ _ _ _ _ _).symm)

variable (k) in
/-- A linear functor on the endomorphisms of an object, as a homomorphism of algebras. -/
def endAlgHom {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] (F : C ⥤ D) [F.Additive]
    [F.Linear k] (V : C) : End V →ₐ[k] End (F.obj V) :=
  AlgHom.ofLinearMap (F.mapLinearMap k) (F.map_id V) fun f g => F.map_comp g f

namespace Series

variable {X Y : Series C}

/-- A power series of endomorphisms of an object. -/
def ofPowerSeries (p : PowerSeries (End X.obj)) : X ⟶ X :=
  ⟨fun n => (coeff n p : End X.obj)⟩

/-- The coefficients of a power series of endomorphisms. -/
theorem coeff_ofPowerSeries (p : PowerSeries (End X.obj)) (n : ℕ) :
    (ofPowerSeries p).coeff n = (coeff n p : End X.obj) :=
  rfl

/-- The product of two power series of endomorphisms is their composite. -/
theorem ofPowerSeries_mul (p q : PowerSeries (End X.obj)) :
    (ofPowerSeries (p * q) : X ⟶ X) = ofPowerSeries q ≫ ofPowerSeries p := by
  ext n
  rw [coeff_ofPowerSeries, coeff_mul, coeff_comp, ← Nat.sum_antidiagonal_swap]
  rfl

/-- The power series `1` is the identity. -/
theorem ofPowerSeries_one : (ofPowerSeries (1 : PowerSeries (End X.obj)) : X ⟶ X) = 𝟙 X := by
  ext n
  rw [coeff_ofPowerSeries, coeff_one]
  cases n with
  | zero => simp
  | succ n => exact (if_neg n.succ_ne_zero).trans (coeff_const_succ (𝟙 X.obj) n).symm

/-- A series whose coefficients intertwine the coefficients of two power series intertwines them. -/
theorem ofPowerSeries_comp {f : X ⟶ Y} {p : PowerSeries (End X.obj)} {q : PowerSeries (End Y.obj)}
    (h : ∀ m n, (coeff m p : End X.obj) ≫ f.coeff n = f.coeff n ≫ (coeff m q : End Y.obj)) :
    ofPowerSeries p ≫ f = f ≫ ofPowerSeries q := by
  ext n
  rw [coeff_comp, coeff_comp, ← Nat.sum_antidiagonal_swap]
  exact sum_congr rfl fun x _ => h x.2 x.1

section Eval

variable {a b : End X.obj} {a' b' : End Y.obj}

/-- A series whose coefficients intertwine two pairs of endomorphisms intertwines the values of a
series in two variables on them. -/
theorem eval_comp {f : X ⟶ Y} (ha : ∀ n, a ≫ f.coeff n = f.coeff n ≫ a')
    (hb : ∀ n, b ≫ f.coeff n = f.coeff n ≫ b')
    (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) :
    ofPowerSeries (eval Φ a b) ≫ f = f ≫ ofPowerSeries (eval Φ a' b') :=
  ofPowerSeries_comp fun m n => by
    rw [coeff_eval, coeff_eval]
    exact lift_pair_comp (ha n) (hb n) _

/-- A morphism that intertwines two pairs of endomorphisms intertwines the values of a series in
two variables on them. -/
theorem eval_comp_const {f : X.obj ⟶ Y.obj} (ha : a ≫ f = f ≫ a') (hb : b ≫ f = f ≫ b')
    (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) :
    ofPowerSeries (eval Φ a b) ≫ (const f : X ⟶ Y) = const f ≫ ofPowerSeries (eval Φ a' b') :=
  eval_comp (fun n => by cases n <;> simp [ha]) (fun n => by cases n <;> simp [hb]) Φ

variable [Algebra ℚ k]

variable (k) in
/-- A series whose coefficients intertwine two endomorphisms intertwines their exponential
series. -/
theorem halfExp_comp {f : X ⟶ Y} (ha : ∀ n, a ≫ f.coeff n = f.coeff n ≫ a') :
    ofPowerSeries (halfExp k a) ≫ f = f ≫ ofPowerSeries (halfExp k a') :=
  ofPowerSeries_comp fun m n => by
    have h : ∀ m : ℕ, (a ^ m : End X.obj) ≫ f.coeff n = f.coeff n ≫ (a' ^ m : End Y.obj) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, pow_succ, End.mul_def, End.mul_def, Category.assoc, ih, reassoc_of% ha]
    rw [coeff_halfExp, coeff_halfExp]
    exact (Linear.smul_comp _ _ _ _ _ _).trans
      ((congrArg _ (h m)).trans (Linear.comp_smul _ _ _ _ _ _).symm)

variable (k) in
/-- A morphism that intertwines two endomorphisms intertwines their exponential series. -/
theorem halfExp_comp_const {f : X.obj ⟶ Y.obj} (ha : a ≫ f = f ≫ a') :
    ofPowerSeries (halfExp k a) ≫ (const f : X ⟶ Y) = const f ≫ ofPowerSeries (halfExp k a') :=
  halfExp_comp k fun n => by cases n <;> simp [ha]

end Eval

section Tensor

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The value of a series in two variables, whiskered on the right. -/
theorem eval_whiskerRight (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2)))
    (a b : End X.obj) (Z : Series C) :
    (ofPowerSeries (eval Φ a b) : X ⟶ X) ▷ Z = ofPowerSeries
      (eval Φ (a ▷ Z.obj : End (X.obj ⊗ Z.obj)) (b ▷ Z.obj : End (X.obj ⊗ Z.obj))) :=
  congrArg ofPowerSeries (map_eval (endAlgHom k (tensorRight Z.obj) X.obj) Φ a b)

/-- The value of a series in two variables, whiskered on the left. -/
theorem whiskerLeft_eval (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2)))
    (a b : End X.obj) (Z : Series C) :
    Z ◁ (ofPowerSeries (eval Φ a b) : X ⟶ X) = ofPowerSeries
      (eval Φ (Z.obj ◁ a : End (Z.obj ⊗ X.obj)) (Z.obj ◁ b : End (Z.obj ⊗ X.obj))) :=
  congrArg ofPowerSeries (map_eval (endAlgHom k (tensorLeft Z.obj) X.obj) Φ a b)

variable [Algebra ℚ k]

variable (k) in
/-- The exponential series of an endomorphism, whiskered on the right. -/
theorem halfExp_whiskerRight (a : End X.obj) (Z : Series C) :
    (ofPowerSeries (halfExp k a) : X ⟶ X) ▷ Z =
      ofPowerSeries (halfExp k (a ▷ Z.obj : End (X.obj ⊗ Z.obj))) :=
  congrArg ofPowerSeries (map_halfExp k (endAlgHom k (tensorRight Z.obj) X.obj) a)

variable (k) in
/-- The exponential series of an endomorphism, whiskered on the left. -/
theorem whiskerLeft_halfExp (a : End X.obj) (Z : Series C) :
    Z ◁ (ofPowerSeries (halfExp k a) : X ⟶ X) =
      ofPowerSeries (halfExp k (Z.obj ◁ a : End (Z.obj ⊗ X.obj))) :=
  congrArg ofPowerSeries (map_halfExp k (endAlgHom k (tensorLeft Z.obj) X.obj) a)

end Tensor

end Series

end FurtherTheorems.EtingofKazhdan

end
