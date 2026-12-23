/-
The functor that sends every element of a commutative monoid to the unit.
-/
import Canon.Lemmas.HigherCat.GammaOfFun
import Canon.Lemmas.HigherCat.HoCatMonoid
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Data.Int.Order.Units

/-!
# The constant functor from a commutative monoid to the unit

A commutative monoid is a symmetric monoidal Segal space with only identity morphisms. Comparisons
of tensor products for the functor that sends each of its elements to the unit are families of
automorphisms of the unit.

## Main definitions

* `FurtherNotions.unitFunctor M C`: the functor that sends each element of `M` to the unit of `C`.
* `FurtherNotions.cocycleIso b`: the comparison with values `b`.

## Main results

* `FurtherNotions.gammaPush_triple`: the push-forwards of a triple.
* `FurtherNotions.associator_leftUnitor_iff`: the associativity of a family of endomorphisms.
-/

universe w v u

open CategoryTheory MonoidalCategory HigherCat

namespace FurtherNotions

section Unit

variable {C : Type v} [Category.{w} C] [MonoidalCategory C]

/-- An endomorphism of the unit leaves the unit constraint. -/
theorem whiskerRight_leftUnitor (f : 𝟙_ C ⟶ 𝟙_ C) :
    f ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ f := by
  rw [unitors_equal, rightUnitor_naturality]

/-- Endomorphisms of the unit in the associativity of a tensor structure. -/
theorem associator_leftUnitor_iff (f g f' g' : 𝟙_ C ⟶ 𝟙_ C) :
    (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫ 𝟙_ C ◁ ((λ_ (𝟙_ C)).hom ≫ f) ≫ (λ_ (𝟙_ C)).hom ≫ g =
        ((λ_ (𝟙_ C)).hom ≫ f') ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom ≫ g' ↔ f ≫ g = f' ≫ g' := by
  have h₁ : (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫ 𝟙_ C ◁ ((λ_ (𝟙_ C)).hom ≫ f) ≫
      (λ_ (𝟙_ C)).hom ≫ g = (λ_ (𝟙_ C)).hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom ≫ f ≫ g := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, triangle_assoc, ← unitors_equal,
      leftUnitor_naturality_assoc]
  have h₂ : ((λ_ (𝟙_ C)).hom ≫ f') ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom ≫ g' =
      (λ_ (𝟙_ C)).hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom ≫ f' ≫ g' := by
    rw [comp_whiskerRight, Category.assoc, ← Category.assoc (f' ▷ 𝟙_ C), whiskerRight_leftUnitor,
      Category.assoc]
  rw [h₁, h₂, cancel_epi, cancel_epi]

end Unit

variable {M : Type u} [AddCommMonoid M]

/-- The push-forwards of a triple along the morphisms to `⟨2⟩` that the associativity uses. -/
theorem gammaPush_triple (t : Fin 3 → M) :
    (gammaPush (SegalGamma.ofFun (m' := 2) ![0, 1, 2]).hom.toFun t = ![t 1, t 2] ∧
      gammaPush (SegalGamma.ofFun (m' := 2) ![1, 2, 2]).hom.toFun t = ![t 0, t 1 + t 2]) ∧
    gammaPush (SegalGamma.ofFun (m' := 2) ![1, 2, 0]).hom.toFun t = ![t 0, t 1] ∧
      gammaPush (SegalGamma.ofFun (m' := 2) ![1, 1, 2]).hom.toFun t = ![t 0 + t 1, t 2] := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> funext j <;> fin_cases j <;>
    simp [gammaPush, Fin.sum_univ_three, SegalGamma.ofFun]

/-- The push-forwards of a pair along the exchange, and of an element into the second place. -/
theorem gammaPush_exchange (t : Fin 2 → M) (s : Fin 1 → M) :
    gammaPush (SegalGamma.ofFun (m' := 2) ![2, 1]).hom.toFun t = ![t 1, t 0] ∧
      gammaPush (SegalGamma.ofFun (m' := 2) ![2]).hom.toFun s = ![0, s 0] := by
  refine ⟨?_, ?_⟩ <;> funext j <;> fin_cases j <;>
    simp [gammaPush, Fin.sum_univ_two, SegalGamma.ofFun]

variable {C : Type v} [Category.{w} C] [MonoidalCategory C]

variable (M C) in
/-- The functor that sends each element of a commutative monoid to the unit. -/
abbrev unitFunctor : hoCat ((gammaOne M).obj (1 : ℕ)) ⥤ C :=
  (Functor.const _).obj (𝟙_ C)

/-- The tuple of elements that an object over `⟨m⟩` is. -/
abbrev entries {m : ℕ} (T : hoCat ((gammaOne M).obj m)) : Fin m → M :=
  T.as

/-- The comparison with values `b`. -/
noncomputable def cocycleIso (b : M → M → (𝟙_ C ≅ 𝟙_ C)) :
    (hoCat.map ((gammaOne M).map (SegalGamma.segalMorphism 2 0)) ⋙ unitFunctor M C).prod'
      (hoCat.map ((gammaOne M).map (SegalGamma.segalMorphism 2 1)) ⋙ unitFunctor M C) ⋙
        tensor C ≅
    hoCat.map ((gammaOne M).map (SegalGamma.ofFun ![1, 1])) ⋙ unitFunctor M C :=
  NatIso.ofComponents (fun T => λ_ (𝟙_ C) ≪≫ b (entries T 0) (entries T 1)) fun {T T'} f => by
    obtain ⟨rfl, -⟩ := hoCat.exists_eq_eqToHom_of_discrete (Fin 2 → M) f
    simp

/-- The comparison at a pair. -/
theorem cocycleIso_hom_app (b : M → M → (𝟙_ C ≅ 𝟙_ C)) (T : hoCat ((gammaOne M).obj (2 : ℕ)))
    {x y : M} (h : entries T = ![x, y]) :
    (cocycleIso b).hom.app T = (λ_ (𝟙_ C)).hom ≫ (b x y).hom := by
  obtain ⟨t⟩ := T
  obtain rfl : t = ![x, y] := h
  rfl

section Sign

variable [Preadditive C]

/-- Signs are multiplied. -/
theorem sign_smul_comp (u v : ℤˣ) :
    ((u : ℤ) • 𝟙 (𝟙_ C)) ≫ ((v : ℤ) • 𝟙 (𝟙_ C)) = ((u * v : ℤˣ) : ℤ) • 𝟙 (𝟙_ C) := by
  rw [Preadditive.zsmul_comp, Category.id_comp, smul_smul, Units.val_mul]

/-- A sign as an automorphism of the unit. -/
def signIso (u : ℤˣ) : 𝟙_ C ≅ 𝟙_ C where
  hom := (u : ℤ) • 𝟙 _
  inv := (u : ℤ) • 𝟙 _
  hom_inv_id := by rw [sign_smul_comp, Int.units_mul_self, Units.val_one, one_smul]
  inv_hom_id := by rw [sign_smul_comp, Int.units_mul_self, Units.val_one, one_smul]

/-- The automorphism of a product of signs. -/
theorem signIso_comp (u v : ℤˣ) :
    (signIso u : 𝟙_ C ≅ 𝟙_ C).hom ≫ (signIso v).hom = (signIso (u * v)).hom :=
  sign_smul_comp u v

end Sign

end FurtherNotions
