/-
A braided categorification with the reversed braiding.
-/
import Canon.KazhdanWenzl.BraidedCategorification
import Canon.TensorCat.Functor
import Canon.TensorCat.RSymbol

/-!
# The reversed braiding of a braided categorification

With the braiding `(β_ Y X).symm` in place of `β_ X Y` a braided categorification stays one, of
the same ring, with the same tensor category; the scalars by which the braiding of an object
with itself acts are inverted.

* `TubaWenzl.BraidedCategorification.reverse`: the new categorification.
* `TubaWenzl.BraidedCategorification.rSymbol_reverse_iff`: R-symbols that are scalars.
* `TubaWenzl.BraidedCategorification.isTensorEquivalent_reverse`: the tensor category is kept.
-/

open CategoryTheory MonoidalCategory

namespace TubaWenzl.BraidedCategorification

universe w' w v u

variable {k : Type w'} [Field k] [IsAlgClosed k] {A : Type w} [Ring A] {B : Set A}
  (𝒞 : BraidedCategorification.{w', w, v, u} k B)

/-- The braided categorification with the reversed braiding. -/
def reverse : BraidedCategorification.{w', w, v, u} k B where
  C := 𝒞.C
  category := 𝒞.category
  abelian := 𝒞.abelian
  isSemisimple := 𝒞.isSemisimple
  linear := 𝒞.linear
  monoidal := 𝒞.monoidal
  braided := reverseBraiding 𝒞.C
  isTensor := 𝒞.isTensor
  iso := 𝒞.iso

omit [IsAlgClosed k] in
/-- If the braiding of `X` with itself acts on the morphisms from `Y` as `a`, its inverse acts
as `a⁻¹`. -/
theorem comp_braiding_inv_eq {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] {X Y : C} {a : k}
    (h : ∀ f : Y ⟶ X ⊗ X, f ≫ (β_ X X).hom = a • f) (f : Y ⟶ X ⊗ X) :
    f ≫ (β_ X X).inv = a⁻¹ • f := by
  have hf : a • (f ≫ (β_ X X).inv) = f := by
    rw [← h (f ≫ (β_ X X).inv), Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_smul] at hf
    rw [← hf, Limits.zero_comp, smul_zero]
  · conv_rhs => rw [← hf]
    rw [smul_smul, inv_mul_cancel₀ ha, one_smul]

/-- An R-symbol is the scalar `a` for the reversed braiding exactly when it was `a⁻¹`. -/
theorem rSymbol_reverse_iff (X Y : 𝒞.reverse.C) (a : k) :
    TensorCat.rSymbol k X X Y = a • LinearMap.id ↔
      TensorCat.rSymbol k (@id 𝒞.C X) (@id 𝒞.C X) (@id 𝒞.C Y) = a⁻¹ • LinearMap.id := by
  constructor
  · intro h
    refine LinearMap.ext fun f => ?_
    exact comp_braiding_inv_eq (C := 𝒞.reverse.C) (X := X) (Y := Y)
      (fun g => LinearMap.congr_fun h g) f
  · intro h
    refine LinearMap.ext fun f => ?_
    have := comp_braiding_inv_eq (C := 𝒞.C) (X := X) (Y := Y) (fun g => LinearMap.congr_fun h g) f
    rwa [inv_inv] at this

/-- The reversed category is the same tensor category. -/
theorem isTensorEquivalent_reverse : TensorCat.IsTensorEquivalent k 𝒞.C 𝒞.reverse.C :=
  ⟨(𝟭 𝒞.C : 𝒞.C ⥤ 𝒞.reverse.C), (inferInstance : (𝟭 𝒞.C).Monoidal),
    ⟨(inferInstance : (𝟭 𝒞.C).Additive), (inferInstance : Functor.Linear k (𝟭 𝒞.C)),
      (inferInstance : (𝟭 𝒞.C).Faithful),
      (inferInstance : Limits.PreservesFiniteLimits (𝟭 𝒞.C)),
      (inferInstance : Limits.PreservesFiniteColimits (𝟭 𝒞.C))⟩,
    (inferInstance : (𝟭 𝒞.C).IsEquivalence)⟩

end TubaWenzl.BraidedCategorification
