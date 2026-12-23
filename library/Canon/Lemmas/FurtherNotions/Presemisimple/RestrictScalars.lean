/-
Linear 2-categories whose spaces of 2-morphisms have infinite dimension.
-/
import Canon.CategoryTheory.Bicategory.Linear.BicategoryLinear
import Canon.Lemmas.Bicategory.Presemisimple.VectDeloop
import Canon.Lemmas.TensorCat.ModuleValues
import Mathlib.Analysis.Real.Cardinality

/-!
# Spaces of 2-morphisms of infinite dimension

Two 2-categories with one object that are linear over the rational numbers and whose spaces of
2-morphisms are not all finite-dimensional over them: the finite-dimensional real vector spaces,
with the scalars restricted to the rational numbers, and all rational vector spaces.

## Main results

* `FurtherNotions.Presemisimple.ratLinearHom`: the rational scalars acting on the linear maps between
  finite-dimensional real vector spaces.
* `FurtherNotions.Presemisimple.bicategoryLinear_rat_deloopVect_real`,
  `FurtherNotions.Presemisimple.not_locallyLinear_rat_deloopVect_real`: with them the real vector spaces
  form a linear 2-category, and its spaces of 2-morphisms are not all finite-dimensional.
* `FurtherNotions.Presemisimple.bicategoryLinear_deloop_moduleCat`,
  `FurtherNotions.Presemisimple.not_locallyLinear_deloop_moduleCat`: the same for all rational vector
  spaces.
-/

namespace FurtherNotions.Presemisimple

open CategoryTheory Bicategory

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

/-- The rational scalars act on the linear maps between finite-dimensional real vector spaces. -/
noncomputable abbrev ratLinearHom (a b : MonoidalSingleObj (FGModuleCat.{0} ℝ)) :
    Linear ℚ (a ⟶ b) where
  homModule f g := Module.compHom (f ⟶ g) (algebraMap ℚ ℝ)
  smul_comp _ _ _ r η θ := Linear.smul_comp (R := ℝ) _ _ _ (algebraMap ℚ ℝ r) η θ
  comp_smul _ _ _ η r θ := Linear.comp_smul (R := ℝ) _ _ _ η (algebraMap ℚ ℝ r) θ

/-- The 2-category of finite-dimensional real vector spaces has spaces of 2-morphisms of infinite
dimension over the rational numbers, however these act. -/
theorem not_locallyLinear_rat_deloopVect_real
    [∀ a b : MonoidalSingleObj (FGModuleCat.{0} ℝ), Linear ℚ (a ⟶ b)] :
    ¬LocallyLinear ℚ (MonoidalSingleObj (FGModuleCat.{0} ℝ)) := fun h => by
  let a := MonoidalSingleObj.star (FGModuleCat.{0} ℝ)
  have : FiniteDimensional ℚ (𝟙 a ⟶ 𝟙 a) := (h.homFinite a a).finiteDimensional_hom _ _
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' ℚ (𝟙 a ⟶ 𝟙 a)
  have : Countable (𝟙 a ⟶ 𝟙 a) := hf.countable
  have hinj : Function.Injective fun r : ℝ => r • 𝟙 (𝟙 a) :=
    smul_left_injective ℝ (DeloopVect.id_tensorUnit_ne_zero (K := ℝ))
  exact not_countable (α := ℝ) hinj.countable

attribute [local instance] ratLinearHom

/-- With the scalars restricted to the rational numbers, the finite-dimensional real vector spaces
form a linear 2-category. -/
theorem bicategoryLinear_rat_deloopVect_real :
    BicategoryLinear ℚ (MonoidalSingleObj (FGModuleCat.{0} ℝ)) :=
  have h := DeloopVect.locallyLinear ℝ
  ⟨h.whiskerLeft_add, fun f _ _ r η => h.whiskerLeft_smul f (algebraMap ℚ ℝ r) η,
    h.add_whiskerRight, fun r η f => h.smul_whiskerRight (algebraMap ℚ ℝ r) η f⟩

/-- The rational vector spaces of any dimension form a linear 2-category. -/
theorem bicategoryLinear_deloop_moduleCat :
    BicategoryLinear ℚ (MonoidalSingleObj (ModuleCat.{0} ℚ)) :=
  ⟨fun f _ _ η θ => MonoidalPreadditive.whiskerLeft_add (C := ModuleCat.{0} ℚ) (X := f) η θ,
    fun f _ _ r η => MonoidalLinear.whiskerLeft_smul (C := ModuleCat.{0} ℚ) f r η,
    fun η θ h => MonoidalPreadditive.add_whiskerRight (C := ModuleCat.{0} ℚ) (X := h) η θ,
    fun r η h => MonoidalLinear.smul_whiskerRight (C := ModuleCat.{0} ℚ) r η h⟩

/-- The 2-category of all rational vector spaces has spaces of 2-morphisms of infinite dimension. -/
theorem not_locallyLinear_deloop_moduleCat :
    ¬LocallyLinear ℚ (MonoidalSingleObj (ModuleCat.{0} ℚ)) := fun h => by
  let V : ModuleCat.{0} ℚ := ModuleCat.of ℚ (ℕ →₀ ℚ)
  have : Module.Finite ℚ (V ⟶ V) := (h.homFinite (MonoidalSingleObj.star _)
    (MonoidalSingleObj.star _)).finiteDimensional_hom V V
  exact TensorCat.not_finite_end_finsupp_nat ℚ
    (Module.Finite.equiv (ModuleCat.homLinearEquiv (S := ℚ) (M := V) (N := V)))

end FurtherNotions.Presemisimple
