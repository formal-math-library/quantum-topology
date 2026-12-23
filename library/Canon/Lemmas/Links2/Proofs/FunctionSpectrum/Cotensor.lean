import Canon.Lemmas.CobordismProgram.SpectrumMaps.Cotensor
import Canon.Published2.FunctionSpectrum.Evaluation

/-!
# Cotensors of spectra by simplicial sets

`CobordismProgram.Cotensor.obj L F` is the spectrum of the maps from a simplicial set `L` to a
spectrum `F`, with function complexes given by their universal property.  The official
`Published2.functionSpectrum F L` has the internal homs of simplicial sets as levels.  The two are
isomorphic, and the isomorphism respects the base points, the structure maps, the evaluation at a
vertex and the constant maps.

## Main results

* `Published2.Links.FunctionSpectrum.objIso`: the isomorphism of spectra.
* `Published2.Links.FunctionSpectrum.objIso_base`, `Published2.Links.FunctionSpectrum.objIso_σ`:
  base points and structure maps.
* `Published2.Links.FunctionSpectrum.objIso_eval`, `Published2.Links.FunctionSpectrum.const_objIso`:
  evaluation and constant maps.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial
open CobordismProgram Cotensor

noncomputable section

namespace Published2.Links.FunctionSpectrum

variable (F : SSet.Spectrum.{u}) (L : SSet.{u})

/-- The comparison of function complexes takes a map into functions to its curried form. -/
theorem funMap_funIso {A X : SSet.{u}} (g : A ⊗ L ⟶ X) :
    funMap L g ≫ (funIso L X).hom = MonoidalClosed.curry ((β_ L A).hom ≫ g) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, funIso, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry, BraidedCategory.braiding_naturality_right_assoc, funMap_evalMap]

/-- **The base points agree.** -/
theorem objIso_base (n : ℕ) :
    Cotensor.base L F n ≫ (funIso L (F.X n)).hom = (functionSpectrum F L).base n := by
  refine (funMap_funIso L _).trans (congrArg MonoidalClosed.curry ?_)
  rw [← Category.assoc]
  exact congrArg (· ≫ F.base n) (toUnit_unique _ _)

/-- **The structure maps agree.** -/
theorem objIso_σ (n : ℕ) : Cotensor.σ L F n ≫ (funIso L (F.X (n + 1))).hom =
    ((funIso L (F.X n)).hom ▷ Δ[1]) ≫ (functionSpectrum F L).σ n := by
  refine (funMap_funIso L _).trans ?_
  apply MonoidalClosed.uncurry_injective
  refine (MonoidalClosed.uncurry_curry _).trans ?_
  refine .trans ?_ (MonoidalClosed.uncurry_natural_left _ _).symm
  refine .trans ?_ (congrArg _ (MonoidalClosed.uncurry_curry _).symm)
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    ← MonoidalClosed.uncurry_eq, funIso, MonoidalClosed.uncurry_curry]
  rfl

/-- **The function spectra are isomorphic**, for every spectrum `F` and simplicial set `L`. -/
def objIso : Cotensor.obj L F ≅ functionSpectrum F L where
  hom := SSet.Spectrum.Hom.mk (fun n => (funIso L (F.X n)).hom) (objIso_base F L) (objIso_σ F L)
  inv := SSet.Spectrum.Hom.mk (fun n => (funIso L (F.X n)).inv)
    (fun n => (Iso.comp_inv_eq _).2 (objIso_base F L n).symm)
    (fun n => (Iso.comp_inv_eq _).2 (by
      rw [Category.assoc]
      refine .trans ?_ (congrArg (_ ≫ ·) (objIso_σ F L n)).symm
      exact (inv_hom_whiskerRight_assoc (funIso L (F.X n)) _ _).symm))
  hom_inv_id := SSet.Spectrum.Hom.ext (funext fun n => (funIso L (F.X n)).hom_inv_id)
  inv_hom_id := SSet.Spectrum.Hom.ext (funext fun n => (funIso L (F.X n)).inv_hom_id)

variable {L} in
/-- **The evaluations at a vertex agree.** -/
theorem objIso_eval (v : 𝟙_ SSet.{u} ⟶ L) :
    (objIso F L).hom ≫ functionSpectrum.eval F (v.app _ PUnit.unit) = Cotensor.eval F v := by
  refine SSet.Spectrum.Hom.ext (funext fun n => ?_)
  have hv : (toUnit _ ≫ v : funSpace L (F.X n) ⟶ L) = SSet.const (v.app _ PUnit.unit) := by
    ext k y
    exact ConcreteCategory.congr_hom (v.naturality (SimplexCategory.const _ ⦋0⦌ 0).op) PUnit.unit
  change (funIso L (F.X n)).hom ≫ lift (SSet.const _) (𝟙 _) ≫ (ihom.ev L).app (F.X n) =
    lift (𝟙 _) (toUnit _ ≫ v) ≫ evalMap L (F.X n)
  rw [hv]
  ext k y
  exact congrArg
    (fun t => t.app k ((SSet.const (v.app _ PUnit.unit) : funSpace L (F.X n) ⟶ L).app k y, y))
    (MonoidalClosed.uncurry_curry ((β_ L (funSpace L (F.X n))).hom ≫ evalMap L (F.X n)))

/-- **The maps that send a simplex to the constant map agree.** -/
theorem const_objIso : Cotensor.const L F ≫ (objIso F L).hom = functionSpectrum.const F L :=
  SSet.Spectrum.Hom.ext (funext fun _ => (funMap_funIso L _).trans
    (congrArg MonoidalClosed.curry (braiding_hom_fst _ _)))

end Published2.Links.FunctionSpectrum
