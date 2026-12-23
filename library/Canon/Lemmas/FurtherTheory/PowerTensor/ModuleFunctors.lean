import Canon.Lemmas.FurtherTheory.ModuleAlong.ActionFormula
import Canon.Lemmas.FurtherTheory.PowerTensor.ModuleFamily
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting

/-!
# The module of an algebra of functors

Let `Φ` be a family of monoidal functors from `B` to `B'` with parameters in `K`.  If it exhibits the
underlying infinity-category of `B` as that of functors from `K` to the one of `B'`, then the family
of functors of modules that it induces does the same for the modules: marked sources identify the
two.

## Main results

* `FurtherTheory.isEquivalence_curry_moduleFamily`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open leftModuleOfFunctor

namespace FurtherTheory

open ModuleAlong

variable {A B B' K : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1}
  {q' : B' ⟶ NDelta.{u} 1} {f : A ⟶ B} {f' : A ⟶ B'} {Φ : B ⊗ K ⟶ B'}

/-- **Modules given by functors.**  If the underlying infinity-category of `B` is that of functors
from `K` to the underlying infinity-category of `B'`, then so is that of the module of `B`. -/
theorem isEquivalence_curry_moduleFamily (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
    (hq' : IsDeltaMonoidal 1 q') (hf : f ≫ q = p) (hf' : f' ≫ q' = p)
    {S : leftModuleOfFunctor q f ⊗ K ⟶ leftModuleOfFunctor q' f'}
    (hS : S ≫ arrow q' f' = valueFamily Φ (arrow q f))
    {e : (deltaUnderlying 1 q : SSet.{u}) ⊗ K ⟶ deltaUnderlying 1 q'}
    (he : e ≫ (deltaUnderlying 1 q').ι = (deltaUnderlying 1 q).ι ▷ K ≫ Φ)
    (h : InfinityCat.IsEquivalence (MonoidalClosed.curry ((β_ _ _).hom ≫ e)))
    {S₀ : (tensoredUnderlying p (toAlgebra q f) : SSet.{u}) ⊗ K ⟶
      tensoredUnderlying p (toAlgebra q' f')}
    (hS₀ : S₀ ≫ (tensoredUnderlying p (toAlgebra q' f')).ι =
      (tensoredUnderlying p (toAlgebra q f)).ι ▷ K ≫ S) :
    InfinityCat.IsEquivalence (MonoidalClosed.curry ((β_ _ _).hom ≫ S₀)) := by
  -- marked sources turn the family of functors of modules into the family of monoidal functors
  have hs : S₀ ≫ fibreSource hf' 0 = fibreSource hf 0 ▷ K ≫ e := by
    refine (cancel_mono (deltaUnderlying 1 q').ι).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (S₀ ≫ ·) (fibreSource_ι hf' 0)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ source q' f') hS₀).trans ?_)
    refine (Category.assoc _ _ _).trans
      ((congrArg (_ ▷ K ≫ ·) (moduleFamily_source hS)).trans (Eq.symm ?_))
    refine (Category.assoc _ _ _).trans ((congrArg (fibreSource hf 0 ▷ K ≫ ·) he).trans ?_)
    simp only [← comp_whiskerRight_assoc]
    exact congrArg (· ▷ K ≫ Φ) (fibreSource_ι hf 0)
  have hs' : MonoidalClosed.curry ((β_ _ _).hom ≫ S₀) ≫ (ihom K).map (fibreSource hf' 0) =
      fibreSource hf 0 ≫ MonoidalClosed.curry ((β_ _ _).hom ≫ e) := by
    rw [← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left, Category.assoc,
      hs]
    exact congrArg MonoidalClosed.curry
      (BraidedCategory.braiding_naturality_right_assoc K (fibreSource hf 0) e).symm
  exact ((isEquivalence_fibreSource_zero hp hq' hf').ihom_map K).of_comp_right
    (hs' ▸ (isEquivalence_fibreSource_zero hp hq hf).comp h)

end FurtherTheory
