/-
The modules over a commutative ring as a tensor category.
-/
import Canon.CategoryTheory.Monoidal.Module.Presentable
import Canon.Lemmas.Links3.Category.ModulePresentable
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Presentable.Type

/-!
# The modules over a commutative ring as a tensor category

The modules over a ring form a locally presentable category, and those over a commutative ring `k`
form a tensor category in `Pr k`.
-/

noncomputable section

namespace Published3

open CategoryTheory Limits MonoidalCategory

universe u

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- The modules over a ring form a locally presentable category. -/
theorem isLocallyPresentable_moduleCat (R : Type u) [Ring R] :
    IsLocallyPresentable.{u} (ModuleCat.{u} R) := by
  have : (forget (ModuleCat.{u} R)).IsCardinalAccessible Cardinal.aleph0.{u} :=
    Functor.isFinitelyAccessible_iff_preservesFilteredColimits.2 inferInstance
  exact ⟨Cardinal.aleph0, inferInstance,
    isCardinalLocallyPresentable_of_adjunction (ModuleCat.adj R) _⟩

variable (k : Type u) [CommRing k]

/-- The category of `k`-modules as a presentable `k`-linear category. -/
abbrev moduleCatPr : Pr.{u, u, u + 1} k :=
  have := isLocallyPresentable_moduleCat k
  ⟨ModuleCat.{u} k⟩

instance : Pr.IsTensorCategory k (moduleCatPr k) where
  isBilinearCocontinuous_tensor :=
    ⟨fun _ => ⟨inferInstance, inferInstance, inferInstance⟩,
      fun Y => ⟨inferInstance, inferInstance,
        preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Y)⟩⟩

end Published3
