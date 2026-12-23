import Canon.Lemmas.ClassicalLanglands.FlasqueModules
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-!
# The free sheaf of modules on an open set

For a sheaf of rings `R` on a space, the sheafified free module on an open `U` represents the
sections over `U` of sheaves of left `R`-modules; for differential operators on a variety it is
the extension by zero of `D_U`.

## Main results

* `SheafOfModules.freeOnEquiv`: maps out of it are the sections over `U`.
* `SheafOfModules.freeOnEquiv_comp`: naturally.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace SheafOfModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- The free sheaf of modules on an open. -/
def freeOn (U : Opens X) : SheafOfModules.{u} R :=
  (PresheafOfModules.sheafification.{u} (𝟙 R.obj)).obj
    ((PresheafOfModules.free R.obj).obj (yoneda.obj U))

variable {R}

set_option backward.isDefEq.respectTransparency false in
/-- Maps out of the free sheaf on an open are the sections over it. -/
def freeOnEquiv (U : Opens X) (M : SheafOfModules.{u} R) :
    (freeOn R U ⟶ M) ≃+ M.val.obj (op U) where
  toEquiv := ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ M).trans
    PresheafOfModules.freeYonedaEquiv
  map_add' φ ψ := by
    change PresheafOfModules.freeYonedaEquiv
        ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ M (φ + ψ)) =
      PresheafOfModules.freeYonedaEquiv
          ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ M φ) +
        PresheafOfModules.freeYonedaEquiv
          ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ M ψ)
    simp only [Adjunction.homEquiv_unit]
    rw [Functor.map_add, Preadditive.comp_add]
    rfl

/-- The identification with sections is natural in the module. -/
theorem freeOnEquiv_comp {U : Opens X} {M N : SheafOfModules.{u} R} (φ : freeOn R U ⟶ M)
    (g : M ⟶ N) : freeOnEquiv U N (φ ≫ g) = g.val.app (op U) (freeOnEquiv U M φ) := by
  change PresheafOfModules.freeYonedaEquiv
    ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ N (φ ≫ g)) = _
  erw [Adjunction.homEquiv_naturality_right]
  rfl

end SheafOfModules
