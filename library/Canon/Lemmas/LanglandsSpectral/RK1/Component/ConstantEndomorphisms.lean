import Canon.Lemmas.ClassicalLanglands.Connection.GlobalFunctions
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Places
import Canon.Lemmas.ClassicalLanglands.DModule.StructureEndomorphisms

/-!
# The endomorphisms of the structure D-module of a curve are the constants

The endomorphisms of `O_X` with its action of differential operators are multiplications by
global functions, so on a scheme with only constant functions, such as a smooth projective
connected curve over an algebraically closed field, they are the scalars.

## Main results

* `LanglandsSpectral.RK1.bijective_smul_id_structureModule_of_appTop`: only constant functions.
* `LanglandsSpectral.RK1.bijective_smul_id_structureModule`: for a curve.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry

noncomputable section

namespace LanglandsSpectral.RK1

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

attribute [local instance] DerivedGeometry.sectionsAlgebra

/-- The endomorphisms of the structure D-module of a scheme with only constant functions are the
scalars. -/
theorem bijective_smul_id_structureModule_of_appTop (hX : Function.Bijective X.hom.appTop) :
    Function.Bijective fun a : k => a • 𝟙 (structureModule X) := by
  have hs : Function.Bijective (algebraMap k Γ(X.left, ⊤)) := by
    convert hX.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv)
      using 1
    funext a
    change ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appLE ⊤ ⊤ le_top).hom a = _
    rw [show X.hom.appLE ⊤ ⊤ le_top = X.hom.appTop from Scheme.Hom.appLE_eq_app _]
    rfl
  have : Nontrivial Γ(X.left, ⊤) := hs.1.nontrivial
  exact ClassicalLanglands.bijective_smul_id_structureModule hs.2

/-- **The endomorphisms of the structure D-module of a smooth projective connected curve** over an
algebraically closed field are the scalars. -/
theorem bijective_smul_id_structureModule [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] :
    Function.Bijective fun a : k => a • 𝟙 (structureModule X) := by
  have : IsIntegral X.left := ClassicalLanglands.CurveBridge.isIntegral X.hom
  exact bijective_smul_id_structureModule_of_appTop X (bijective_appTop_of_universallyClosed X.hom)

end LanglandsSpectral.RK1

end
