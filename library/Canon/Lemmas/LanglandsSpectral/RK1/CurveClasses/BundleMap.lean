import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.TransitionUnit

/-!
# The map to the classifying stack classified by a line bundle

A line bundle on a scheme gives a map from its points to the classifying stack of `𝔾ₘ`, sending a
point to the inverse image of the bundle.

Original citation: Laumon, Moret-Bailly, Champs algébriques.
See more: Wang, The moduli stack of G-bundles, arXiv:1104.4828, Lemma 4.1.1 (r = 1) and its proof;
Gaitsgory–Rozenblyum, Crystals and D-modules, arXiv:1111.2087, 6.1.1.

## Main definitions

* `LanglandsSpectral.CurveClasses.bundleMap`: the map of a line bundle.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry
open ClassicalLanglands (schemePrestack)
open LanglandsSpectral.RK1 (classifyingGm isGroupoid_classifyingGmPoints)
open scoped CategoryTheory.Bicategory

namespace LanglandsSpectral.CurveClasses

variable {k : CommRingCat.{u}} {X : Over (Spec k)}

/-- The point of the classifying stack over `X` of a line bundle on `X`. -/
def bundlePoint {N : X.left.Modules} (hN : N.IsInvertible) :
    (classifyingStackGm (Spec k)).obj ⟨op X⟩ :=
  ⟨⟨N, hN⟩⟩

/-- The map of the points of `X` classified by a line bundle on `X`. -/
def bundleMap {N : X.left.Modules} (hN : N.IsInvertible) :
    (schemePrestack X).toBasedCategory ⥤ᵇ (classifyingGm k).toBasedCategory :=
  ClassicalPrestack.ofElementsMap (P := (Scheme.schemePoints k).obj X) (algSpec k).rightOp
    (classifyingStackGm (Spec k)) (isGroupoid_classifyingGmPoints k) (bundlePoint hN)
    (fun p => Quiver.Hom.op (X := (algSpec k).obj (op p.1)) (Y := X) p.2)
    fun φ => congrArg Quiver.Hom.op φ.2

end LanglandsSpectral.CurveClasses

end
