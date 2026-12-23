import Canon.Lemmas.Khovanov.ArcAlgebra.StackComplexIso
import Canon.Lemmas.Khovanov.ArcAlgebra.StackModuleIso

/-!
# The complex of a stack is the tensor product of the complexes

Khovanov's Proposition 13 for codes: the tensor product over the middle arc algebra of the
complexes of two oriented codes is the complex of the stacked code, by the contraction.

## Main results

* `KhovanovArc.exists_tensorComplex_iso_stack`.
-/

open CategoryTheory TangleB RightGradedModuleCat

namespace KhovanovArc

/-- The tensor product of the complexes of two codes is the complex of their stack, by the
contraction. -/
theorem exists_tensorComplex_iso_stack {k m n : ℕ} (D₂ : PD (2 * m) (2 * k))
    (D₁ : PD (2 * n) (2 * m)) (o₂ : D₂.Orientation) (o₁ : D₁.Orientation)
    (h : ∀ j, o₂.out (Sum.inr (Sum.inl j)) = !o₁.out (Sum.inr (Sum.inr j))) :
    ∃ e : GradedBimodule.tensorComplex (tangleComplex D₂ o₂) (tangleComplex D₁ o₁) ≅
        tangleComplex (D₂.stack D₁) (o₂.stack o₁ h), IsContraction h e.hom :=
  exists_isContraction_iso h fun L₂ L₁ =>
    composeAddHom_lift_bijective (resolutionAt_stackSet L₂ L₁)

end KhovanovArc
