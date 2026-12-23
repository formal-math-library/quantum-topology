import Canon.Lemmas.Khovanov.ArcAlgebra.ComposeBijective
import Canon.Lemmas.Khovanov.ArcAlgebra.StackModuleHom

/-!
# The bimodule of stacked resolutions is a tensor product

Khovanov's Theorem 1: the contraction `ψ` identifies the tensor product over the middle arc algebra
of the bimodules of two resolutions with the bimodule of the stacked resolution.

## Main results

* `KhovanovArc.composeAddHom_lift_bijective`.
-/

noncomputable section

open TangleB

namespace KhovanovArc

variable {k m n : ℕ} {D₂ : PD (2 * m) (2 * k)} {D₁ : PD (2 * n) (2 * m)} {s₂ : D₂.State}
  {s₁ : D₁.State} {s : (D₂.stack D₁).State}

/-- The contraction is bijective on the tensor product. -/
theorem composeAddHom_lift_bijective (hs : s = Fin.append s₂ s₁) :
    Function.Bijective
      (BalancedTensorProduct.lift (composeAddHom hs) (composeAddHom_balanced hs)) :=
  composeMap_lift_bijective hs (composeAddHom hs) (fun _ _ => rfl) (composeAddHom_balanced hs)

end KhovanovArc
