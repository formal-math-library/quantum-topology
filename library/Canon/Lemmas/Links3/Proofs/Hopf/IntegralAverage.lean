import Canon.Other.Proofs.Lemmas.HopfAlgebra.Involutory.Average
import Canon.Published3.Hopf.Cotrace

/-!
# Averaging over an involutory Hopf algebra

The proofs average a linear map between two representations of a Hopf algebra of finite dimension
over the character of the regular representation of the dual algebra, divided by the dimension.
This is the official average over that element.
-/

namespace Published3.Links

open Canon.InvolutoryHopf

/-- **Averages.**  The average of the proofs is the official average over the character of the
regular representation of the dual algebra, divided by the dimension. -/
theorem average_eq_integralAverage {k A V W : Type*} [Field k] [Ring A] [HopfAlgebra k A]
    [FiniteDimensional k A] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) (g : V →ₗ[k] W) :
    average ρ σ g =
      integralAverage ρ σ ((Module.finrank k A : k)⁻¹ • characterIntegral k A) g := by
  rw [integralAverage, map_smul, map_smul]
  rfl

end Published3.Links
