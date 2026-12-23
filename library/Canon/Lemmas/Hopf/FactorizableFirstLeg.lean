/-
Factorizability read on the first leg of the monodromy.
-/
import Canon.Lemmas.Hopf.Ribbon
import Canon.Lemmas.Hopf.TwistForm

/-!
# The first leg of the monodromy of a factorizable R-matrix

For a factorizable R-matrix `R` of a finite free Hopf algebra the map `f ↦ (f ⊗ id)(R₂₁ R)` is
bijective, as is `f ↦ (id ⊗ f)(R₂₁ R)`.
-/

open TensorProduct

namespace Hopf

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- For a factorizable `R` on a finite free `A` the map `f ↦ (f ⊗ id)(R₂₁ R)` is bijective. -/
theorem IsFactorizable.bijective_lid_rTensor [Module.Free k A] [Module.Finite k A]
    {R : A ⊗[k] A} (hF : IsFactorizable k R) :
    Function.Bijective fun f : Module.Dual k A =>
      TensorProduct.lid k A (f.rTensor A (TensorProduct.comm k A A R * R)) := by
  obtain ⟨b, b', h⟩ := (isFactorizable_iff_exists_basis (Module.Free.chooseBasis k A)
    hF.toIsUniversalRMatrix).mp hF
  have hc : TensorProduct.comm k A A (∑ i, b i ⊗ₜ[k] b' i) = ∑ i, b' i ⊗ₜ[k] b i := by
    simp only [map_sum, TensorProduct.comm_tmul]
  simp only [← contractSnd_comm, h, hc]
  exact bijective_contractSnd_sum_basis b' b

end Hopf
