/-
The element that an R-matrix makes of the modular character of a Hopf algebra.
-/
import Canon.Other.Proofs.Lemmas.HopfAlgebra.RadfordGrouplike
import Canon.Published3.Hopf.RMatrixGroupLike

/-!
# The element of the modular character in Radford's formula

For a non-zero left integral `χ` on a finite-dimensional Hopf algebra with an R-matrix
`R = ∑ aᵢ ⊗ bᵢ`, Radford's formula contains the element `∑ α (S bᵢ) aᵢ`, where `α` is the modular
character of `χ`.  It is the official element `Published3.rMatrixGroupLike R β = ∑ β (bᵢ) aᵢ` of the
inverse character `β = α ∘ S`.  If `R` is a universal R-matrix, it is the inverse of the official
element of `α`.

## Main results

* `Published3.Links.ModularRElement.eq_rMatrixGroupLike`: the element is the official one of the
  inverse of the modular character.
* `Published3.Links.ModularRElement.rMatrixGroupLike_mul`: it is the inverse of the official
  element of the modular character.
-/

open Coalgebra HopfAlgebra
open scoped TensorProduct

namespace Published3.Links.ModularRElement

/-- The inverse `α ∘ S` of a character `α` of a Hopf algebra. -/
noncomputable def inverse {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] (α : H →ₐ[k] k) :
    H →ₐ[k] k :=
  AlgHom.ofLinearMap (α.toLinearMap ∘ₗ antipode k) (by simp)
    fun x y => by simp [antipode_mul_antidistrib, mul_comm]

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  {χ : H →ₗ[k] k}

/-- **The element of Radford's formula is the official one of the inverse character.** -/
theorem eq_rMatrixGroupLike (hχ : Canon.IsLeftIntegral χ) (hne : χ ≠ 0) (R : H ⊗[k] H) :
    hχ.modularRElement hne R = rMatrixGroupLike R (inverse (hχ.modularCharacter hne)) :=
  rfl

/-- For a universal R-matrix the element of Radford's formula is the inverse of the official element
of the modular character. -/
theorem rMatrixGroupLike_mul {R : H ⊗[k] H} (hR : Canon.IsUniversalRMatrix R)
    (hχ : Canon.IsLeftIntegral χ) (hne : χ ≠ 0) :
    rMatrixGroupLike R (hχ.modularCharacter hne) * hχ.modularRElement hne R = 1 := by
  refine hR.rMatrixHit_mul (hχ.modularCharacter hne).toLinearMap _ ?_
  ext z
  rw [(ℛ k z).convMul_apply]
  simpa [map_sum] using congrArg (hχ.modularCharacter hne)
    (sum_antipode_mul_eq_algebraMap_counit (ℛ k z))

end Published3.Links.ModularRElement
