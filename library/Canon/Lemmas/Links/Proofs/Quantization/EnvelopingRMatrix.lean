import Canon.Lemmas.Quantization.TwistAxioms
import Canon.Published.Quantization.EnvelopingTwist

/-!
# The R-matrix of a twisted enveloping algebra

An invertible element of `U(g)^{⊗ 2}[[ℏ]]` twists the enveloping algebra `U(g)[[ℏ]]` of a Lie
algebra with the R-matrix `exp(ℏ t / 2)`. There are two conventions: the twist by `J` has the
R-matrix `J₂₁⁻¹ exp(ℏ t / 2) J` in one and `J₂₁ exp(ℏ t / 2) J⁻¹` in the other. So the twist by `J`
in one convention is the twist by `J⁻¹` in the other.

## Main results

* `Published.Links.EnvelopingRMatrix.twistRMatrix_eq`: the comparison of the two R-matrices.
-/

open scoped TensorProduct

namespace Published.Links.EnvelopingRMatrix

open UniversalEnvelopingAlgebra

universe u v

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- **The R-matrix of a twisted enveloping algebra.** For every invertible element `F` of
`U(g)^{⊗ 2}[[ℏ]]` and every tensor `t` in `g ⊗ g`, the R-matrix
`UniversalEnvelopingAlgebra.twistRMatrix` of the twist by `F` is the official twist
`Published.Quantization.twistedRMatrix` of `exp(ℏ t / 2)` by `F⁻¹`. -/
theorem twistRMatrix_eq [Algebra ℚ k]
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) (t : g ⊗[k] g) :
    twistRMatrix k g F t = Published.Quantization.twistedRMatrix k g F⁻¹ (expHalf k g t) := by
  rw [twistRMatrix, Published.Quantization.twistedRMatrix, inv_inv]
  congr 4
  rw [legs_eq_pull k g _ (![some 1, some 0] : Fin 2 → Option (Fin 2)) (by decide), pull_fin]

end Published.Links.EnvelopingRMatrix
