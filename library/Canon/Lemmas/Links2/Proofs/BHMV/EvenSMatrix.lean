/-
The S-matrix of the even colours of the Kauffman bracket.
-/
import Canon.Lemmas.QuantumSl2.BalancedInversion
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ColouringCount
import Canon.Published2.KauffmanSMatrix

/-!
# The S-matrix of the even colours

The count of even admissible colourings uses the matrix `Canon.EvenFusion.kernel q` over a field.
It is the part of the official S-matrix of the Kauffman bracket at the even colours, multiplied by
`q - q⁻¹`.

## Main results

* `Published2.Links.BHMV.kernel_eq_entry`: the entry at `a` and `l` is `q - q⁻¹` times the official
  one at the colours `2 a` and `2 l`.
-/

namespace Published2.Links.BHMV

/-- The matrix entry at `a` and `l` is `q - q⁻¹` times the entry of the official S-matrix at the even
colours `2 a` and `2 l`, for every non-zero element `q` of a field. -/
theorem kernel_eq_entry {K : Type*} [Field K] (q : Kˣ) (a l : ℕ) :
    Canon.EvenFusion.kernel (q : K) a l =
      Published2.KauffmanSMatrix.entry q (2 * a) (2 * l) * ((q : K) - (q : K)⁻¹) := by
  rw [Published2.KauffmanSMatrix.entry, ← Units.val_inv_eq_inv_val, balancedInt_natCast_mul_sub,
    Canon.EvenFusion.kernel, Canon.EvenFusion.antiPow, zpow_neg, zpow_natCast,
    Units.val_inv_eq_inv_val, inv_pow]

end Published2.Links.BHMV
