/-
The Serre relations of the positive part of a pointed Hopf algebra.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.PositivePart.Quotient
import Canon.Lemmas.Links3.Proofs.Nichols.BraidedAdjoint
import Canon.Published3.Nichols.SerreAlgebra

/-!
# The Serre relations of a braiding matrix

The proofs apply the braided adjoint action of a free generator `e i j` times to another generator,
for any exponents.  The official relations take the exponents `1 - a i j` of a matrix `a`; so they
are the same for `a i j = 1 - e i j`.

## Main results

In the namespace `Published3.Links.SerreRelation`:

* `serreRelation_eq`: the relations for given exponents.
* `serreRelation_cartan`: the relations of a matrix.
-/

namespace Published3.Links.SerreRelation

variable {k ι : Type*} [Field k] (q : ι → ι → kˣ)

/-- **The relations.**  The exponents `e i j` belong to the matrix with the entries `1 - e i j`. -/
theorem serreRelation_eq (e : ι → ι → ℕ) :
    GarsideBaxter.FiniteGeneration.Pointed.SerreRelation (fun i j => (q i j : k)) e =
      Nichols.SerreRelation q (Matrix.of fun i j => 1 - (e i j : ℤ)) := by
  ext s t
  refine exists₂_congr fun i j => and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  rw [BraidedAdjoint.adString_eq, Matrix.of_apply, sub_sub_cancel, Int.toNat_natCast]

/-- The relations of a matrix have the exponents `1 - a i j`. -/
theorem serreRelation_cartan (a : Matrix ι ι ℤ) :
    GarsideBaxter.FiniteGeneration.Pointed.SerreRelation (fun i j => (q i j : k))
        (fun i j => (1 - a i j).toNat) = Nichols.SerreRelation q a := by
  ext s t
  refine exists₂_congr fun i j => and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  rw [BraidedAdjoint.adString_eq]

end Published3.Links.SerreRelation
