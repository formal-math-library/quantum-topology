import Canon.Lemmas.Quantum.NLTS.BinaryExpansion
import Canon.Published.Codes.SubfieldImage

/-!
# The binary image of a matrix

The binary expansion `Quantum.NLTS.binMatrix b c H` of a matrix over a finite field of
characteristic two has the traces of the products `b i * h * c l` as its entries, for the entries
`h` of `H`. When `b` and `c` are bases, it is the image `Published.Codes.subfieldMatrix` of `H` over
the field with two elements in the dual basis of `b` for the trace form and in `c`. For any other
families `b` and `c` it is such an image in two bases, multiplied from the left and from the right
by matrices that depend only on the families and the bases.

## Main results

* `Published.Links.SubfieldImage.binMatrix_eq`: the expansion in two bases is an image in two bases.
* `Published.Links.SubfieldImage.subfieldMatrix_eq`: every image in two bases is such an expansion.
* `Published.Links.SubfieldImage.binMatrix_apply_eq_sum`: the expansion for arbitrary families.
-/

namespace Published.Links.SubfieldImage

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] {m : ℕ} {ρ Q : Type*}

section

variable [FiniteDimensional (ZMod 2) F] (b c : Module.Basis (Fin m) (ZMod 2) F) (H : Matrix ρ Q F)

/-- In two bases `b` and `c` the binary expansion `Quantum.NLTS.binMatrix` of a matrix is its image
`Published.Codes.subfieldMatrix` over the field with two elements, in the dual basis of `b` for the
trace form and in `c`. -/
theorem binMatrix_eq :
    Quantum.NLTS.binMatrix b c H = Codes.subfieldMatrix b.traceDual c H := by
  ext r s
  rw [Codes.subfieldMatrix, Matrix.of_apply, Module.Basis.traceDual_repr_apply,
    Algebra.traceForm_apply, mul_comm, ← mul_assoc]
  rfl

/-- The image `Published.Codes.subfieldMatrix` of a matrix over the field with two elements in two
bases `b` and `c` is its binary expansion `Quantum.NLTS.binMatrix` in the dual basis of `b` for the
trace form and in `c`. -/
theorem subfieldMatrix_eq :
    Codes.subfieldMatrix b c H = Quantum.NLTS.binMatrix b.traceDual c H := by
  rw [binMatrix_eq, Module.Basis.traceDual_traceDual]

end

/-- For arbitrary families `b` and `c` the binary expansion `Quantum.NLTS.binMatrix` of a matrix is
its image `Published.Codes.subfieldMatrix` in any two bases `β` and `γ`, multiplied from the left by
the matrix of the traces of `b i * β k` and from the right by the matrix of the coordinates of the
elements `c l` in the basis `γ`. -/
theorem binMatrix_apply_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (b c : Fin m → F)
    (β : Module.Basis ι (ZMod 2) F) (γ : Module.Basis κ (ZMod 2) F) (H : Matrix ρ Q F)
    (r : ρ × Fin m) (s : Q × Fin m) :
    Quantum.NLTS.binMatrix b c H r s = ∑ k, ∑ j, Algebra.trace (ZMod 2) F (b r.2 * β k) *
      Codes.subfieldMatrix β γ H (r.1, k) (s.1, j) * γ.repr (c s.2) j := by
  have h1 (x : F) : Algebra.trace (ZMod 2) F (b r.2 * x) =
      ∑ k, Algebra.trace (ZMod 2) F (b r.2 * β k) * β.repr x k := by
    conv_lhs => rw [← β.sum_repr x]
    simp only [Finset.mul_sum, map_sum, mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
  have h2 : H r.1 s.1 * c s.2 = ∑ j, γ.repr (c s.2) j • (H r.1 s.1 * γ j) := by
    conv_lhs => rw [← γ.sum_repr (c s.2)]
    simp only [Finset.mul_sum, mul_smul_comm]
  rw [Quantum.NLTS.binMatrix, Matrix.of_apply, mul_assoc, h1, h2]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Codes.subfieldMatrix, Matrix.of_apply]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

end Published.Links.SubfieldImage
