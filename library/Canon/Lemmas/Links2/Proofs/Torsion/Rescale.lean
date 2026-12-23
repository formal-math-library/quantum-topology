import Canon.Lemmas.Links2.Proofs.Torsion.IntegerGraded
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Scaling
import Canon.Published2.BasedComplex.Rescale

/-!
# Based complexes with multiplied basis vectors

The matrices of the differentials of an official based complex whose basis vectors are multiplied
by units are those of `Canon.BasedChainComplex.scale`.
-/

namespace Published2.Links.Torsion

open MulOpposite

universe u

variable {F : Type u} [Field F] (C : BasedChainComplex F)

/-- Multiplying basis vectors by units multiplies the entries of the matrices of the differentials
by the unit of the column and by the inverse of that of the row. -/
theorem entry_rescale (u : ∀ n, Fin (C.rank n) → Fˣ) (i : ℕ) (k : Fin (C.rank i))
    (j : Fin (C.rank (i + 1 : ℕ))) :
    entry (BasedComplex.rescale C u) i k j =
      ((u i k)⁻¹ : Fˣ) * entry C i k j * u (i + 1 : ℕ) j := by
  unfold entry BasedComplex.rescale
  simp [Module.Basis.unitsSMul_apply, Units.smul_def, mul_left_comm, mul_comm]

/-- The complex of matrices of a based complex with multiplied basis vectors is the one with
multiplied basis vectors of its complex of matrices. -/
theorem ofBased_rescale (u : ∀ n, Fin (C.rank n) → Fˣ) (m : ℕ)
    (hm : ∀ i : ℕ, m < i → C.rank i = 0) :
    ofBased (BasedComplex.rescale C u) m hm = (ofBased C m hm).scale fun i => u i := by
  have h : (fun i : ℕ => Matrix.of (entry (BasedComplex.rescale C u) i)) = fun i : ℕ =>
      Matrix.of fun k j => ((u i k)⁻¹ : Fˣ) * entry C i k j * (u (i + 1 : ℕ) j : F) :=
    funext fun i => Matrix.ext (entry_rescale C u i)
  unfold ofBased Canon.BasedChainComplex.scale
  congr 1

end Published2.Links.Torsion
