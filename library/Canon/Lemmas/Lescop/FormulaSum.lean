/-
Lescop's surgery sum on abstract linking data.
-/
import Canon.Lescop.Formula
import Canon.Lemmas.Lescop.PotentialFamily

/-!
# Lescop's surgery sum on abstract data

The sum `∑_{J ≠ ∅} det E_{N ∖ J} (ζ_J + (-1)^|J| L₈(E_J) / 24)` for a matrix `E` on a finite type
and any function `ζ` of sets of indices.  With the signature term it is Lescop's formula.

## Main definitions

* `Lescop.figureEightOn E J`: the figure-eight linking of the submatrix on `J`.
* `Lescop.formulaSum E ζ`: the sum.
-/

noncomputable section

namespace Lescop

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The figure-eight linking of the submatrix on a set of indices, in some numbering of it. -/
def figureEightOn (E : Matrix ι ι ℤ) (J : Finset ι) : ℤ :=
  figureEightLinking (E.submatrix (fun a => ((J.equivFin.symm a : J) : ι))
    (fun a => ((J.equivFin.symm a : J) : ι)))

/-- The sum over the non-empty sets `J` of `det E_{N ∖ J} (ζ_J + (-1)^|J| L₈(E_J) / 24)`. -/
def formulaSum (E : Matrix ι ι ℤ) (ζ : Finset ι → ℚ) : ℚ :=
  ∑ J ∈ (Finset.univ : Finset (Finset ι)).filter (·.Nonempty),
    ((E.submatrix (Subtype.val : {i // i ∉ J} → ι) Subtype.val).det : ℚ) *
      (ζ J + (-1) ^ J.card * (figureEightOn E J : ℚ) / 24)

end Lescop
