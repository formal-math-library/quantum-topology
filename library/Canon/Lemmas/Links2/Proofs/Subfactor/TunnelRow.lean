import Canon.Bridge.Proofs.Subfactor.FiniteDepth.TunnelRow
import Canon.Subfactor.RelativeCommutant

/-!
# The rows of relative commutants of a tunnel

For a decreasing sequence `S` of subfactors the proofs form the rows of the algebras of elements of
`S i` that commute with `S (i + L)`. They are the official relative commutants, and the step from
`L` to `L + 1` is the inclusion of one star-subalgebra in the other.

## Main results

* `Published2.Links.TunnelRow.relComm_eq_relativeCommutant`: the algebras.
* `Published2.Links.TunnelRow.rowIncl_eq_inclusion`: the inclusions of a row.
-/

namespace Published2.Links.TunnelRow

open Canon Canon.Subfactor.PopaClassification

universe u

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {S : ℕ → Canon.Subfactor M}

variable (S) in
/-- The relative commutant of `S j` in `S i` is the official one, for all `i` and `j`. -/
theorem relComm_eq_relativeCommutant (i j : ℕ) :
    relComm S i j =
      _root_.Subfactor.relativeCommutant (S j).toStarSubalgebra (S i).toStarSubalgebra :=
  inf_comm _ _

/-- The official relative commutants in a fixed algebra grow along a decreasing sequence. -/
theorem relativeCommutant_le (hS : ∀ j, (S (j + 1) : Set M) ⊆ S j) (i L : ℕ) :
    _root_.Subfactor.relativeCommutant (S (i + L)).toStarSubalgebra (S i).toStarSubalgebra ≤
      _root_.Subfactor.relativeCommutant (S (i + (L + 1))).toStarSubalgebra
        (S i).toStarSubalgebra :=
  inf_le_inf_right _ (StarSubalgebra.centralizer_le ℂ _ _ (hS (i + L)))

/-- **The inclusions of the row `i` of a tunnel** are the inclusions of the official relative
commutant of `S (i + L)` in that of `S (i + L + 1)`. -/
theorem rowIncl_eq_inclusion (hS : ∀ j, (S (j + 1) : Set M) ⊆ S j) (i L : ℕ) :
    (StarSubalgebra.inclusion (relComm_eq_relativeCommutant S i (i + (L + 1))).le).comp
        (rowIncl hS i L) =
      (StarSubalgebra.inclusion (relativeCommutant_le hS i L)).comp
        (StarSubalgebra.inclusion (relComm_eq_relativeCommutant S i (i + L)).le) :=
  rfl

end Published2.Links.TunnelRow
