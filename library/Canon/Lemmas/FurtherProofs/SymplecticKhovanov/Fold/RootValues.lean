/-
The values of a point of the slice at its roots.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.Models
import Canon.Lemmas.FurtherProofs.SeidelSmith.FibreFamily

/-!
# Values at the roots

A point of a fibre of the slice is a polynomial of two by two matrices.  At the roots of its
determinant it has singular values, whose kernels and images are lines.

## Main definitions

* `SeidelSmith.singularMatrices`: the singular matrices that are not zero.
* `SeidelSmith.singularTuples m`: the tuples of `m` such matrices.
* `SeidelSmith.rootValue c Q k`: the value of `Q` at the root of index `k`.
* `SeidelSmith.snakeValue i v k`: the values at two more points next to that of index `i`.
-/

open Matrix SymplecticKhovanov FurtherProofs.SeidelSmith

noncomputable section

namespace SeidelSmith

variable {n : ℕ}

/-- The singular matrices that are not zero. -/
def singularMatrices : Set (Matrix (Fin 2) (Fin 2) ℂ) := {A | A ≠ 0 ∧ A.det = 0}

/-- The tuples of `m` singular matrices that are not zero. -/
def singularTuples (m : ℕ) : Set (Fin m → Matrix (Fin 2) (Fin 2) ℂ) :=
  {v | ∀ k, v k ∈ singularMatrices}

/-- The value of the polynomial of `Q` at the root of index `k`, for the fibre over `c`. -/
def rootValue (c : Fin (2 * n) → ℂ) (Q : Slice n) (k : Fin (2 * n)) : Matrix (Fin 2) (Fin 2) ℂ :=
  value (centred c k) (blockPolynomial Q)

/-- The values at the points of a strand are given to all points of this strand when it turns twice
at the point of index `i`; on its middle part the lines are the orthogonal ones. -/
def snakeValue (i : Fin (2 * n)) (v : Fin (2 * n) → Matrix (Fin 2) (Fin 2) ℂ)
    (k : Fin (2 * (n + 1))) : Matrix (Fin 2) (Fin 2) ℂ :=
  if h : k.val < i.val then v ⟨k, h.trans i.2⟩
  else if k.val = i.val + 1 then (v i).adjugateᴴ
  else if k.val ≤ i.val + 2 then v i
  else v ⟨k.val - 2, by omega⟩

end SeidelSmith
