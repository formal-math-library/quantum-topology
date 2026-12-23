/-
Combinations of struts given by weights of unordered pairs and by matrices.
-/
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianWick

/-!
# Struts of a weight and struts of a matrix

A weight of the unordered pairs of colours is a symmetric matrix, and the two combinations of struts
`DiagramSpace.quadStruts` and `DiagramSpace.strutsOfMatrix` agree on it.

## Main results

* `Published3.Links.quadStruts_eq_strutsOfMatrix`: the combination of a weight is that of its
  symmetric matrix.
* `Published3.Links.strutsOfMatrix_eq_quadStruts`: every symmetric matrix is reached in this way.
-/

universe u

namespace Published3.Links

open FiniteTypeFoundations FiniteTypeFoundations.DiagramSpace

variable {k : Type u} [CommRing k] {S : Type} [Fintype S]

/-- The combination of struts of a weight `w` of the unordered pairs of colours is that of the
symmetric matrix with the entries `w {i, j}`. -/
theorem quadStruts_eq_strutsOfMatrix (w : Sym2 S → k) :
    quadStruts w = strutsOfMatrix k (.of fun i j => w s(i, j)) :=
  rfl

/-- The combination of struts of a symmetric matrix is that of the weight of the unordered pairs of
colours given by its entries. -/
theorem strutsOfMatrix_eq_quadStruts {A : Matrix S S k} (hA : A.IsSymm) :
    strutsOfMatrix k A = quadStruts (Sym2.lift ⟨A, fun i j => hA.apply j i⟩) :=
  rfl

end Published3.Links
