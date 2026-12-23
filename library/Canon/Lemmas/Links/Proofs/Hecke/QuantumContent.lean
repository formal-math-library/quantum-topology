import Canon.Lemmas.Hecke.Seminormal.Module
import Canon.Lemmas.Links.Hecke.SeminormalQInt
import Canon.Published.Hecke.QuantumContent

/-!
# Quantum contents of cells

The seminormal forms of the Hecke algebras of type `A` are built with the quantum integers of the
contents of the cells, `HeckeAlgebraB.Seminormal.wt`.

## Main result

* `Published.Links.QuantumContent.wt_eq_quantumContent`: they are the quantum contents
  `Published.Hecke.quantumContent`.
-/

namespace Published.Links.QuantumContent

/-- The weight `HeckeAlgebraB.Seminormal.wt` of a cell is its quantum content
`Published.Hecke.quantumContent`, for all field elements and all cells. -/
theorem wt_eq_quantumContent {K : Type*} [Field K] (q : K) (c : ℕ × ℕ) :
    HeckeAlgebraB.Seminormal.wt q c = Hecke.quantumContent q c :=
  SeminormalQInt.qInt_eq_quantumInteger q _

end Published.Links.QuantumContent
