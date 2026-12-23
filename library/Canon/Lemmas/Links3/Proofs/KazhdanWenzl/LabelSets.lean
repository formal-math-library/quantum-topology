import Canon.Lemmas.KazhdanWenzl.BCD.Symmetry.Galois

/-!
# The label sets of the orthogonal and symplectic fusion categories

`TubaWenzl.labelSet o o' N M` bounds the boxes of a Young diagram in its first column, or in its
first two columns if `o` holds, by `N`, and those in its first row, or in its first two rows if
`o'` holds, by `M`.  So one formula gives the label sets of the orthogonal, the ortho-symplectic and
the symplectic fusion categories, and the transposed ortho-symplectic one.

## Main results

* `Published3.Links.tubaWenzl_labelSet_eq`: the four cases.
-/

namespace Published3.Links

open TubaWenzl YoungDiagram

/-- **The label sets agree.**  With two columns and two rows bounded, `TubaWenzl.labelSet` is the
orthogonal label set, with two columns and one row the ortho-symplectic one, with one column and one
row the symplectic one, and with one column and two rows it consists of the transposes of the
ortho-symplectic labels for the exchanged bounds. -/
theorem tubaWenzl_labelSet_eq (N M : ℕ) :
    labelSet true true N M = orthogonalLabels N M ∧
      labelSet true false N M = orthoSymplecticLabels N M ∧
        labelSet false false N M = symplecticLabels N M ∧
          labelSet false true N M = transpose '' orthoSymplecticLabels M N :=
  ⟨labelSet_true_true N M, labelSet_true_false N M, labelSet_false_false N M,
    labelSet_false_true N M⟩

end Published3.Links
