import Canon.Lemmas.Hecke.Seminormal.MatrixUnits
import Canon.Lemmas.Links.Hecke.SeminormalRepresentation

/-!
# The seminormal representations of Young diagrams

To a Young diagram `μ` with `m` cells and a generic parameter `q` belongs Young's seminormal
representation of the Hecke algebra on `m` strands. It is `HeckeAlgebraB.Seminormal.yrep`, for the
quadratic relation `(T - q) (T + 1) = 0`, and the case of the diagram `μ` of the representation
`Published.Hecke.seminormalRepresentation`, which is defined for all skew diagrams and for the
relation `(T - s q) (T + s) = 0` with any unit `s`.

## Main results

* `Published.Links.SeminormalYoung.yrep_tableauEquiv`: the two representations agree for `s = 1`.
* `Published.Links.SeminormalYoung.smul_yrep_tableauEquiv`: for every `s` the generators of the
  second act as `s` times those of the first.
-/

open HeckeAlgebraB.Seminormal

namespace Published.Links.SeminormalYoung

open SeminormalRepresentation

variable {k : Type*} [Field k] {q : k} {m : ℕ}

/-- **Young's seminormal representation.** For a Young diagram `μ` with `m` cells the representation
`HeckeAlgebraB.Seminormal.yrep` is the representation `Published.Hecke.seminormalRepresentation` of
the diagram `μ` for `s = 1`: the isomorphism `tableauEquiv` of the vector spaces, which takes every
standard tableau to itself, commutes with the action of every element of the Hecke algebra. -/
theorem yrep_tableauEquiv (hq : IsGeneric q) (μ : YD m) (x : HeckeAlgebraB k (q - 1) q m)
    (v : Young.StandardTableau μ.1.cells m →₀ k) :
    yrep hq μ x (tableauEquiv μ.1.isLowerSet.ordConnected v) =
      tableauEquiv μ.1.isLowerSet.ordConnected (Hecke.seminormalRepresentation (s := 1)
        ((SeminormalQInt.isGeneric_iff q).1 hq) (by simp) (by simp) μ.1.cells
        μ.1.isLowerSet.ordConnected m x v) :=
  rep_tableauEquiv hq _ x v

/-- For a Young diagram `μ` with `m` cells and any unit `s`, a generator acts in the representation
`Published.Hecke.seminormalRepresentation` of the Hecke algebra with the quadratic relation
`(T - s q) (T + s) = 0` as `s` times the generator with the same index in the representation
`HeckeAlgebraB.Seminormal.yrep`. -/
theorem smul_yrep_tableauEquiv {a b : k} {s : kˣ} (hq : IsGeneric q) (ha : a = s * (q - 1))
    (hb : b = s ^ 2 * q) (μ : YD m) (i : Fin (m - 1))
    (v : Young.StandardTableau μ.1.cells m →₀ k) :
    (s : k) • yrep hq μ (HeckeAlgebraB.T (q - 1) q i)
        (tableauEquiv μ.1.isLowerSet.ordConnected v) =
      tableauEquiv μ.1.isLowerSet.ordConnected (Hecke.seminormalRepresentation
        ((SeminormalQInt.isGeneric_iff q).1 hq) ha hb μ.1.cells μ.1.isLowerSet.ordConnected m
        (HeckeAlgebraB.T a b i) v) :=
  smul_rep_tableauEquiv hq ha hb _ i v

end Published.Links.SeminormalYoung
