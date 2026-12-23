/-
The calculus of wirings and their locality, for every `n`.
-/
import Canon.Lemmas.KhovanovRozansky.Moves.Contract
import Canon.Lemmas.KhovanovRozansky.Moves.LocalInner
import Canon.Lemmas.KhovanovRozansky.Moves.Locality
import Canon.Lemmas.KhovanovRozansky.Moves.Loop

/-!
# The calculus of wirings holds

The reductions of the Reidemeister moves on diagrams to moves on small wirings are written for
an `n` with two properties: the calculus of wirings (`KhovanovRozansky.WiringCalculus n`: the
order of the factors and the names of the variables do not matter, arcs may be contracted, an
arc from a variable to itself is a circle) and locality (`KhovanovRozansky.WiringLocality n`: a
part of a wiring may be replaced by one with an equivalent complex over the interface).  Each
statement is proved in a file of its own; here they are put together, for every `n`.
-/

open MatrixFactorization

namespace KhovanovRozansky

/-- The calculus of wirings holds for every `n`. -/
theorem wiringCalculus (n : ℕ) : WiringCalculus n :=
  ⟨complexEquiv_wiringComplex_of_perm, complexEquiv_wiringComplex_map_equiv,
    complexEquiv_wiringComplex_contract, complexEquiv_wiringComplex_contract',
    complexEquiv_wiringComplex_loop⟩

/-- Locality of the complexes of wirings holds for every `n`. -/
theorem wiringLocality (n : ℕ) : WiringLocality n :=
  complexEquiv_wiringComplex_of_local

end KhovanovRozansky
