/-
The moves on the dart wirings of tangle diagrams, from three moves on small wirings.
-/
import Canon.Lemmas.KhovanovRozansky.Moves.Assembly
import Canon.Lemmas.KhovanovRozansky.Moves.Bigon
import Canon.Lemmas.KhovanovRozansky.Moves.Calculus
import Canon.Lemmas.KhovanovRozansky.Moves.CurlGlobal
import Canon.Lemmas.KhovanovRozansky.Moves.CurlWiring
import Canon.Lemmas.KhovanovRozansky.Moves.Erase
import Canon.Lemmas.KhovanovRozansky.Moves.Marks
import Canon.Lemmas.KhovanovRozansky.Moves.RelabelCarrying
import Canon.Lemmas.KhovanovRozansky.Moves.TriangleGlobal

/-!
# The moves on dart wirings from the moves on small wirings

The invariance of the complex of a tangle diagram is derived in `Moves/Assembly.lean` from six
properties of the complexes of dart wirings, `KhovanovRozansky.DartMoves n`.  Here they are
reduced to three statements about wirings with a few numbered variables:

* move II for two strands with the same direction, `KhovanovRozansky.WiringBigonParallel n`;
* move II for two strands with opposite directions, `KhovanovRozansky.WiringBigonAntiparallel n`;
* move III for three strands with the same direction lying in three layers,
  `KhovanovRozansky.WiringBraidMixed n` (by `KhovanovRozansky.WiringCalculus.wiringBraidMixed`
  it follows from move II for strands with the same direction and the case in which the three
  crossings have one sign).

The calculus of wirings, locality, the symmetry of a crossing and move I are proved for every
`n`; the marks, the erased crossings and the relabellings need the calculus alone; move I on a
diagram is locality and move I on a wiring; move II on a diagram is locality and one of the two
moves II on wirings, in one of two positions; move III on a diagram is locality and move III for
the local wiring of a triangle, which follows from the braid relation for three strands in three
layers when the sides of the triangle are not directed around it, and from that relation and
move II for strands with opposite directions when they are.
-/

open MatrixFactorization

namespace KhovanovRozansky

variable {n : ℕ}

/-- **The moves on dart wirings from the moves on small wirings.**  Move II for two strands with
the same direction and with opposite directions and move III for three strands with the same
direction lying in three layers, on wirings with numbered variables, give the six properties of
the complexes of dart wirings from which the invariance of the complex of a tangle diagram
follows. -/
theorem DartMoves.of_local (hIIa : WiringBigonParallel n) (hIIb : WiringBigonAntiparallel n)
    (hIII : WiringBraidMixed n) : DartMoves n where
  marks := (wiringCalculus n).complexEquiv_strict_dartComplex
  erase o o' cs hcs h ε hε :=
    (wiringCalculus n).complexEquiv_dartComplex_of_erasesCarrying o o' cs hcs h ε hε
  iso o o' h ε _ := (wiringCalculus n).complexEquiv_dartComplex_of_isoCarrying o o' h ε
  curl D o ε hε c j h :=
    (wiringCalculus n).complexEquiv_dartComplex_curl (wiringLocality n) (wiringCalculus n).curl
      D o ε hε c j h
  bigon D o ε hε x y hxy h₁ h₂ hover :=
    (wiringCalculus n).complexEquiv_dartComplex_bigon (wiringLocality n) D o ε hε hIIa hIIb
      x y hxy h₁ h₂ hover
  triangle D o ε hε x y z hxy hyz hxz h₁ h₂ h₃ hx hz o' ho' :=
    (wiringCalculus n).complexEquiv_dartComplex_flipTriangle (wiringLocality n) hIIb hIII
      D o ε hε x y z hxy hyz hxz h₁ h₂ h₃ hx hz o' ho'

end KhovanovRozansky
