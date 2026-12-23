/-
The endomorphisms of a row of upward points in the framed HOMFLY-PT skein category over a field.
-/
import Canon.Homfly.SkeinCategory
import Canon.Lemmas.BraidRep.Basic

/-!
# Endomorphisms of a row of upward points

Over a field the skein category `Homfly.SkeinCategory` gives another form of the skein algebra of
oriented `n`-tangles, as the algebra of endomorphisms of a row of `n` upward points.

## Main definitions

* `Published2.MortonTraczyk.TangleAlgebra`: this algebra, the target of
  `Published2.MortonTraczyk.toTangles`.
* `Published2.MortonTraczyk.TangleAlgebra.ofBraid`: the class of a braid.
-/

open CategoryTheory

universe w

noncomputable section

/-- The upward point, as an object of the framed HOMFLY skein category with the relations
`x⁻¹ L₊ - x L₋ = z L₀`, a positive kink is `x v⁻¹`, a trivial circle is `(v⁻¹ - v) / z`. -/
abbrev MixedLemmas.Homfly.upPoint {K : Type w} [Field K] (x v : Kˣ) (z : K) :
    Homfly.SkeinCategory K x v z (((↑v⁻¹ : K) - v) / z) :=
  Homfly.SkeinCategory.obj x v z (((↑v⁻¹ : K) - v) / z) [false]

namespace Published2.MortonTraczyk

open MixedLemmas.Homfly (upPoint)

/-- The algebra of endomorphisms of a row of `n` upward points in the skein category over the field
`K`. -/
def TangleAlgebra (K : Type w) [Field K] (x v : Kˣ) (z : K) (n : ℕ) : Type w :=
  End (BraidRep.tensorPow (upPoint x v z) n)
deriving Ring, Algebra K

/-- The class of a braid, as a homomorphism of monoids. -/
def TangleAlgebra.ofBraid {K : Type w} [Field K] (x v : Kˣ) (z : K) {n : ℕ} :
    Braid.BraidGroup n →* TangleAlgebra K x v z n where
  toFun b := End.of (BraidRep.rep (upPoint x v z) n b).hom
  map_one' := by rw [map_one]; rfl
  map_mul' a b := by rw [map_mul]; rfl

end Published2.MortonTraczyk

end
