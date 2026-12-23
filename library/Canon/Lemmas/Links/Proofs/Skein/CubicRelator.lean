import Canon.Lemmas.Skein.CommutatorPresentation
import Canon.Published.Skein.CubicRelator

/-!
# The cubic relator of the skein algebra of the torus

The relator of three elements of an algebra is written once with a family of three elements,
`Published.Skein.cubicRelator`, and once with three separate elements,
`Skein.TorusProductToSum.relator`.

## Main results

* `Published.Links.CubicRelator.relator_eq_cubicRelator`: the two agree.
-/

namespace Published.Links.CubicRelator

variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B]

/-- **The cubic relator.** `Skein.TorusProductToSum.relator z x y w` is
`Published.Skein.cubicRelator z t` for the family `t` of the elements `x`, `y`, `w`. -/
theorem relator_eq_cubicRelator (z : Rˣ) (x y w : B) :
    Skein.TorusProductToSum.relator z x y w = Published.Skein.cubicRelator z ![x, y, w] :=
  Skein.TorusProductToSum.relator_eq z x y w

end Published.Links.CubicRelator
