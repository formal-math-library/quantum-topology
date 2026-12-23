/-
The change of colours of open Jacobi diagrams as a linear map.
-/
import Canon.Lemmas.Links2.Proofs.JacobiDiagrams.OpenSpace

/-!
# Changing the colours of open diagrams

The linear map `Canon.FiniteType.OpenJacobiSpace.mapColour` of the proofs changes the colours of
open diagrams along a map of colours.  In the official algebra of coloured diagrams, which contains
the open diagrams of the proofs, it is the official change of colours.

## Main results

* `Published2.Links.JacobiDiagrams.ofOpen_mapColour`: the two changes of colours agree.
* `Published2.Links.JacobiDiagrams.mapColour_eq_iff`: this determines that of the proofs.
-/

open Canon.FiniteType FiniteTypeFoundations

namespace Published2.Links.JacobiDiagrams

universe u

variable {R : Type u} [CommRing R] {C C' : Type}

/-- **The changes of colours agree**: the change of colours along `g` of an open diagram of the
proofs is the official one, for every commutative ring and every map of colours. -/
theorem ofOpen_mapColour (g : C → C') (x : OpenJacobiSpace R C) :
    ofOpen R C' (OpenJacobiSpace.mapColour R g x) = DiagramSpace.recolour R g (ofOpen R C x) :=
  DFunLike.congr_fun (ofOpen_comp_mapColourHom R g) x

/-- The change of colours of the proofs is the restriction of the official one to the open diagrams:
`mapColour R g x` is the only element `y` that stands for the official change of colours of `x`. -/
theorem mapColour_eq_iff (g : C → C') (x : OpenJacobiSpace R C) (y : OpenJacobiSpace R C') :
    OpenJacobiSpace.mapColour R g x = y ↔
      DiagramSpace.recolour R g (ofOpen R C x) = ofOpen R C' y := by
  rw [← ofOpen_mapColour, (ofOpen_injective R).eq_iff]

end Published2.Links.JacobiDiagrams
