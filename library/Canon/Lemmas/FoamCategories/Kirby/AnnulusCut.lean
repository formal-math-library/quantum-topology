import Canon.BarNatan.PlanarComposition
import Canon.Lemmas.BarNatan.DottedSpan

/-!
# Disks with one dot

The disks bounded by the circles of the boundary curve of two smoothings, with one dot on the
circle through a given port: the terms of neck cutting on an annulus between two such circles.

## Main definitions

* `FoamCat.disksDotAt`: these disks.
-/

namespace FoamCat

open BarNatan BarNatan.DottedCobordism

variable {k : ℕ}

/-- The disks bounded by the circles of the boundary curve, with one dot on the circle through
the port `x`. -/
def disksDotAt (O O' : Smoothing k) (x : Port O O') : DottedCobordism O O' :=
  disks O O' (fun z => if O.OnCircle O' x z then 1 else 0) fun _ _ h =>
    if_congr ⟨fun h' => O.onCircle_trans O' h' h,
      fun h' => O.onCircle_trans O' h' (O.onCircle_symm O' h)⟩ rfl rfl

end FoamCat
