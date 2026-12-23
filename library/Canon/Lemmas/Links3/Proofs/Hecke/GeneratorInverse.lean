import Canon.Hecke.BraidHom
import Canon.Lemmas.Hecke.MeridianTrace

/-!
# Inverses of the generators of the Hecke algebra

For invertible `b` the element `b⁻¹ (g - a)` is the inverse of a generator `g` of the Hecke
algebra. It is the image of the inverse of an Artin generator of the braid group.

## Main results

* `Published3.Links.genInv_eq_braidHom`
-/

namespace Published3.Links

open HeckeAlgebraB Braid.BraidGroup

/-- The inverse of the `i`-th generator of the Hecke algebra is the image of the inverse of the
`i`-th Artin generator. -/
theorem genInv_eq_braidHom {R : Type*} [CommRing R] {a : R} {b : Rˣ} [Invertible (b : R)] {m : ℕ}
    (i : Fin m) :
    (Induced.genInv m i : HeckeAlgebraB R a (b : R) (m + 1)) =
      braidHom a (b : R) (m + 1) (σ i)⁻¹ := by
  rw [Induced.genInv, Induced.gen_of_lt i.2, ← invOf_units, braidHom, MonoidHom.comp_apply, map_inv,
    braidUnitHom, lift_σ]
  rfl

end Published3.Links
