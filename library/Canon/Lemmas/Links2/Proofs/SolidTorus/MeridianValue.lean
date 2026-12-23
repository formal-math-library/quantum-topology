/-
The eigenvalue of a meridian of a coloured core in the proofs is the official scalar of the colour.
-/
import Canon.Other.Proofs.Lemmas.Skein.Slide.CoreMeridianValue
import Canon.QuantumRep.Colour

/-!
# The eigenvalues of a meridian

The proofs take the eigenvalue of a meridian about a core of colour `n` for a unit of a commutative
ring, the library takes it in a field. In a field the two are equal, and every map from the ring to
a field sends the one to the other.

## Main statements

* `Published2.Links.SolidTorus.meridianValue_eq`, `Published2.Links.SolidTorus.map_meridianValue`
-/

namespace Published2.Links.SolidTorus

variable {R K : Type*} [CommRing R] [Field K]

/-- A map `f` from a commutative ring to a field sends the eigenvalue of a meridian at the parameter
`A` to the official scalar at the parameter `f A`. -/
theorem map_meridianValue (f : R →+* K) (A : Rˣ) (n : ℕ) :
    f (Canon.SolidTorus.meridianValue A n) = QuantumRep.peripheralValue (f A) n := by
  have h (m : ℤ) : f ((A ^ m : Rˣ) : R) = f A ^ m := by
    change ((Units.map (f : R →* K) (A ^ m) : Kˣ) : K) = _
    rw [map_zpow, Units.val_zpow_eq_zpow_val]
    rfl
  rw [Canon.SolidTorus.meridianValue, QuantumRep.peripheralValue, map_sub, map_neg, h, h, zpow_neg,
    neg_add, ← sub_eq_add_neg, inv_pow]
  norm_cast

/-- In a field the eigenvalue of a meridian on the colour `n` is the official scalar of `n`. -/
theorem meridianValue_eq (A : Kˣ) (n : ℕ) :
    Canon.SolidTorus.meridianValue A n = QuantumRep.peripheralValue (A : K) n :=
  map_meridianValue (RingHom.id K) A n

end Published2.Links.SolidTorus
