import Canon.FiniteTypeFoundations.ComplexVolume
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.RogersCertificate

/-!
# Multiples of the extended Rogers dilogarithm

The proofs on the Kashaev invariants of small knots add multiples of the extended Rogers
dilogarithm of flattenings, as complex numbers.

* `Published3.Links.ExtendedRogers.mk_value_eq`: modulo `π²` each entry is the multiple of the
  official extended Rogers dilogarithm.
-/

open scoped Real

namespace Published3.Links.ExtendedRogers

open VolumeConjecture.Expansion

/-- **Entries.**  The value of an entry `(c; z, p, q)` is, modulo `π²`, the multiple by `c` of the
extended Rogers dilogarithm of the flattening `(z; p, q)`. -/
theorem mk_value_eq {m : ℕ} {z : Fin m → ℂ} {F : FlattenedBloch.Flattening} {e : RogersEntry m}
    (hz : F.z.1 = z e.point) (hp : F.p = e.p) (hq : F.q = e.q) :
    (e.value z : ℂ ⧸ AddSubgroup.zmultiples ((π : ℂ) ^ 2)) =
      e.coeff • FiniteTypeFoundations.extendedRogers F := by
  rw [RogersEntry.value_eq hz hp hq, ← zsmul_eq_mul, QuotientAddGroup.mk_zsmul, rogersTerm,
    add_comm ((F.p : ℂ) * _)]
  rfl

end Published3.Links.ExtendedRogers
