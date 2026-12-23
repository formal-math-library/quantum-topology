import Canon.Lemmas.LinkPoly.JonesExactValues
import Canon.Lemmas.LinkPoly.JonesParity

/-!
# The value of the Jones polynomial under a ring map that changes the sign of the variable

A ring homomorphism carries the value of the Jones polynomial at a unit `s` to its value at the
image of `s`. When the image of `s` is `± s'`, the value at it is `(±1) ^ (k - 1)` times the
value at `s'`, where `k` is the number of components of the diagram: the Jones polynomial of a
link with `k` components only contains powers of `t ^ (1 / 2)` of the parity of `k - 1`
(`JonesCounting.map_eval₂_jones_of_map_eq`).
-/

namespace JonesCounting

open LinkPoly Diagram

/-- A ring homomorphism `φ` that sends a unit `s` to `σ * s'`, for a sign `σ` and a unit `s'`,
sends the value at `s` of the Jones polynomial of an oriented diagram with `k ≥ 1` components to
`σ ^ (k - 1)` times its value at `s'`. -/
theorem map_eval₂_jones_of_map_eq {K K' : Type*} [CommRing K] [CommRing K'] (φ : K →+* K')
    (s : Kˣ) (s' : K'ˣ) (σ : ℤˣ) (hφ : φ s = ((σ : ℤ) : K') * s') (D : PD) (o : D.Orientation)
    (hk : 0 < D.numComponentsB) :
    φ (LaurentPolynomial.eval₂ (Int.castRingHom K) s (jones D o)) =
      ((σ : ℤ) : K') ^ (D.numComponentsB - 1) *
        LaurentPolynomial.eval₂ (Int.castRingHom K') s' (jones D o) := by
  rw [eval₂_jones_eq_jonesAt, eval₂_jones_eq_jonesAt, map_jonesAt]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · have e : Units.map (φ : K →* K') s = s' := by
      ext
      simpa using hφ
    rw [e, Units.val_one, Int.cast_one, one_pow, one_mul]
  · have e : Units.map (φ : K →* K') s = -s' := by
      ext
      simpa using hφ
    rw [e, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    exact jonesSum_neg s' D.isPlanar hk o

end JonesCounting
