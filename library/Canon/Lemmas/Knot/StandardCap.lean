/-
Every knot in Euclidean 3-space is isotopic to one in standard cap position.
-/
import Canon.Lemmas.Knot.StandardCap.Conformal
import Canon.Lemmas.Knot.StandardCap.Segment

/-!
# The standard cap position of a knot

Every knot in `ℝ³` is isotopic to a knot whose half on the side `x ≥ 0` is half of the unit
circle of the plane `z = 0`, with its standard parametrisation, and whose other half lies in the
open half-space `x < 0` (`Knot.exists_isotopic_standardCap`).  Two knots in this position, one of
them turned by a half turn about the `z`-axis, can be joined along the plane `x = 0`; this is how
connected sums are shown to exist and the unknot to be a unit for them.

The proof combines three steps: a knot is isotopic to one that runs along a segment of the
`y`-axis and lies in `x ≤ 0` (`Knot.exists_isotopic_segment`); the parameter is straightened along
the segment (`Knot.StandardCap.exists_isotopic_tanSegment`); a special conformal map bends the
segment to half of the unit circle (`Knot.StandardCap.exists_isotopic_capMap`).
-/

open scoped Manifold

namespace Knot

/-- **Standard cap position.**  Every knot `K` in `ℝ³` is isotopic to a knot `k` which agrees with
the round unknot `t ↦ (cos t, sin t, 0)` for the parameters `|t| < π / 2 + ε`, for some `ε > 0`,
and lies in the open half-space `x < 0` for `π / 2 < t < 3π / 2`. -/
theorem exists_isotopic_standardCap
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (ε : ℝ),
      0 < ε ∧ k.IsotopicB K ∧ (∀ t, |t| < Real.pi / 2 + ε → k 0 t = unknot 0 t) ∧
        ∀ t, Real.pi / 2 < t → t < 3 * Real.pi / 2 → (k 0 t) 0 < 0 := by
  obtain ⟨k₀, a, b, hiso, ha, hb, hab, hseg, hmono, -, hya, hyb, hout, hleft⟩ :=
    exists_isotopic_segment K
  obtain ⟨k, ε, hε, hiso', h1, h2⟩ := StandardCap.exists_standardCap_of_segment k₀
    (ha.trans hb) hab hseg hmono hya hyb hout hleft
  exact ⟨k, ε, hε, hiso'.trans hiso, h1, h2⟩

end Knot
