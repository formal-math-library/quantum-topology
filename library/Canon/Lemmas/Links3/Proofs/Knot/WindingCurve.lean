import Canon.Lemmas.Knot.SolidTorusPattern
import Canon.Published3.Knot.SatelliteConstruction

/-!
# The curve that winds `n` times around the solid torus

Proofs about satellite knots use the simple closed curve `z ↦ (zⁿ, z / 2)` in the solid torus. Its
image is the cable pattern of slope `1 / n`.
-/

namespace Published3.Links

/-- The image of the curve `z ↦ (zⁿ, z / 2)` is the cable pattern of slope `1 / n`. -/
theorem range_windingCurve_eq_cablePattern (n : ℤ) :
    Set.range (Knot.Pattern.windingCurve n) = cablePattern 1 n := by
  simp only [Knot.Pattern.range_windingCurve_eq_setOf, cablePattern, zpow_one]

end Published3.Links
