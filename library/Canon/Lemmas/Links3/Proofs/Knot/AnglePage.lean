import Canon.Lemmas.Knot.CrowellMurasugi.Fibred.AnglePage
import Canon.Published3.Knot.OpenBookPage

/-!
# The pages of a complex function on the 3-sphere

The proofs on fibred links use the set `Knot.anglePage Φ z` of the points of the 3-sphere at which a
complex function `Φ` on `ℝ⁴` is a non-negative multiple of `z`. It is the page in the direction `z`
of the open book that the restriction of `Φ` to the sphere defines.
-/

open Metric

namespace Published3.Links.AnglePage

/-- **The pages agree.** -/
theorem anglePage_eq_openBookPage (Φ : EuclideanSpace ℝ (Fin 4) → ℂ) (z : Circle) :
    Knot.anglePage Φ z =
      openBookPage (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => Φ x) z := by
  ext x
  rw [Knot.mem_anglePage_iff]
  constructor
  · rintro ⟨r, hr, h⟩
    change Φ x = ‖Φ x‖ * z
    rw [h, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr, Complex.real_smul]
  · exact fun h => ⟨‖Φ x‖, norm_nonneg _, h.trans Complex.real_smul.symm⟩

end Published3.Links.AnglePage
