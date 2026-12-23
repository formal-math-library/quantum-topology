import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.Triangle.PlaneSym

/-!
# The plane triangle in the first symmetric product

## Main results

* `Published2.TriangleDomain.isWhitneyTriangle_symDisk`: the triangle with the vertices `0`, `i` and
  `1` is a Whitney triangle of the first symmetric product of the plane.
-/

namespace Published2.TriangleDomain

open FloerAnalysis HeegaardFloer PlaneTriangle TriangleModel

/-- The plane triangle as a Whitney triangle of the first symmetric product. -/
theorem isWhitneyTriangle_symDisk :
    IsWhitneyTriangle (torus (single horizontal)) (torus (single vertical)) (torus (single oblique))
      (pt 0) (pt Complex.I) (pt 1) (symDisk triangleDisk) := by
  obtain ⟨h0, h1, hI⟩ := triangleMap_corners
  have h : ∀ {A : Set ℂ} z, triangleDisk z ∈ A → symDisk triangleDisk z ∈ torus (single A) :=
    fun z hz => by
    rw [symDisk_apply]
    exact (mk_mem_torus_single_iff _).2 hz
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz a =>
    h z ((triangleDisk_mem z hz).1 a),
    fun z hz a b => h z ((triangleDisk_mem z hz).2.2 a b), fun z hz a b =>
      h z ((triangleDisk_mem z hz).2.1 a b)⟩
  · rw [symDisk_apply, triangleDisk_apply, hz, h0]
  · rw [symDisk_apply, triangleDisk_apply, hz, hI]
  · rw [symDisk_apply, triangleDisk_apply, hz, h1]

end Published2.TriangleDomain
