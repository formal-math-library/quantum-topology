import Canon.Lemmas.Hyperbolic.CuspLink.Piercing
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.CrossRatio
import Canon.RingTheory.KTheory.PreBloch
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Cross-ratios of homogeneous vectors

Two proofs take the cross-ratio of four points of the Riemann sphere from vectors of homogeneous
coordinates: `Canon.IdealTetrahedron.crossRatio` for functions on two indices and `PlanarPolygon.cr`
for pairs.  Both are the official cross-ratio `PreBloch.crossRatio` of the four points, with the
first two points exchanged, for all nonzero vectors.

## Main results

* `Published2.Links.CrossRatio.crossRatio_eq`: the cross-ratio seen from the vertices of an ideal
  tetrahedron.
* `Published2.Links.CrossRatio.cr_eq`: the cross-ratio of two pairs of points.
-/

open Canon.IdealTetrahedron

namespace Published2.Links.CrossRatio

/-- The point of the Riemann sphere with given homogeneous coordinates. -/
noncomputable def point (v : Fin 2 → ℂ) (hv : v ≠ 0) : OnePoint ℂ :=
  (OnePoint.equivProjectivization ℂ).symm (.mk ℂ v hv)

/-- A nonzero vector is a nonzero multiple of the coordinates that the official cross-ratio takes
for its point. -/
theorem exists_eq_smul_coord (v : Fin 2 → ℂ) (hv : v ≠ 0) : ∃ s : ℂ, s ≠ 0 ∧
    v 0 = s * (PreBloch.coord (point v hv)).1 ∧ v 1 = s * (PreBloch.coord (point v hv)).2 := by
  rw [point, OnePoint.equivProjectivization_symm_apply_mk]
  by_cases h : v 1 = 0
  · refine ⟨v 0, fun h0 => hv ?_, by simp [h, PreBloch.coord], by simp [h, PreBloch.coord]⟩
    ext i
    fin_cases i <;> assumption
  · exact ⟨v 1, h, by simp [h, PreBloch.coord], by simp [h, PreBloch.coord]⟩

/-- The cross-ratio that the proofs take of the vectors `a, b, c, d`, seen from the first two, is
the official cross-ratio of the points `b, a, c, d` of the Riemann sphere. -/
theorem crossRatio_eq {a b c d : Fin 2 → ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    crossRatio a b c d =
      PreBloch.crossRatio (point b hb) (point a ha) (point c hc) (point d hd) := by
  obtain ⟨s, hs, a0, a1⟩ := exists_eq_smul_coord a ha
  obtain ⟨t, ht, b0, b1⟩ := exists_eq_smul_coord b hb
  obtain ⟨u, hu, c0, c1⟩ := exists_eq_smul_coord c hc
  obtain ⟨w, hw, d0, d1⟩ := exists_eq_smul_coord d hd
  simp only [crossRatio, vecDet, PreBloch.crossRatio, PreBloch.det, a0, a1, b0, b1, c0, c1, d0, d1]
  refine Eq.trans ?_ (mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero hs ht) (mul_ne_zero hu hw)))
  congr 1 <;> ring

/-- The cross-ratio that the proofs take of two pairs of points, given by homogeneous vectors
`p, q` and `a, b`, is the official cross-ratio of the points `q, p, a, b` of the Riemann sphere. -/
theorem cr_eq {p q a b : ℂ × ℂ} (hp : ![p.1, p.2] ≠ 0) (hq : ![q.1, q.2] ≠ 0)
    (ha : ![a.1, a.2] ≠ 0) (hb : ![b.1, b.2] ≠ 0) :
    PlanarPolygon.cr p q a b =
      PreBloch.crossRatio (point _ hq) (point _ hp) (point _ ha) (point _ hb) := by
  rw [← crossRatio_eq hp hq ha hb, crossRatio, mul_comm (vecDet ![q.1, q.2] ![a.1, a.2])]
  rfl

end Published2.Links.CrossRatio
