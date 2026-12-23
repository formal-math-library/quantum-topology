/-
The shapes of the certified ideal tetrahedra and the official shape parameter.
-/
import Canon.Geometry.Hyperbolic.TetrahedronShape
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CellCusps
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.FlatteningCertificate

/-!
# The shape parameter of an ordered ideal tetrahedron

The vertices of an ideal tetrahedron are given by vectors of `ℂ²`. The cross ratio of four vectors
is the official shape parameter of the points at infinity of the vectors. So the shape
`VolumeConjecture.Expansion.GluingData.flatShape` of a tetrahedron with ordered vertices `0`, `1`,
`2`, `3` is the official shape parameter of the vertices `0`, `1`, `3`, `2`.

## Main statements

* `Published2.Links.VolumeConjecture.shapeParameter_vectorPoint`: the shape parameter as a cross
  ratio of vectors.
* `Published2.Links.VolumeConjecture.fracValue_flatShape`: the shapes of valid data.
-/

open Canon.IdealTetrahedron VolumeConjecture.Expansion
open scoped OnePoint

namespace Published2.Links.VolumeConjecture

/-- The official shape parameter of the points at infinity of four vectors is the cross ratio of
the vectors, if no two of the points are equal. -/
theorem shapeParameter_vectorPoint {v : Fin 4 → Fin 2 → ℂ}
    (h : ∀ j k, j ≠ k → vecDet (v j) (v k) ≠ 0) :
    UpperHalfSpace.shapeParameter (vectorPoint (v 0)) (vectorPoint (v 1)) (vectorPoint (v 2))
      (vectorPoint (v 3)) = crossRatio (v 0) (v 1) (v 2) (v 3) := by
  have hinf : ∀ j, v j 1 = 0 → vectorPoint (v j) = ∞ := fun j hj => if_pos hj
  have hfin : ∀ j, v j 1 ≠ 0 → vectorPoint (v j) = ((v j 0 / v j 1 : ℂ) : OnePoint ℂ) :=
    fun j hj => if_neg hj
  have hone : ∀ j, v j 1 = 0 → v j 0 ≠ 0 ∧ ∀ k, k ≠ j → v k 1 ≠ 0 := fun j hj =>
    ⟨fun h0 => h j (j + 1) (by simp) (by simp [vecDet, hj, h0]),
      fun k hk hk' => h k j hk (by simp [vecDet, hj, hk'])⟩
  have hsub : ∀ j k, v j 1 ≠ 0 → v k 1 ≠ 0 →
      v k 0 / v k 1 - v j 0 / v j 1 = -vecDet (v j) (v k) / (v j 1 * v k 1) := by
    intro j k hj hk
    rw [div_sub_div _ _ hk hj, vecDet, mul_comm (v k 1)]
    ring
  have h02 := h 0 2 (by decide)
  have h13 := h 1 3 (by decide)
  have h12 := h 1 2 (by decide)
  have h03 := h 0 3 (by decide)
  by_cases h0 : v 0 1 = 0
  · obtain ⟨h00, hk⟩ := hone 0 h0
    have h1 := hk 1 (by decide)
    have h2 := hk 2 (by decide)
    have h3 := hk 3 (by decide)
    have e2 : vecDet (v 0) (v 2) = v 0 0 * v 2 1 := by simp [vecDet, h0]
    have e3 : vecDet (v 0) (v 3) = v 0 0 * v 3 1 := by simp [vecDet, h0]
    rw [hinf 0 h0, hfin 1 h1, hfin 2 h2, hfin 3 h3]
    simp only [UpperHalfSpace.shapeParameter, crossRatio, e2, e3, hsub _ _ h1 h2, hsub _ _ h1 h3]
    field_simp
  by_cases h1 : v 1 1 = 0
  · obtain ⟨h10, hk⟩ := hone 1 h1
    have h2 := hk 2 (by decide)
    have h3 := hk 3 (by decide)
    have e2 : vecDet (v 1) (v 2) = v 1 0 * v 2 1 := by simp [vecDet, h1]
    have e3 : vecDet (v 1) (v 3) = v 1 0 * v 3 1 := by simp [vecDet, h1]
    rw [hinf 1 h1, hfin 0 h0, hfin 2 h2, hfin 3 h3]
    simp only [UpperHalfSpace.shapeParameter, crossRatio, e2, e3, hsub _ _ h0 h2, hsub _ _ h0 h3]
    field_simp
  by_cases h2 : v 2 1 = 0
  · obtain ⟨h20, hk⟩ := hone 2 h2
    have h3 := hk 3 (by decide)
    have e0 : vecDet (v 0) (v 2) = -(v 0 1 * v 2 0) := by simp [vecDet, h2]
    have e1 : vecDet (v 1) (v 2) = -(v 1 1 * v 2 0) := by simp [vecDet, h2]
    rw [hinf 2 h2, hfin 0 h0, hfin 1 h1, hfin 3 h3]
    simp only [UpperHalfSpace.shapeParameter, crossRatio, e0, e1, hsub _ _ h0 h3, hsub _ _ h1 h3]
    field_simp
  by_cases h3 : v 3 1 = 0
  · obtain ⟨h30, -⟩ := hone 3 h3
    have e0 : vecDet (v 0) (v 3) = -(v 0 1 * v 3 0) := by simp [vecDet, h3]
    have e1 : vecDet (v 1) (v 3) = -(v 1 1 * v 3 0) := by simp [vecDet, h3]
    rw [hinf 3 h3, hfin 0 h0, hfin 1 h1, hfin 2 h2]
    simp only [UpperHalfSpace.shapeParameter, crossRatio, e0, e1, hsub _ _ h0 h2, hsub _ _ h1 h2]
    field_simp
  rw [hfin 0 h0, hfin 1 h1, hfin 2 h2, hfin 3 h3]
  simp only [UpperHalfSpace.shapeParameter, crossRatio, hsub _ _ h0 h2, hsub _ _ h1 h2,
    hsub _ _ h0 h3, hsub _ _ h1 h3]
  field_simp

/-- **The shapes agree**: for valid data the shape of an ordered tetrahedron is the official shape
parameter of its vertices at the edge of the first two, with the last two exchanged. -/
theorem fracValue_flatShape {n : ℕ} {G : GluingData n} (hG : G.IsValid) {u : ℂ}
    (hu : G.root.IsRoot u) (rank : Fin n → Fin 4 → Fin 4) (i : Fin n) :
    let p k := vectorPoint
      (orderedVertices (G.gluing u) (fun i => (GluingData.rankPerm rank i).symm) i k)
    fracValue u (G.flatShape rank i) = UpperHalfSpace.shapeParameter (p 0) (p 1) (p 3) (p 2) := by
  intro p
  have hv := isIndependent_orderedVertices (hG.isMatched hu)
    (fun i => (GluingData.rankPerm rank i).symm) i
  refine Eq.trans ?_ (shapeParameter_vectorPoint (v := fun j => orderedVertices (G.gluing u)
    (fun i => (GluingData.rankPerm rank i).symm) i (Equiv.swap 2 3 j)) fun j k hjk =>
      vecDet_ne_zero hv ((Equiv.swap 2 3).injective.ne hjk)).symm
  simp only [fracValue, GluingData.flatShape, hu.coeffValue_mulElt,
    GluingData.coeffValue_positionDet hu, crossRatio]
  exact congrArg _ (mul_comm _ _)

end Published2.Links.VolumeConjecture
