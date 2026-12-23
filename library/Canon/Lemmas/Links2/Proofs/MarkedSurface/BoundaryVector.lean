/-
Positive boundary vectors of a marked surface: the notion used in the proofs and the official one.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.PointsInto
import Canon.Other.Proofs.Manifold.Surface.Marked
import Canon.Published2.MarkedSurface.BoundaryVector

/-!
# Positive boundary vectors of a marked surface

In the proofs a vector `v` at a boundary point of a marked surface points along the oriented
boundary (`Canon.MarkedSurface.IsPositiveBoundaryVector`) if it is tangent to the boundary and,
followed by the inward unit vector, a positive frame.  Officially
(`Published2.MarkedSurface.IsPositiveBoundaryVector`) an outward vector comes first and `v` second.
These are the same vectors.

## Main results

* `Published2.Links.MarkedSurface.isPositiveBoundaryVector_iff`.
-/

open Module
open scoped Manifold

namespace Published2.Links.MarkedSurface

/-- In an alternating form of two vectors of the plane, a vector with first coordinate `a` followed
by a vector `v` on the second axis counts `-a` times as much as `v` followed by the first unit
vector. -/
private theorem apply_pair {n : ℕ} (h : n = 2) (f : EuclideanSpace ℝ (Fin 2) [⋀^Fin n]→ₗ[ℝ] ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin 2)) (hb : b (Fin.cast h.symm 1) 0 = 0) :
    f b = -b (Fin.cast h.symm 0) 0 *
      f fun i => ![b (Fin.cast h.symm 1), EuclideanSpace.single 0 1] (Fin.cast h i) := by
  subst h
  rw [f.eq_smul_basis_det (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
  simp only [Fin.cast_refl, id_eq] at hb ⊢
  simp [Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply, hb]
  ring

/-- A vector on the second axis of the plane that is not zero is the second vector of a basis whose
first vector is opposite to the first unit vector. -/
private theorem exists_basis {n : ℕ} (h : 2 = n) {v : EuclideanSpace ℝ (Fin 2)} (hv : v 0 = 0)
    (hv' : v 1 ≠ 0) : ∃ b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin 2)),
      b (Fin.cast h 0) = -EuclideanSpace.single 0 1 ∧ b (Fin.cast h 1) = v := by
  subst h
  refine ⟨(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.unitsSMul ![-1, Units.mk0 (v 1) hv'],
    by simp [Basis.unitsSMul_apply], ?_⟩
  ext i
  fin_cases i <;> simp [Basis.unitsSMul_apply, hv]

/-- For every marked surface, at every point, the positive boundary vectors of the proofs are the
official ones. -/
theorem isPositiveBoundaryVector_iff {S : Canon.MarkedSurface} (x : S)
    (v : EuclideanSpace ℝ (Fin 2)) :
    Canon.MarkedSurface.IsPositiveBoundaryVector x v ↔
      Published2.MarkedSurface.IsPositiveBoundaryVector
        (Manifold.Orientation.ofOther S.orientation) x v := by
  have hfr : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have key : ∀ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)),
      b (Fin.cast hfr.symm 0) 0 < 0 → b (Fin.cast hfr.symm 1) = v → v 0 = 0 →
      (Canon.MarkedSurface.IsPositiveFrame x v (EuclideanSpace.single 0 1) ↔
        b.orientation = S.orientation.orient x) := by
    rintro b hb0 rfl hv
    rw [eq_comm, ← Canon.isPositiveFrame_basis_iff]
    refine exists_congr fun f => exists_congr fun hf => and_congr_right fun _ => ?_
    rw [apply_pair hfr f b hv, mul_pos_iff_of_pos_left (neg_pos.2 hb0)]
  constructor
  · rintro ⟨hx, hv, hpos⟩
    have hv1 : v 1 ≠ 0 := fun h1 => by
      obtain ⟨f, -, -, hf⟩ := hpos
      refine hf.ne' (f.map_coord_zero (Fin.cast hfr.symm 0) ?_)
      ext i
      fin_cases i
      exacts [hv, h1]
    obtain ⟨b, hb0, hb1⟩ := exists_basis hfr.symm hv hv1
    have hneg : b (Fin.cast hfr.symm 0) 0 < 0 := by
      rw [hb0]
      simp
    exact ⟨(Manifold.mem_boundaryTangentSpace_iff hx v).2 hv, hfr.symm, b,
      (Manifold.isOutwardPointing_iff_apply_zero_neg x _).2 ⟨hx, hneg⟩, hb1,
      (key b hneg hb1 hv).1 hpos⟩
  · rintro ⟨hv, h, b, hb0, hb1, hbo⟩
    obtain ⟨hx, hb0⟩ := (Manifold.isOutwardPointing_iff_apply_zero_neg x _).1 hb0
    have hv0 := (Manifold.mem_boundaryTangentSpace_iff hx v).1 hv
    exact ⟨hx, hv0, (key b hb0 hb1 hv0).2 hbo⟩

end Published2.Links.MarkedSurface
