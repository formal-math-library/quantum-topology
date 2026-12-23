import Canon.Manifold.Orientation.Euclidean
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

/-!
# Positive bases of the plane

Two vectors of the plane form a positive basis, for the standard orientation of the tangent planes,
exactly when their determinant is positive.
-/

open Module
open scoped Manifold

namespace Published2.CuttingWord

/-- The vectors `v` and `w` of the plane form a positive basis exactly when their determinant is
positive. -/
theorem exists_basis_iff (x v w : EuclideanSpace ℝ (Fin 2)) :
    (∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)),
      b.orientation = (Manifold.Orientation.euclidean 2).toFun x ∧ List.ofFn b = [v, w]) ↔
      0 < v 0 * w 1 - v 1 * w 0 := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  set c := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis with hc
  have hdet : ∀ b : Fin 2 → EuclideanSpace ℝ (Fin 2),
      c.det b = b 0 0 * b 1 1 - b 0 1 * b 1 0 := by
    intro b
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply, hc]
    ring
  have key : ∀ b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      (b.reindex (finCongr hn.symm)).orientation = (Manifold.Orientation.euclidean 2).toFun x ↔
        0 < b 0 0 * b 1 1 - b 0 1 * b 1 0 := by
    intro b
    rw [← hdet, ← Basis.orientation_eq_iff_det_pos, Basis.orientation_reindex]
    change _ = Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) (finCongr _) c.orientation ↔ _
    rw [(Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) _).injective.eq_iff, eq_comm]
  have hlist : ∀ b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      List.ofFn (b.reindex (finCongr hn.symm)) = [b 0, b 1] := by
    intro b
    have h := List.ofFn_congr hn.symm b
    rw [show List.ofFn b = [b 0, b 1] by simp [List.ofFn_succ]] at h
    rw [h]
    congr 1
    funext i
    simp
  constructor
  · rintro ⟨b, hb, hl⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b'.reindex (finCongr hn.symm) :=
      ⟨b.reindex (finCongr hn), by ext; simp⟩
    rw [key] at hb
    rw [hlist] at hl
    obtain ⟨rfl, h⟩ := List.cons.inj hl
    obtain ⟨rfl, -⟩ := List.cons.inj h
    exact hb
  · intro h
    have hu : IsUnit (c.det ![v, w]) := by
      rw [hdet]
      exact isUnit_iff_ne_zero.2 h.ne'
    obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det c).2 hu
    refine ⟨(Basis.mk hli hsp.ge).reindex (finCongr hn.symm), ?_, ?_⟩
    · rw [key]
      simpa using h
    · rw [hlist]
      simp

end Published2.CuttingWord
