/-
A knot is 0-solvable exactly if its Arf invariant is zero.
-/
import Canon.Lemmas.Knot.Solvable.ArfOfSolution
import Canon.Lemmas.Knot.Solvable.Proofs.ArfZero
import Canon.Lemmas.MixedLemmas.Levine.SumMatrix

/-!
# Solvability at level zero and the Arf invariant

A knot of the 3-sphere is `(0)`-solvable exactly if its Arf invariant is zero.

## Main results

* `Knot.isSolvable_zero_iff_isArfInvariant`.
-/

open Metric
open scoped Manifold

namespace Knot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A knot is `(0)`-solvable exactly if a Seifert matrix of it has Arf invariant zero. -/
theorem IsSphereSeifertMatrix.isSolvable_zero_iff {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSphereSeifertMatrix K S) :
    IsSolvable 0 K ↔ IsArfInvariant.seifertMatrixArf S = 0 :=
  ⟨hS.seifertMatrixArf_eq_zero_of_isSolvable, hS.isSolvable_zero_of_seifertMatrixArf_eq_zero⟩

/-- **Solvability at level zero.**  A knot of the 3-sphere is `(0)`-solvable exactly if its Arf
invariant, that of a knot of `ℝ³` isotopic to it, is zero. -/
theorem isSolvable_zero_iff_isArfInvariant {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB k.toSphere) : IsSolvable 0 K ↔ IsArfInvariant k 0 := by
  obtain ⟨r, S, hS⟩ := IsSeifertMatrix.exists_of_link one_pos k
  obtain ⟨k', F, ν, hk, hF⟩ := MixedLemmas.Levine.isSphereSeifertMatrix_toSphere hS (P := 1)
    (by rw [Matrix.det_one]; exact isUnit_one)
  have hK : IsSphereSeifertMatrix K S := ⟨k', F, ν, h.trans hk, by simpa using hF⟩
  rw [hK.isSolvable_zero_iff]
  exact ⟨fun h0 => ⟨r, S, hS, h0⟩,
    fun ⟨_, _, hS', h0⟩ => (hS.seifertMatrixArf_eq one_pos hS').trans h0⟩

end Knot
