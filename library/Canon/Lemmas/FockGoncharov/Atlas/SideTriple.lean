/-
Triples of flags read from a side, and classes of matrices.
-/
import Canon.FockGoncharov.HigherTeichmuller.Flag
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

/-!
# Triples read from a side, and classes of matrices

## Main definitions

* `FockGoncharov.sideTriple`: the flags at the corners of a triangle, read from one of its sides.
* `FockGoncharov.matrixClass`: the class of an invertible matrix in the projective linear group.
-/

open Matrix
open scoped MatrixGroups

namespace FockGoncharov

/-- A triple of a face read from a side. -/
abbrev sideTriple {K : Type*} [Field K] {m : ℕ} {F : Type*} (G : F → Fin 3 → Flag K m)
    (q : F × Fin 3) : Fin 3 → Flag K m :=
  fun i => G q.1 (q.2 + i)

/-- The class of an invertible matrix. -/
noncomputable abbrev matrixClass {m : ℕ} {K : Type*} [Field K] (A : Matrix (Fin m) (Fin m) K)
    (h : A.det ≠ 0) : PGL(m, K) :=
  ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero A h)

end FockGoncharov
