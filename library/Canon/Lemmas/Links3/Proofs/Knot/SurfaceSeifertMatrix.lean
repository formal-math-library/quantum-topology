import Canon.Export.Knot.SurfaceSeifertMatrix
import Canon.Lemmas.Links3.Proofs.Knot.SeifertMatrix
import Canon.Published3.Knot.SeifertMatrixInvariants

/-!
# Seifert matrices of one surface

A Seifert surface of the period-one form of a link in `ℝ³` is an oriented surface of the link, and
its Seifert matrices are the Seifert matrices of that surface
(`Export.IsSurfaceSeifertMatrix`). The number read from a Seifert matrix is the same too.
-/

open Set
open scoped Manifold

namespace Published3.Links.SurfaceSeifertMatrix

variable {n : ℕ} {k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {r : ℕ}

/-- **Seifert matrices of a surface.** The Seifert matrices of a Seifert surface are those of the
same surface with a unit normal field that agrees on it with the given one. -/
theorem isSeifertMatrix_iff (S : Canon.SeifertSurface k.toPeriodOne)
    (A : Matrix (Fin r) (Fin r) ℤ) :
    S.IsSeifertMatrix A ↔
      ∃ ν, EqOn ν S.normal S.carrier ∧ Export.IsSurfaceSeifertMatrix k S.carrier ν A := by
  constructor
  · intro h
    obtain ⟨ν, hν, hS⟩ := exists_isOrientedSurface_eqOn_normal S
    exact ⟨ν, hS, hν, (isSeifertMatrix_iff_onSurface S hν hS A).1 h⟩
  · rintro ⟨ν, hS, hν, h⟩
    exact (isSeifertMatrix_iff_onSurface S hν hS A).2 h

/-- Conversely, the Seifert matrices of an oriented surface with normal field `ν` that a link with
at least one component bounds are those of a Seifert surface with the same points and normals. -/
theorem isSurfaceSeifertMatrix_iff (hn : 0 < n) {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (A : Matrix (Fin r) (Fin r) ℤ) :
    Export.IsSurfaceSeifertMatrix k F ν A ↔ Knot.IsSeifertMatrix.IsOrientedSurface k F ν ∧
      ∃ S : Canon.SeifertSurface k.toPeriodOne,
        S.carrier = F ∧ S.normal = ν ∧ S.IsSeifertMatrix A := by
  refine and_congr_right fun hν => ?_
  constructor
  · intro h
    obtain ⟨S, rfl, rfl⟩ := exists_seifertSurface_of_isOrientedSurface hn hν
    exact ⟨S, rfl, rfl, (isSeifertMatrix_iff_onSurface S hν (eqOn_refl _ _) A).2 h⟩
  · rintro ⟨S, rfl, rfl, h⟩
    exact (isSeifertMatrix_iff_onSurface S hν (eqOn_refl _ _) A).1 h

/-- The number read from a Seifert matrix is the same. -/
theorem determinant_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) :
    Canon.SeifertForm.determinant A = seifertDeterminant A := rfl

end Published3.Links.SurfaceSeifertMatrix
