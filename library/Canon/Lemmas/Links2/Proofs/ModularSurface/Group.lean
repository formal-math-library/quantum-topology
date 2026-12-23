import Canon.Lemmas.Surface.CurveGraph.Modular
import Canon.Published2.ModularSurface.Group

/-!
# The groups of the modular surfaces in the two parts of the library

The proofs ask that the traces of the matrices of the group have absolute value at least `2`, the
official notion that no matrix of the group is elliptic.  These are the same subgroups of
`SL(2, ℤ)`.
-/

open scoped MatrixGroups

namespace Published2.Links.ModularSurface

/-- A matrix of the modular group is elliptic exactly when the absolute value of its trace is less
than `2`. -/
theorem isElliptic_iff (γ : SL(2, ℤ)) :
    (γ : Matrix (Fin 2) (Fin 2) ℤ).IsElliptic ↔ |γ 0 0 + γ 1 1| < 2 := by
  rw [Matrix.IsElliptic, Matrix.discr_fin_two, γ.det_coe, Matrix.trace_fin_two, mul_one, sub_neg,
    show (4 : ℤ) = 2 ^ 2 by norm_num, sq_lt_sq, abs_two]

/-- The subgroups of `SL(2, ℤ)` that the proofs use for the modular surfaces are the official
ones. -/
theorem isModularSurfaceGroup_iff {Γ : Subgroup SL(2, ℤ)} :
    Surface.IsModularSurfaceGroup Γ ↔ ModularSurface.IsSurfaceGroup Γ := by
  have h : ∀ γ : SL(2, ℤ), ¬ (γ : Matrix (Fin 2) (Fin 2) ℤ).IsElliptic ↔ 2 ≤ |γ 0 0 + γ 1 1| :=
    fun γ => (isElliptic_iff γ).not.trans not_lt
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, fun γ hγ => (h γ).2 (h3 γ hγ)⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h2, h1, fun γ hγ => (h γ).1 (h3 γ hγ)⟩⟩

end Published2.Links.ModularSurface
