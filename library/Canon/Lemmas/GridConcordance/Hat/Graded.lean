/-
The hat complex of a grid diagram of a knot as a graded filtered differential module.
-/
import Canon.Lemmas.GridConcordance.Algebra.GradedFiltered
import Canon.Lemmas.GridConcordance.Hat.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# `Ĉ(G)` of a knot is a graded filtered complex

## Main results

* `GridConcordance.gradedFiltered_hat`: the Maslov pieces, the Alexander levels and the
  differential of `Ĉ(G)` of a knot satisfy `GridConcordance.GradedFiltered`.
* `GridConcordance.finiteDimensional_level_inf_hatGrading`: a level in one degree is finite
  dimensional.
-/

open Grid

namespace GridConcordance

variable {n : ℕ} (G : Diagram n) (i : Fin n)

/-- The Maslov pieces, Alexander levels and differential of `Ĉ(G)` of a knot form a graded
filtered complex over the field with two elements. -/
theorem gradedFiltered_hat (hG : ∀ j j', G.comp j = G.comp j') :
    GradedFiltered (hatGrading G i) (hatFiltration G i)
      ((Diagram.IsHatTau.differential G i).restrictScalars (ZMod 2)) where
  isInternal := hatGrading_isInternal G i
  mono _ _ h := level_mono G i h
  homogeneous m := level_le_iSup_inf_hatGrading G i hG m
  d_grade _ _ hx := differential_mem_hatGrading G i hx
  d_level _ _ hx := differential_mem_level G i hx
  d_d x := differential_differential G i x
  exists_bot e := by
    obtain ⟨b, hb⟩ := exists_forall_inf_hatGrading_eq_bot G i hG e
    exact ⟨b - 1, hb _ (by omega)⟩
  exists_mem _ x _ := by
    obtain ⟨B, hB⟩ := exists_level_eq_top G i hG
    exact ⟨B, show x ∈ Diagram.IsHatTau.level G i B by rw [hB B le_rfl]; exact Submodule.mem_top⟩

/-- All sufficiently large levels of `Ĉ(G)` of a knot are everything. -/
theorem exists_hatFiltration_eq_top (hG : ∀ j j', G.comp j = G.comp j') :
    ∃ m₀, ∀ m, m₀ ≤ m → hatFiltration G i m = ⊤ := by
  obtain ⟨B, hB⟩ := exists_level_eq_top G i hG
  exact ⟨B, fun m hm => (Submodule.restrictScalars_eq_top_iff (ZMod 2) _ _).2 (hB m hm)⟩

/-- A level of `Ĉ(G)` in one degree is finite dimensional. -/
theorem finiteDimensional_level_inf_hatGrading (m d : ℤ) :
    FiniteDimensional (ZMod 2) ↥(hatFiltration G i m ⊓ hatGrading G i d) :=
  have := finiteDimensional_hatGrading G i d
  Submodule.finiteDimensional_of_le inf_le_right

end GridConcordance
