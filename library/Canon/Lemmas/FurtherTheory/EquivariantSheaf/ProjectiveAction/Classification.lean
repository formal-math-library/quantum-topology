/-
Smooth projective varieties with an action of the multiplicative group.
-/
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.ProjectiveAction.Diagram
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.ProjectiveAction.StableCharts
import Canon.Lemmas.FurtherNotions.EquivariantSheaf.SchemeDiagram

/-!
# Smooth projective varieties with an action of the multiplicative group

Every smooth projective scheme over the complex numbers with an algebraic action of the
multiplicative group is glued, with its action, from the graded rings of functions on stable charts.

## Main results

* `FurtherTheory.EquivariantSheaf.exists_isSmoothProjective_isModHom_iff`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

noncomputable section

namespace FurtherTheory.EquivariantSheaf

/-- **The smooth projective varieties with an action of the multiplicative group** are the smooth
projective schemes over the complex numbers with an algebraic action. -/
theorem exists_isSmoothProjective_isModHom_iff (Y : Over (Spec (.of ℂ)))
    [ModObj multiplicativeGroup Y] :
    (∃ (ι : Type) (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (_ : IsSmoothProjective X)
      (e : overScheme X ≅ Y), IsModHom multiplicativeGroup e.hom) ↔
      Smooth Y.hom ∧ IsProjectiveOverComplex Y.hom := by
  constructor
  · rintro ⟨ι, X, hX, e, -⟩
    exact (FurtherNotions.EquivariantSheaf.exists_isSmoothProjective_iff Y.hom).1
      ⟨ι, X, hX, (Over.forget _).mapIso e, Over.w e.hom⟩
  rintro ⟨_, h⟩
  obtain ⟨n, f, _, hf⟩ := (SharedLemmasB.ProjectiveSchemes.isProjectiveOverComplex_iff _).1 h
  have hY : IsProper Y.hom := hf ▸ inferInstance
  have key : ∃ D : ProjectiveChartData Y.hom, Nonempty D.index := by
    rw [← hf]
    exact ⟨(projectiveSpaceChartData n ℂ).ofIsClosedImmersion f,
      inferInstanceAs (Nonempty (Fin (n + 1)))⟩
  obtain ⟨D, _⟩ := key
  obtain ⟨D', hD'⟩ := exists_stable_chartData D
  cases isEmpty_or_nonempty D'.index with
  | inr _ => exact ⟨_, exists_isModHom_of_chartData D' hD'⟩
  | inl _ =>
    have h1 : (⊤ : Y.left.Opens) = ⊥ := by rw [← D'.iSup_chart, iSup_of_empty]
    exact ⟨_, exists_isModHom_of_chartData D fun i y _ =>
      (h1.le (TopologicalSpace.Opens.mem_top ((snd multiplicativeGroup Y).left y))).elim⟩

end FurtherTheory.EquivariantSheaf
