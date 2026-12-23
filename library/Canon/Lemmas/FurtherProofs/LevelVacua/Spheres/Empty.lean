/-
The dimension of the covariantly constant sections of an empty surface.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.EmptySurface
import Canon.Lemmas.FurtherProofs.LevelVacua.VacuaFunctor

/-!
# The sections of an empty surface

The covariantly constant sections of an empty marked surface form a line, spanned by the section
of value `1`.

## Main results

* `LevelVacua.finrank_sectionSpace_empty`: MF3 for the sections.
-/

noncomputable section

open BordismB CFT Module FarTopology.ConformalBlocks

namespace LevelVacua

variable {D : LevelData}

/-- The sections of an empty marked surface are identified with their value. -/
theorem exists_flatSections_equiv_of_isEmpty {S : MarkedSurface} [IsEmpty S.surface.carrier]
    (l : S.points → D.Label) : Nonempty (flatSections D l ≃ₗ[ℂ] ℂ) := by
  have := EmptySurface.isEmpty_pointIndex S
  let v : ∀ i : PointIndex S 0, D.module (pointWeight D l i) := isEmptyElim
  let f : flatSections D l →ₗ[ℂ] ℂ :=
    { toFun := fun Φ => Φ.1 0 (EmptySurface.curve S) (PiTensorProduct.tprod ℂ v)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨LinearEquiv.ofBijective f ⟨fun Φ Ψ h => ?_, fun a =>
    ⟨EmptySurface.constantSection D l a,
      EmptySurface.constantSection_apply D l a (EmptySurface.curve S) v⟩⟩⟩
  rw [EmptySurface.eq_constantSection D l Φ v, EmptySurface.eq_constantSection D l Ψ v]
  exact congrArg _ h

/-- **MF3 for the sections.**  The sections of an empty labelled surface form a line. -/
theorem finrank_sectionSpace_empty (X : MarkedSurface.Labeled D.Label)
    (hX : IsEmpty X.toMarkedSurface.surface.carrier) : finrank ℂ (sectionSpace X) = 1 := by
  obtain ⟨e⟩ := exists_flatSections_equiv_of_isEmpty (D := D) X.label
  rw [e.finrank_eq, finrank_self]

end LevelVacua

end
