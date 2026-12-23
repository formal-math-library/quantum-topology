/-
The disjoint union of two empty defect surfaces.
-/
import Canon.DefectTQFT.RTDefect.Theory
import Canon.Lemmas.DefectTQFT.RTDefect.EmptyModels
import Canon.Bordism.Monoidal

/-!
# The disjoint union of two empty defect surfaces

It is again without points, and a cylinder renames its vertices into those of the empty surface,
so a theory multiplies on the line of the empty surface, with the unit as neutral element.

## Main results

* `FurtherTheory.RTDefect.exists_empty_union`: the union and the cylinder.
-/

open BordismB DefectTQFT DefectTQFT.RTDefect

noncomputable section

universe u

namespace FurtherTheory.RTDefect

variable (D : DefectData.{u} 3)

theorem tensor_emptyDefectObj :
    (emptyDefectObj D).tensor (emptyDefectObj D) = emptyDefectObj D := by
  have h : ∀ s, ((emptyDefectObj D).tensor (emptyDefectObj D)).complex.label s = none := fun s => by
    simp [DefectObj.tensor, emptyDefectObj, StratifiedComplex.union, StratifiedComplex.map,
      StratifiedComplex.empty]
  have hC : ((emptyDefectObj D).tensor (emptyDefectObj D)).complex = (emptyDefectObj D).complex :=
    StratifiedComplex.ext (funext h) (funext fun s =>
      StratifiedComplex.orient_eq_one _ s fun x hx => absurd ((h s).symm.trans hx) (by simp))
  cases hP : (emptyDefectObj D).tensor (emptyDefectObj D)
  rw [hP] at hC
  subst hC
  rfl

/-- Two empty surfaces have a union, and a cylinder renames it into the empty surface. -/
theorem exists_empty_union :
    ∃ (U : DefectSurface D),
      DefectSurface.IsSum (emptyDefectSurface D) (emptyDefectSurface D) U ∧
        ∃ A : DefectCobordism U (emptyDefectSurface D), A.IsRenaming (fun v => v / 2) := by
  have hU : IsEmpty (ExtendedSurface.empty.sum ExtendedSurface.empty).surface.carrier :=
    inferInstanceAs (IsEmpty (ExtendedSurface.empty.surface.carrier ⊕
      ExtendedSurface.empty.surface.carrier))
  have hreal : IsRealisation (emptyDefectObj D).complex
      (emptyTriangulation (ExtendedSurface.empty.sum ExtendedSurface.empty).surface.carrier)
      Fin.elim0 (ExtendedSurface.empty.sum ExtendedSurface.empty).surface.orientation 2 :=
    isRealisation_empty _ 2
  let U : DefectSurface D := ⟨ExtendedSurface.empty.sum ExtendedSurface.empty, emptyDefectObj D,
    emptyTriangulation _, Fin.elim0, hreal⟩
  have : IsEmpty ((emptyDefectSurface D).toExtendedSurface.sum
      (emptyDefectSurface D).toExtendedSurface).surface.carrier := hU
  refine ⟨U, ⟨emptyTriangulation _, Fin.elim0, ?_, ?_, fun y => ?_, fun y => ?_⟩, ?_⟩
  · show IsRealisation ((emptyDefectObj D).tensor (emptyDefectObj D)).complex _ _ _ _
    rw [tensor_emptyDefectObj]
    exact hreal
  · simp only [U, emptyDefectSurface]
    congr 1
    exact (tensor_emptyDefectObj D).symm
  · exact (ExtendedSurface.isEmpty_surface_empty.false
      ((emptyDefectSurface D).triangulation.toHomeomorph y)).elim
  · exact (ExtendedSurface.isEmpty_surface_empty.false
      ((emptyDefectSurface D).triangulation.toHomeomorph y)).elim
  let W : ExtendedBordismB U.toExtendedSurface ExtendedSurface.empty :=
    ExtendedBordismB.mappingCylinder (S := U.toExtendedSurface) (S' := ExtendedSurface.empty)
      (ClosedOrientedManifold.emptySum ExtendedSurface.empty.surface)
      (ClosedOrientedManifold.preserves_emptySum ExtendedSurface.empty.surface)
  have hW : IsEmpty W.toBordismB.carrier :=
    inferInstanceAs (IsEmpty (Set.Icc (0 : ℝ) 1 × ExtendedSurface.empty.surface.carrier))
  refine ⟨{ toExtendedBordismB := W
            shape := emptyDefectBordism D
            triangulation := emptyTriangulation _
            vertex := Fin.elim0
            isRealisation := isRealisation_empty _ 3
            in_compat := fun y => (hU.false (U.triangulation.toHomeomorph y)).elim
            out_compat := fun y => (ExtendedSurface.isEmpty_surface_empty.false
              ((emptyDefectSurface D).triangulation.toHomeomorph y)).elim }, rfl, ?_⟩
  exact isoRelEnds_of_forall_label_eq_none (fun _ => rfl) (fun _ => rfl)
    (label_collared_eq_none (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
    (label_collared_eq_none (fun _ => rfl) (fun _ => rfl) fun s => by
      simp [Prebordism.renumber, Prebordism.prism, Prebordism.prismLabel, U, emptyDefectSurface,
        emptyDefectObj, StratifiedComplex.empty])

end FurtherTheory.RTDefect

end
