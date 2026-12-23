/-
The sections of smooth paths of triples.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TimeFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.SpinorBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Operator
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PathNorm

/-!
# Sections of paths

A triple of a function, a one-form and a spinor is a section of the pairs of spinors, and the value
at a point only depends on the values there.  So a path of triples is smooth if and only if its
sections are, and the derivative in the time is taken value by value.

## Main definitions

* `FurtherProofs.MonopoleKnot.extendedValue`: the values.
* `FurtherProofs.MonopoleKnot.pathSection`: the section of a path of pairs at a time.

## Main results

* `FurtherProofs.MonopoleKnot.isSmoothFamily_extendedSection_iff`: smooth paths.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The triples of a number, a covector and a spinor are the pairs of spinors. -/
def extendedValue : (ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) ≃L[ℝ] SpinorPair :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun t => extendedSection (fun _ : Unit => t.1, fun _ => t.2.1, fun _ => t.2.2) ()
      invFun := fun v => ((extendedSection.symm fun _ : Unit => v).1 (),
        (extendedSection.symm fun _ : Unit => v).2.1 (),
        (extendedSection.symm fun _ : Unit => v).2.2 ())
      map_add' := fun s t => congrFun (extendedSection.map_add
        (fun _ : Unit => s.1, fun _ => s.2.1, fun _ => s.2.2)
        (fun _ : Unit => t.1, fun _ => t.2.1, fun _ => t.2.2)) ()
      map_smul' := fun c t => congrFun (extendedSection.map_smul c
        (fun _ : Unit => t.1, fun _ => t.2.1, fun _ => t.2.2)) ()
      left_inv := fun t => by
        have h := extendedSection.symm_apply_apply
          (fun _ : Unit => t.1, fun _ => t.2.1, fun _ => t.2.2)
        exact Prod.ext (congrFun (congrArg Prod.fst h) ()) (Prod.ext
          (congrFun (congrArg (·.2.1) h) ()) (congrFun (congrArg (·.2.2) h) ()))
      right_inv := fun v => congrFun (extendedSection.apply_symm_apply fun _ : Unit => v) () }

/-- The section of a triple, value by value. -/
theorem extendedSection_eq {Y : Type*} (w : Extended Y) (y : Y) :
    extendedSection w y = extendedValue (w.1 y, w.2.1 y, w.2.2 y) :=
  rfl

/-- The triple of a section, value by value. -/
theorem extendedSection_symm_eq {Y : Type*} (v : Y → SpinorPair) (y : Y) :
    ((extendedSection.symm v).1 y, (extendedSection.symm v).2.1 y, (extendedSection.symm v).2.2 y) =
      extendedValue.symm (v y) :=
  rfl

section Families

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- **The sections of a path of triples** are a smooth family if and only if the path is smooth. -/
theorem isSmoothFamily_extendedSection_iff {w : ℝ → Extended Y} :
    FarTopology.InstantonClosed.IsSmoothFamily (fun t => extendedSection (w t)) ↔
      FarTopology.InstantonClosed.IsSmoothFamily (fun t => (w t).1) ∧
        IsSmoothFamily fun t => (w t).2 := by
  refine ⟨fun h => ?_, fun h => extendedValue.contDiff.contMDiff.comp
    (h.1.prodMk_space (h.2.1.prodMk_space h.2.2))⟩
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) ∞
      fun p : ℝ × Y => ((w p.1).1 p.2, (w p.1).2.1 p.2, (w p.1).2.2 p.2) :=
    (extendedValue.symm.contDiff.contMDiff.comp h).congr fun p =>
      (extendedValue.symm_apply_apply _).symm
  exact ⟨contDiff_fst.contMDiff.comp h1, (contDiff_fst.comp contDiff_snd).contMDiff.comp h1,
    (contDiff_snd.comp contDiff_snd).contMDiff.comp h1⟩

variable [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The section `(0, z t)` of a smooth path `z` of pairs at the time `t`. -/
def pathSection (t : ℝ) : smoothPaths Y →ₗ[ℝ] FrameFields he SpinorPair where
  toFun z := .mk he (extendedSection (0, z.1 t))
    (contMDiff_extendedSection ⟨contMDiff_const, isSmoothField_slice z.2 t⟩)
  map_add' z w := FrameFields.ext' (by
    rw [FrameFields.coe_add, FrameFields.coe_mk, FrameFields.coe_mk, FrameFields.coe_mk, ← map_add]
    exact congrArg extendedSection (Prod.ext (add_zero _).symm rfl))
  map_smul' c z := FrameFields.ext' (by
    rw [FrameFields.coe_mk, RingHom.id_apply, FrameFields.coe_smul, FrameFields.coe_mk, ← map_smul]
    exact congrArg extendedSection (Prod.ext (smul_zero _).symm rfl))

variable {he} (z : smoothPaths Y)

/-- The values of the section. -/
theorem coe_pathSection (t : ℝ) : ⇑(pathSection he t z) = extendedSection (0, z.1 t) :=
  rfl

/-- The sections of a smooth path of pairs are a smooth family. -/
theorem isSmoothFamily_pathSection :
    FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(pathSection he t z) :=
  isSmoothFamily_extendedSection_iff.2 ⟨contMDiff_const, z.2⟩

end Families

end FurtherProofs.MonopoleKnot
