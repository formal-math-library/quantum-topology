/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.SurgeryPresentation
import Canon.Lemmas.FurtherTheory.GraphHQFT.ConstantGraph
import Canon.Lemmas.FurtherTheory.GraphHQFT.Drawn.Box

/-!
# The surgery presentation of a graph in the sphere with the constant map

A graph in space is presented by the empty link.

## Main definitions

* `FurtherTheory.GraphHQFT.constantPresentation`: the surgery presentation.
-/

open DefectTQFT Set FieldTheoryResults.SurgeryHQFT ShortProofs.SurgeryHQFT
open scoped Manifold ContDiff

universe v'

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {Γ : RibbonGraph sphereBare.toCobordism}
  (h : ∀ e, ∀ q ∈ box, ∃ p : EuclideanSpace ℝ (Fin 3), p 2 < 1 ∧ Γ.thick e q = spaceSphere p)
  {v : EuclideanSpace ℝ (Fin 3)} (hv : 1 ≤ v 2) {X : Type v'} [TopologicalSpace X] (x : X)
  (hΓ : Γ.support.Nonempty)

/-- **A graph in space** with the constant map is presented by the empty link. -/
def constantPresentation : SurgeryPresentation (constantGraph h hv x hΓ) where
  components := 0
  link := spaceEmptyLink
  tube := sphereTube
  surgery := sphereSurgery
  isSurgeryMap := isSurgeryMap_sphereSurgery
  map := ⟨_, rfl⟩
  viewed := .const _ x
  homotopy := .refl _
  viewed_high _ _ _ := rfl
  stabilised := constantGraph h hv x hΓ
  ofSphere := Manifold.OverHalfSpace.diffeomorph 3
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞
  preserves_ofSphere := by
    change (Manifold.sphereOrientation 3).Preserves
      (SphereCobordism.ofOrientation SphereCobordism.orientation).toOrientation _
    rw [SphereCobordism.toOrientation_ofOrientation]
    exact Manifold.ModelChange.preserves_equiv _ _ (Manifold.sphereOrientation 3)
  thick_low := h
  arc := finSumFinEquiv
  coupon := finSumFinEquiv
  legs_eq _ _ := (List.map_id _).symm
  legs_link i := i.elim0
  thick_eq e q _ := by cases e <;> exact (sphereSurgery_sphereBack _).symm
  framing_eq i := i.elim0
  viewpoint := v
  viewpoint_high := hv
  point_eq _ h := h
  exists_path := by
    rintro ⟨⟨w, h⟩, (⟨m, -, -⟩ | ⟨m, -, -⟩) | hw⟩
    · exact m.elim
    · exact m.elim
    · obtain rfl : w = _ := hw
      exact ⟨h, .refl _, ⟨(Path.Homotopy.refl _).cast rfl (Path.ext (funext fun s => by
        rw [Path.trans_apply]
        split_ifs <;> rfl))⟩⟩
  mapClass_eq := ⟨⟨_, rfl⟩, fun _ _ _ => rfl⟩

end FurtherTheory.GraphHQFT

end
