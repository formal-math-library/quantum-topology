/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Sum

/-!
# Labels on an inserted collar and on the region

Three annuli on the boundary of a region take the place of one, and a collar is inserted there.
Labels of the collar and of the region make up labels of the region with the new triangles.

## Main results

* `FurtherTheorems.GraphHQFT.Region.Insertion.Filling.extend_side`, `extend_middle`: if they agree on
  the old annulus, the labels and states of the region stay.
-/

open Function Set HQFT HQFT.StateSum DefectTQFT DefectTQFT.SurgeryHQFT FieldTheoryResults.DeltaSurface

universe w' v'

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region.Insertion.Filling

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {ι : Type} {f : ι → C(stdSimplex ℝ (Fin 3), P.around.W)}
  {h : P.Insertion f} {D : P.Model} (F : h.Filling D)

/-- The circles that bound the old annulus are not pushed. -/
theorem place_slotFace {m : Fin 4} {q : stdSimplex ℝ (Fin 3)}
    (hq : ringHeight m q = 0 ∨ ringHeight m q = 1) :
    F.place (slotFace false h.copy m q) = P.face (h.index m) q := by
  have key : ∀ o e, (o, e) ≠ (false, h.copy) → slotFace false h.copy m q = slotFace o e m q →
      wedgeFace false h.copy m q = wedgeFace o e m q →
        F.place (slotFace false h.copy m q) = P.face (h.index m) q := fun o e ho h₁ h₂ => by
    rw [h₁, F.place_new o e m q ho, h.face_index]
    exact ((h.isSeries.border m q o e m q ho hq).2 h₂).symm
  rcases hq with hq | hq
  · exact key true h.copy (by simp) (slotFace_eq_iff.2 ⟨rfl, .inl rfl, .inr hq⟩)
      (wedgeFace_eq_iff.2 ⟨rfl, .inl rfl, .inr hq⟩)
  · exact key false (!h.copy) (by simp) (slotFace_eq_iff.2 ⟨rfl, .inr hq, .inl rfl⟩)
      (wedgeFace_eq_iff.2 ⟨rfl, .inr hq, .inl rfl⟩)

variable {A : Type*} {μ : slotPattern.Space → A} {χ : P.around.W → A}

/-- **Labels that agree on the old annulus** agree on the triangles of the region. -/
theorem extend_side (hP : P.IsProper) (S : P.System φ)
    (hμ : ∀ m l, μ (slotFace false h.copy m (sideMiddlePoint l)) =
      χ (P.face (h.index m) (sideMiddlePoint l))) {i : P.Index} {l : Fin 3}
    (hi : ∀ m, h.index m = i → ringHeight m (sideMiddlePoint l) = 0 ∨
      ringHeight m (sideMiddlePoint l) = 1) :
    extend F.place μ χ (P.face i (sideMiddlePoint l)) = χ (P.face i (sideMiddlePoint l)) := by
  by_cases hi' : i ∈ range h.index
  · obtain ⟨m, rfl⟩ := hi'
    rw [← F.place_slotFace (hi m rfl), F.injective_place.extend_apply, hμ,
      F.place_slotFace (hi m rfl)]
  by_cases hz : P.face i (sideMiddlePoint l) ∈ range F.place
  · obtain ⟨m, q, e, e'⟩ := F.exists_slotFace_eq hP hi' hz
    obtain ⟨l', rfl⟩ := S.exists_side_eq hP e.symm
    rw [← e', F.injective_place.extend_apply, hμ, e, e']
  · exact extend_apply' _ _ _ hz

/-- **States** on the other triangles. -/
theorem extend_middle (hP : P.IsProper) (S : P.System φ) {i : P.Index} (hi : i ∉ range h.index) :
    extend F.place μ χ (P.face i stdSimplex.barycenter) = χ (P.face i stdSimplex.barycenter) :=
  extend_apply' _ _ _ fun hz => by
    obtain ⟨m, q, e, -⟩ := F.exists_slotFace_eq hP hi hz
    exact hi ⟨m, (S.eq_of_face_eq hP barycenter_ne_zero e.symm).1.symm⟩

end FurtherTheorems.GraphHQFT.Region.Insertion.Filling

end
