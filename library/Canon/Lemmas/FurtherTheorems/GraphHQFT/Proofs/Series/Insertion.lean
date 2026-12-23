/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.PushPart
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Solid
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Under

/-!
# Three annuli in place of one on the boundary of a region

Four triangles of a region make an annulus.  Three annuli of triangles take its place and cover the
same points.  The region is pushed into itself under the old annulus, and the collar of the double
of a segment with one slot fills what is left.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.Insertion`: the annuli.
* `FurtherTheorems.GraphHQFT.Region.Insertion.Filling`: the depth of the push, and the collar in the
  region.

## Main results

* `FurtherTheorems.GraphHQFT.Region.Insertion.nonempty_filling`: there is a filling.
-/

open Function Set DefectTQFT HQFT DefectTQFT.SurgeryHQFT FieldTheoryResults.RimSystem FieldTheoryResults.PinchCollar
  Manifold
open FieldTheoryResults.CutExterior (cellKind wholeSegment)
open scoped Manifold unitInterval

universe w' v'

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- The double of a segment with one slot. -/
abbrev slotPattern : Pattern (wholeSegment Nat.one_pos).DoublePoint :=
  (wholeSegment Nat.one_pos).doublePattern []

/-- The four annuli of four triangles on the ends of its collar: inner or outer end (`o`), sheet and
triangle. -/
def slotFace (o e : Bool) (m : Fin 4) : C(stdSimplex ℝ (Fin 3), slotPattern.Space) :=
  (bif o then slotPattern.outer else slotPattern.inner).comp
    ((wholeSegment Nat.one_pos).doubleTri [] ((⟨0, Nat.one_pos⟩, cellKind m), e))

namespace Region

variable {X : Type v'} [TopologicalSpace X] {x : X} (P : Region X x) {ι : Type}
  (f : ι → C(stdSimplex ℝ (Fin 3), P.around.W))

/-- **Three annuli in place of one** among the triangles of a region: the triangles `f` are those of
the region but for four, and those of three annuli. -/
structure Insertion where
  /-- The place of the old annulus on the inner end of the collar. -/
  copy : Bool
  /-- The old annulus `annuli false copy` and the new ones. -/
  annuli : Bool → Bool → Fin 4 → C(stdSimplex ℝ (Fin 3), P.around.W)
  isSeries : IsSeries copy annuli
  /-- The triangles of the old annulus. -/
  index : Fin 4 → P.Index
  face_index : ∀ m, P.face (index m) = annuli false copy m
  height_eq : ∀ m q i q', i ∉ range index → P.face (index m) q = P.face i q' →
    ringHeight m q = 0 ∨ ringHeight m q = 1
  exists_old : ∀ i ∉ range index, ∃ j, f j = P.face i
  exists_new : ∀ o e m, (o, e) ≠ (false, copy) → ∃ j, f j = annuli o e m
  face_cases : ∀ j, (∃ i ∉ range index, f j = P.face i) ∨
    ∃ o e m, (o, e) ≠ (false, copy) ∧ f j = annuli o e m

namespace Insertion

variable {P f} (h : P.Insertion f) (D : P.Model)

/-- **A filling**: the depth of the push under the old annulus, and the collar of the double of one
slot in what it leaves. -/
structure Filling where
  /-- The depth. -/
  depth : C(P.rim, ℝ)
  depth_nonneg : ∀ y, 0 ≤ depth y
  depth_lt : ∀ y, depth y < 1
  depth_old : ∀ i ∉ range h.index, ∀ q, depth (P.rimFace i q) = 0
  depth_vertex : ∀ i l, depth (P.rimFace i (stdSimplex.vertex l)) = 0
  /-- The collar in the region. -/
  place : C(slotPattern.Space, P.around.W)
  injective_place : Injective place
  range_subset : range place ⊆ P.carrier
  carrier_subset : P.carrier ⊆ D.push depth '' P.carrier ∪ range place
  exists_face_eq : ∀ p ∈ P.carrier, ∀ z, D.push depth p = place z →
    ∃ m q, P.face (h.index m) q = p
  place_old : ∀ m q, place (slotFace false h.copy m q) = D.push depth (P.face (h.index m) q)
  place_new : ∀ o e m q, (o, e) ≠ (false, h.copy) → place (slotFace o e m q) = h.annuli o e m q

theorem index_injective : Injective h.index := fun m m' e =>
  eq_of_ring_eq barycenter_ne_zero ((h.isSeries.isRing m m' _ stdSimplex.barycenter).1
    (by rw [← h.face_index, ← h.face_index, e]))

theorem isRing_rimFace : IsRing fun m => P.rimFace (h.index m) := fun m m' q q' => by
  rw [← h.isSeries.isRing, ← h.face_index, ← h.face_index]
  exact Subtype.ext_iff

/-- **There is a filling.** -/
theorem nonempty_filling (hP : P.IsRegular) : Nonempty (h.Filling D) := by
  obtain ⟨β, hβ, hβ'⟩ := h.isRing_rimFace.exists_band
  obtain ⟨δ, hδ⟩ := exists_isDepth hP hβ' (fun z z' e => by rw [hβ e]) fun i hi q z e => by
    obtain ⟨m, r, rfl⟩ := exists_ring_eq z
    exact h.height_eq m r i q hi (congrArg Subtype.val ((hβ' m r).symm.trans e.symm))
  obtain ⟨Θ, hΘ, hrange, hface⟩ := h.isSeries.exists_collar (s := wholeSegment Nat.one_pos) []
    rfl ⟨0, Nat.one_pos⟩ (ν := D.under β) (fun v v' e => by
      obtain ⟨h₁, h₂⟩ := D.under_eq_iff.1 e
      exact eq_of_wedgeProj_eq (hβ h₂) h₁) fun m q => by
        rw [D.under_floorMap, hβ', ← h.face_index]
        rfl
  exact ⟨{
    depth := δ
    depth_nonneg := hδ.nonneg
    depth_lt := hδ.lt_one
    depth_old := hδ.apply_other
    depth_vertex := hδ.apply_vertex
    place := Θ
    injective_place := hΘ
    range_subset := by
      rw [hrange]
      exact range_subset_iff.2 D.under_mem
    carrier_subset := by
      rw [hrange]
      exact D.carrier_subset_under hδ
    exists_face_eq := fun p hp z hz => by
      obtain ⟨v, hv⟩ := hrange.le ⟨z, rfl⟩
      obtain ⟨u, rfl⟩ := (D.under_mem_image_push_iff hδ).1 ⟨p, hp, hz.trans hv.symm⟩
      obtain ⟨m, q, rfl⟩ := exists_ring_eq u
      refine ⟨m, q, D.injOn_push δ hδ.nonneg hδ.lt_one (hP.isProper.face_mem _ q) hp ?_⟩
      rw [hz, ← hv, D.under_roofMap hδ, hβ']
      rfl
    place_old := fun m q => by
      have h₁ := (hface h.copy m q).1
      rw [seriesFace, if_pos rfl] at h₁
      exact h₁.trans ((D.under_roofMap hδ _).trans (by rw [hβ']; rfl))
    place_new := fun o e m q ho => by
      cases o
      · exact (hface e m q).1.trans (by rw [seriesFace, if_neg ho])
      · exact (hface e m q).2 }⟩

end Insertion

end Region

end FurtherTheorems.GraphHQFT

end
