/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.InnerMatch
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Tube

/-!
# The sides of the annuli on one end of the collar of a slot

The four triangles of an annulus have eight sides and four corners.  The two annuli on an end of the
collar have two sides and two corners in common.

## Main definitions

* `FurtherTheorems.GraphHQFT.ringSide`: the numbers of the sides of the triangles of an annulus.

## Main results

* `FurtherTheorems.GraphHQFT.slotSide_eq_iff`: equal sides on one end of the collar.
-/

open Set Function
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT
open FieldTheoryResults.DeltaSurface FieldTheoryResults.PinchCollar
open FieldTheoryResults.CutExterior (cellCorner cellKind wholeSegment)
open FieldTheoryResults.Orbifold (faceMapping)

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- **The number of a side** of a triangle of an annulus: equal sides have one number. -/
def ringSide : Fin 4 → Fin 3 → Fin 8 :=
  ![![0, 1, 2], ![3, 0, 4], ![5, 6, 2], ![3, 7, 6]]

/-- The ends of a side of an annulus. -/
def ringSideEnds : Fin 8 → Finset (Fin 4) :=
  ![{1, 3}, {0, 3}, {0, 1}, {2, 3}, {1, 2}, {1, 2}, {0, 2}, {0, 3}]

theorem ringWeight_sideMiddlePoint (m : Fin 4) (l : Fin 3) (i : Fin 4) :
    ringWeight m (sideMiddlePoint l) i = if i ∈ ringSideEnds (ringSide m l) then 2⁻¹ else 0 := by
  fin_cases m <;> fin_cases l <;> fin_cases i <;> simp [ringWeight, ringSide, ringSideEnds]

theorem ring_sideMiddlePoint_eq_iff {m m' : Fin 4} {l l' : Fin 3} :
    ring m (sideMiddlePoint l) = ring m' (sideMiddlePoint l') ↔ ringSide m l = ringSide m' l' := by
  have h : ringWeight m (sideMiddlePoint l) = ringWeight m' (sideMiddlePoint l') ↔
      ringSideEnds (ringSide m l) = ringSideEnds (ringSide m' l') := by
    simp only [funext_iff, ringWeight_sideMiddlePoint, Finset.ext_iff]
    refine forall_congr' fun i => ?_
    split_ifs with h₁ h₂ h₂ <;> simp [h₁, h₂]
  have h' : ¬∃ i, ringWeight m (sideMiddlePoint l) i = 1 := by
    rintro ⟨i, hi⟩
    rw [ringWeight_sideMiddlePoint] at hi
    split_ifs at hi <;> norm_num at hi
  rw [ring_eq_ring_iff_weight, h, imp_iff_not h']
  clear h h'
  revert m m' l l'
  decide

theorem ringHeight_sideMiddlePoint {m : Fin 4} {l : Fin 3} :
    ringHeight m (sideMiddlePoint l) = 1 ↔ ringSide m l = 1 ∨ ringSide m l = 7 := by
  rw [ringHeight, ringWeight_sideMiddlePoint, ringWeight_sideMiddlePoint]
  fin_cases m <;> fin_cases l <;> simp [ringSide, ringSideEnds] <;> norm_num

/-- **Equal sides** on one end of the collar. -/
theorem slotSide_eq_iff {o e e' : Bool} {m m' : Fin 4} {l l' : Fin 3} :
    slotFace o e m (sideMiddlePoint l) = slotFace o e' m' (sideMiddlePoint l') ↔
      ringSide m l = ringSide m' l' ∧ (e = e' ∨ ringSide m l = 1 ∨ ringSide m l = 7) := by
  rw [slotFace_eq_iff, ring_sideMiddlePoint_eq_iff, ringHeight_sideMiddlePoint]
  simp

theorem ringWeight_vertex (m : Fin 4) (l : Fin 3) (i : Fin 4) :
    ringWeight m (stdSimplex.vertex l) i = if i = cellCorner m l then 1 else 0 := by
  fin_cases m <;> fin_cases l <;> fin_cases i <;>
    simp [ringWeight, cellCorner, stdSimplex.vertex_coe]

theorem ring_vertex_eq_iff {m m' : Fin 4} {l l' : Fin 3} :
    ring m (stdSimplex.vertex l) = ring m' (stdSimplex.vertex l') ↔
      cellCorner m l = cellCorner m' l' := by
  rw [ring_eq_ring_iff_weight, and_iff_left fun _ => ⟨cellCorner m l, by
    rw [ringWeight_vertex, if_pos rfl]⟩]
  simp only [funext_iff, ringWeight_vertex]
  refine ⟨fun h => ?_, fun h i => by rw [h]⟩
  by_contra hne
  simpa [hne] using h (cellCorner m l)

/-- **Equal vertices** on one end of the collar. -/
theorem slotVertex_eq_iff {o e e' : Bool} {m m' : Fin 4} {l l' : Fin 3} :
    slotFace o e m (stdSimplex.vertex l) = slotFace o e' m' (stdSimplex.vertex l') ↔
      cellCorner m l = cellCorner m' l' ∧ (e = e' ∨ cellCorner m l = 0 ∨ cellCorner m l = 3) := by
  have h : ringHeight m (stdSimplex.vertex l) = 1 ↔ cellCorner m l = 0 ∨ cellCorner m l = 3 := by
    rw [ringHeight, ringWeight_vertex, ringWeight_vertex]
    generalize cellCorner m l = i
    fin_cases i <;> simp
  rw [slotFace_eq_iff, ring_vertex_eq_iff, h]
  simp

section Inner

theorem exists_faceMapping_eq_slotFace (o e : Bool) (m : Fin 4) :
    ∃ a, ∀ q, faceMapping (slotPattern.collarSystem id) a q = slotFace o e m q := by
  obtain ⟨a, -, ha⟩ := mem_freeFaces_collarSystem.2 ⟨o, e, m, rfl⟩
  exact ⟨a, congrFun ha⟩

/-- A side on the inner end by its triangle. -/
theorem innerSide_eq_slotFace (m : Fin 4) (e : Bool) (l : Fin 3) :
    (wholeSegment Nat.one_pos).innerSide [] ((⟨0, Nat.one_pos⟩, cellKind m), e) l =
      slotFace false e m (sideMiddlePoint l) :=
  congrArg (slotFace false e m) ((congrArg (stdSimplex.map · stdSimplex.barycenter)
    (funext fun i => by fin_cases i <;> rfl)).trans (edgeMiddle_succAbove l))

/-- A triangle of the double of one slot. -/
theorem exists_eq_cellKind (d : (wholeSegment Nat.one_pos).Cell × Bool) :
    ∃ m e, d = ((⟨0, Nat.one_pos⟩, cellKind m), e) := by
  obtain ⟨⟨j, κ⟩, e⟩ := d
  obtain ⟨m, rfl⟩ := cellKind.surjective κ
  exact ⟨m, e, by rw [show j = ⟨0, Nat.one_pos⟩ from Subsingleton.elim (α := Fin 1) _ _]⟩

open scoped Classical in
/-- **The middles of sides on the inner end.** -/
theorem mem_edgeCentres_slot {v : slotPattern.Space} :
    v ∈ (slotPattern.collarSystem id).edgeCentres.filter (· ∈ {z | z.1.2 = 0}) ↔
      ∃ p : (Bool × Fin 4) × Fin 3, slotFace false p.1.1 p.1.2 (sideMiddlePoint p.2) = v := by
  rw [Finset.mem_filter, (wholeSegment Nat.one_pos).mem_edgeCentres_iff []]
  constructor
  · rintro ⟨⟨x, rfl⟩ | ⟨d, l, rfl⟩, h⟩
    · exact absurd h ((wholeSegment Nat.one_pos).edgePoint_height_ne_zero [] x)
    · obtain ⟨m, e, rfl⟩ := exists_eq_cellKind d
      exact ⟨((e, m), l), (innerSide_eq_slotFace m e l).symm⟩
  · rintro ⟨⟨⟨e, m⟩, l⟩, rfl⟩
    exact ⟨.inr ⟨_, l, innerSide_eq_slotFace m e l⟩, rfl⟩

open scoped Classical in
/-- **The middles of triangles on the inner end.** -/
theorem mem_faceCentres_slot {v : slotPattern.Space} :
    v ∈ (slotPattern.collarSystem id).faceCentres.filter (· ∈ {z | z.1.2 = 0}) ↔
      ∃ p : Bool × Fin 4, slotFace false p.1 p.2 stdSimplex.barycenter = v := by
  rw [Finset.mem_filter, (wholeSegment Nat.one_pos).mem_faceCentres_iff []]
  constructor
  · rintro ⟨⟨x, rfl⟩ | ⟨d, rfl⟩, h⟩
    · exact absurd h ((wholeSegment Nat.one_pos).facePoint_height_ne_zero [] x)
    · obtain ⟨m, e, rfl⟩ := exists_eq_cellKind d
      exact ⟨(e, m), rfl⟩
  · rintro ⟨⟨e, m⟩, rfl⟩
    exact ⟨.inr ⟨((⟨0, Nat.one_pos⟩, cellKind m), e), rfl⟩, rfl⟩

open scoped Classical in
/-- **The vertices on the inner end.** -/
theorem mem_vertexPoints_slot {v : slotPattern.Space} :
    v ∈ (slotPattern.collarSystem id).vertexPoints.filter (· ∈ {z | z.1.2 = 0}) ↔
      ∃ p : (Bool × Fin 4) × Fin 3, slotFace false p.1.1 p.1.2 (stdSimplex.vertex p.2) = v := by
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨h, h0⟩
    obtain ⟨t, i, rfl⟩ := (slotPattern.collarSystem id).mem_vertexPoints.1 h
    obtain ⟨d, p, hp⟩ := (wholeSegment Nat.one_pos).exists_doubleTri_vertex [] t i
    obtain ⟨m, e, rfl⟩ := exists_eq_cellKind d
    exact ⟨((e, m), p), Subtype.ext (Prod.ext hp.symm (Eq.symm h0))⟩
  · rintro ⟨⟨⟨e, m⟩, l⟩, rfl⟩
    obtain ⟨a, ha⟩ := exists_faceMapping_eq_slotFace false e m
    refine ⟨(slotPattern.collarSystem id).mem_vertexPoints.2 ⟨a.1, a.2.succAbove l, ?_⟩, rfl⟩
    rw [← ha, faceMapping, stdSimplex.map_vertex]

/-- **The states of a triangle** on an end are those of its sides. -/
theorem stateSet_slotFace {J I₀ : Type*} (st : J → J → J → Finset I₀) (μ : slotPattern.Space → J)
    (o e : Bool) (m : Fin 4) :
    stateSet (slotPattern.collarSystem id) st μ (slotFace o e m stdSimplex.barycenter) =
      st (μ (slotFace o e m (sideMiddlePoint 0))) (μ (slotFace o e m (sideMiddlePoint 1)))
        (μ (slotFace o e m (sideMiddlePoint 2))) := by
  obtain ⟨a, ha⟩ := exists_faceMapping_eq_slotFace o e m
  rw [← ha, ← ha, ← ha, ← ha, ← edgeCentre_succAbove, ← edgeCentre_succAbove,
    ← edgeCentre_succAbove]
  exact stateSet_faceCentre _ _ _ a.1 a.2

/-- The degrees of the sides of a triangle on an end. -/
theorem colourDeg_slotFace_one {G : Type*} [Group G] (ρ : PathDegree slotPattern.Space G)
    (o e : Bool) (m : Fin 4) :
    colourDeg ρ (slotPattern.collarSystem id) (slotFace o e m (sideMiddlePoint 1)) =
      colourDeg ρ (slotPattern.collarSystem id) (slotFace o e m (sideMiddlePoint 0)) *
        colourDeg ρ (slotPattern.collarSystem id) (slotFace o e m (sideMiddlePoint 2)) := by
  obtain ⟨a, ha⟩ := exists_faceMapping_eq_slotFace o e m
  have h := fun l : Fin 3 => colourDeg_edgeCentre ρ _ (slotPattern.isGlued_collarSystem id)
    (t := a.1) (Fin.strictMono_succAbove a.2 (Fin.strictMono_succAbove l
      (by decide : (0 : Fin 2) < 1)))
  simp only [edgeCentre_succAbove, ha] at h
  rw [h, h, h]
  exact ρ.deg_edge_trans _ _ _ _ _

end Inner

end FurtherTheorems.GraphHQFT

end
