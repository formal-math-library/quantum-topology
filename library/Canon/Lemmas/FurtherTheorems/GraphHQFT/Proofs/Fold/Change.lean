/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Slant
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.PushPart
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Series.Ring

/-!
# Triangles exchanged across a flat tetrahedron

A tetrahedron lies flat on some triangles of a region, which are its sides on one side.  The sides
on the other side take their place.  The region is pushed into itself under the old triangles, and
the tetrahedron fills what is left.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.Fold`: the flat tetrahedron.
* `FurtherTheorems.GraphHQFT.Region.Fold.place`: the tetrahedron in the collar of the region.

## Main results

* `FurtherTheorems.GraphHQFT.Region.Fold.exists_depth`: the depth of the push.
-/

open Function Set DefectTQFT HQFT DefectTQFT.SurgeryHQFT DefectTQFT.TetraSystem FieldTheoryResults.RimSystem
  Manifold

universe v'

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- A side of a tetrahedron. -/
def tetraSide (i : Fin 4) : C(stdSimplex ℝ (Fin 3), stdSimplex ℝ (Fin 4)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩

theorem tetraSide_apply_self (i : Fin 4) (q : stdSimplex ℝ (Fin 3)) : tetraSide i q i = 0 :=
  stdSimplex.map_succAbove_apply_self i q

theorem exists_tetraSide_eq {i : Fin 4} {y : stdSimplex ℝ (Fin 4)} (h : y i = 0) :
    ∃ q, tetraSide i q = y :=
  stdSimplex.exists_map_succAbove_eq i y h

namespace Region

variable {X : Type v'} [TopologicalSpace X] {x : X} (P : Region X x) {ι : Type}
  (f : ι → C(stdSimplex ℝ (Fin 3), P.around.W))

/-- **A tetrahedron folded flat** onto some triangles of a region: the triangles `f` are those of
the region, but for the sides on one side of the tetrahedron, which those on the other side
replace. -/
structure Fold where
  /-- The direction of the fold. -/
  slant : Slant
  exists_ne : ∀ i, ∃ j ≠ i, 0 < slant.coord j
  /-- The flat tetrahedron. -/
  flat : C(stdSimplex ℝ (Fin 4), P.around.W)
  flat_eq_iff : ∀ {y y'}, flat y = flat y' ↔ ∃ s, ∀ i, y' i = y i + s * slant.coord i
  /-- The old triangles. -/
  index : {i // slant.coord i < 0} → P.Index
  face_index : ∀ i, P.face (index i) = flat.comp (tetraSide i)
  length_eq : ∀ i q j q', j ∉ range index → P.face (index i) q = P.face j q' →
    slant.length (tetraSide i q) = 0
  exists_old : ∀ j ∉ range index, ∃ l, f l = P.face j
  exists_new : ∀ i, 0 < slant.coord i → ∃ l, f l = flat.comp (tetraSide i)
  face_cases : ∀ l, (∃ j ∉ range index, f l = P.face j) ∨
    ∃ i, 0 < slant.coord i ∧ f l = flat.comp (tetraSide i)

namespace Fold

variable {P f} (h : P.Fold f)

theorem face_index_apply (i : {i // h.slant.coord i < 0}) (q : stdSimplex ℝ (Fin 3)) :
    P.face (h.index i) q = h.flat (tetraSide i q) :=
  DFunLike.congr_fun (h.face_index i) q

theorem length_tetraSide (i : {i // h.slant.coord i < 0}) (q : stdSimplex ℝ (Fin 3)) :
    h.slant.length (tetraSide i q) = h.slant.height (tetraSide i q) :=
  Slant.length_eq_height_iff.2 ⟨i, i.2, tetraSide_apply_self _ _⟩

/-- Every point of the flat tetrahedron is on an old triangle. -/
theorem exists_face_eq (y : stdSimplex ℝ (Fin 4)) : ∃ i q, P.face (h.index i) q = h.flat y ∧
    h.slant.length (tetraSide i q) = h.slant.length y := by
  obtain ⟨i, hi, e⟩ := Slant.length_eq_height_iff.1 ((Slant.length_eq (Slant.slide_apply
    (w := h.slant) (y := y) Slant.length_nonneg le_rfl)).trans
      (Slant.height_slide Slant.length_nonneg le_rfl).symm)
  obtain ⟨q, hq⟩ := exists_tetraSide_eq e
  refine ⟨⟨i, hi⟩, q, ?_, ?_⟩
  · rw [face_index_apply, hq]
    exact (h.flat_eq_iff.2 ⟨_, Slant.slide_apply Slant.length_nonneg le_rfl⟩).symm
  · rw [hq]
    exact Slant.length_eq (Slant.slide_apply Slant.length_nonneg le_rfl)

theorem length_congr {y y' : stdSimplex ℝ (Fin 4)} (e : h.flat y = h.flat y') :
    h.slant.length y = h.slant.length y' := by
  obtain ⟨s, hs⟩ := h.flat_eq_iff.1 e
  exact (Slant.length_eq hs).symm

theorem eq_of_flat_eq {y y' : stdSimplex ℝ (Fin 4)} (e : h.flat y = h.flat y')
    (e' : h.slant.height y = h.slant.height y') : y = y' := by
  obtain ⟨s, hs⟩ := h.flat_eq_iff.1 e
  have hs₀ : s = 0 := by linarith [Slant.height_eq_add hs]
  exact stdSimplex.ext (funext fun i => by simpa [hs₀] using (hs i).symm)

theorem flat_mem (y : stdSimplex ℝ (Fin 4)) : h.flat y ∈ P.rim := by
  obtain ⟨i, q, e, -⟩ := h.exists_face_eq y
  exact mem_iUnion.2 ⟨_, q, e⟩

/-- The flat tetrahedron on the union of the triangles. -/
def rimFlat : C(stdSimplex ℝ (Fin 4), P.rim) :=
  ⟨fun y => ⟨h.flat y, h.flat_mem y⟩, h.flat.continuous.subtype_mk _⟩

theorem index_injective : Injective h.index := fun i i' e => by
  have e₁ : h.flat (tetraSide i stdSimplex.barycenter) =
      h.flat (tetraSide i' stdSimplex.barycenter) := by
    rw [← h.face_index_apply, ← h.face_index_apply, e]
  have e₂ := h.eq_of_flat_eq e₁ (by
    rw [← length_tetraSide, ← length_tetraSide, h.length_congr e₁])
  exact Subtype.ext ((faceMiddle_eq_zero_iff _ _).1
    ((congrArg (· i.1) e₂).symm.trans (tetraSide_apply_self _ _)))

/-- The depth of the push under a segment of given length. -/
def dip (l : ℝ) : ℝ :=
  l / (1 + l)

theorem dip_nonneg {l : ℝ} (hl : 0 ≤ l) : 0 ≤ dip l :=
  div_nonneg hl (by linarith)

theorem dip_lt_one {l : ℝ} (hl : 0 ≤ l) : dip l < 1 :=
  (div_lt_one (by linarith)).2 (by linarith)

/-- **The depth of the push** under the old triangles. -/
theorem exists_depth (hP : P.IsRegular) : ∃ δ : C(P.rim, ℝ),
    (∀ i q, δ (P.rimFace (h.index i) q) = dip (h.slant.length (tetraSide i q))) ∧
      ∀ j ∉ range h.index, ∀ q, δ (P.rimFace j q) = 0 := by
  classical
  obtain ⟨n, e, -⟩ := hP.isClosedPattern
  have : Finite P.Index := .of_equiv _ e
  have hd : ∀ i : {i // h.slant.coord i < 0},
      Continuous fun q => dip (h.slant.length (tetraSide i q)) := fun i => by
    have hc : Continuous fun q => h.slant.length (tetraSide i q) :=
      Slant.continuous_length.comp (tetraSide i).continuous
    exact hc.div (hc.const_add 1) fun q => by
      have := Slant.length_nonneg (w := h.slant) (y := tetraSide i q)
      positivity
  obtain ⟨g, hg, hg'⟩ : ∃ g : P.Index → C(stdSimplex ℝ (Fin 3), ℝ),
      (∀ i, g (h.index i) = ⟨_, hd i⟩) ∧ ∀ j ∉ range h.index, g j = 0 :=
    ⟨extend h.index (fun i => ⟨_, hd i⟩) 0, fun i => h.index_injective.extend_apply _ _ i,
      fun j hj => extend_apply' _ _ _ hj⟩
  obtain ⟨δ, hδ⟩ := exists_map_of_faces (f := P.rimFace) (g := g)
    (fun y => by
      obtain ⟨i, q, hq⟩ := mem_iUnion.1 y.2
      exact ⟨i, q, Subtype.ext hq⟩) fun i j q r hij => by
    have hij : P.face i q = P.face j r := congrArg Subtype.val hij
    have h0 : dip 0 = 0 := zero_div _
    by_cases hi : i ∈ range h.index <;> by_cases hj : j ∈ range h.index
    · obtain ⟨i, rfl⟩ := hi
      obtain ⟨j, rfl⟩ := hj
      rw [face_index_apply, face_index_apply] at hij
      rw [hg, hg]
      exact congrArg dip (h.length_congr hij)
    · obtain ⟨i, rfl⟩ := hi
      rw [hg, hg' j hj]
      exact (congrArg dip (h.length_eq i q j r hj hij)).trans h0
    · obtain ⟨j, rfl⟩ := hj
      rw [hg, hg' i hi]
      exact ((congrArg dip (h.length_eq j r i q hi hij.symm)).trans h0).symm
    · rw [hg' i hi, hg' j hj]
      rfl
  refine ⟨δ, fun i q => ?_, fun i hi q => ?_⟩
  · rw [hδ, hg]
    rfl
  · rw [hδ, hg' i hi]
    rfl

end Fold

end Region

end FurtherTheorems.GraphHQFT

end
