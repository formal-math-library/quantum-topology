/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Change

/-!
# A tetrahedron in the collar of a region

Under the triangles on which a tetrahedron lies flat the region is pushed into itself, and the
tetrahedron, stretched along the collar, fills what is left.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.Fold.Filling`: the depth of the push.
* `FurtherTheorems.GraphHQFT.Region.Fold.place`: the tetrahedron in the collar.
-/

open Function Set DefectTQFT HQFT DefectTQFT.SurgeryHQFT FieldTheoryResults.RimSystem Manifold

universe v'

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region.Fold

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {ι : Type}
  {f : ι → C(stdSimplex ℝ (Fin 3), P.around.W)} (h : P.Fold f) (D : P.Model)

/-- The tetrahedron in the collar of the region. -/
def place : C(stdSimplex ℝ (Fin 4), P.around.W) where
  toFun y := D.place
    (D.collar (halfLineMk (h.slant.height y / (1 + h.slant.length y)), h.rimFlat y))
  continuous_toFun := by
    refine D.place.continuous.comp (D.isOpenEmbedding_collar.continuous.comp ?_)
    refine (continuous_halfLineMk.comp ?_).prodMk h.rimFlat.continuous
    exact h.slant.continuous_height.div (Slant.continuous_length.const_add 1) fun y => by
      have := Slant.length_nonneg (w := h.slant) (y := y)
      positivity

theorem place_apply (y : stdSimplex ℝ (Fin 4)) : h.place D y = D.place (D.collar
    (halfLineMk (h.slant.height y / (1 + h.slant.length y)), h.rimFlat y)) :=
  rfl

theorem div_nonneg_length (y : stdSimplex ℝ (Fin 4)) :
    0 ≤ h.slant.height y / (1 + h.slant.length y) :=
  div_nonneg Slant.height_nonneg (by linarith [Slant.length_nonneg (w := h.slant) (y := y)])

theorem injective_place : Injective (h.place D) := fun y y' e => by
  have e := D.isOpenEmbedding_collar.injective (D.injective_place e)
  have e₁ := congrArg (fun p => halfLineCoord p.1) e
  have e₂ : h.flat y = h.flat y' := congrArg (fun p => (p.2 : P.around.W)) e
  dsimp only at e₁
  rw [halfLineCoord_mk_of_nonneg (h.div_nonneg_length y),
    halfLineCoord_mk_of_nonneg (h.div_nonneg_length y'), h.length_congr e₂] at e₁
  refine h.eq_of_flat_eq e₂ ((div_left_inj' ?_).1 e₁)
  linarith [Slant.length_nonneg (w := h.slant) (y := y')]

/-- The new triangles stay where they are. -/
theorem place_new {i : Fin 4} (hi : 0 < h.slant.coord i) (q : stdSimplex ℝ (Fin 3)) :
    h.place D (tetraSide i q) = h.flat (tetraSide i q) := by
  rw [place_apply, Slant.height_eq_zero_iff.2 ⟨i, hi, tetraSide_apply_self i q⟩, zero_div,
    D.place_collar_zero]
  rfl

theorem range_place_subset : range (h.place D) ⊆ P.carrier := by
  rw [← D.range_place]
  rintro - ⟨y, rfl⟩
  exact mem_range_self _

/-- **The depth of a push** that leaves the place of the tetrahedron. -/
structure Filling where
  /-- The depth. -/
  depth : C(P.rim, ℝ)
  depth_index : ∀ i q, depth (P.rimFace (h.index i) q) = dip (h.slant.length (tetraSide i q))
  depth_old : ∀ j ∉ range h.index, ∀ q, depth (P.rimFace j q) = 0

theorem nonempty_filling (hP : P.IsRegular) : Nonempty h.Filling := by
  obtain ⟨δ, h₁, h₂⟩ := h.exists_depth hP
  exact ⟨⟨δ, h₁, h₂⟩⟩

namespace Filling

variable {h} (F : h.Filling)

theorem depth_rimFlat (y : stdSimplex ℝ (Fin 4)) :
    F.depth (h.rimFlat y) = dip (h.slant.length y) := by
  obtain ⟨i, q, e, e'⟩ := h.exists_face_eq y
  rw [← e', ← F.depth_index]
  exact congrArg F.depth (Subtype.ext e.symm)

theorem exists_rimFlat_or (y : P.rim) : (∃ z, h.rimFlat z = y) ∨ F.depth y = 0 := by
  obtain ⟨i, q, hq⟩ := mem_iUnion.1 y.2
  obtain rfl : P.rimFace i q = y := Subtype.ext hq
  by_cases hi : i ∈ range h.index
  · obtain ⟨i, rfl⟩ := hi
    exact .inl ⟨tetraSide i q, Subtype.ext (h.face_index_apply i q).symm⟩
  · exact .inr (F.depth_old i hi q)

theorem depth_nonneg (y : P.rim) : 0 ≤ F.depth y := by
  rcases F.exists_rimFlat_or y with ⟨z, rfl⟩ | hy
  · rw [depth_rimFlat]
    exact dip_nonneg Slant.length_nonneg
  · exact hy.ge

theorem depth_lt (y : P.rim) : F.depth y < 1 := by
  rcases F.exists_rimFlat_or y with ⟨z, rfl⟩ | hy
  · rw [depth_rimFlat]
    exact dip_lt_one Slant.length_nonneg
  · exact hy.trans_lt one_pos

/-- The vertices of the old triangles do not move. -/
theorem depth_vertex (j : P.Index) (l : Fin 3) :
    F.depth (P.rimFace j (stdSimplex.vertex l)) = 0 := by
  by_cases hj : j ∈ range h.index
  · obtain ⟨i, rfl⟩ := hj
    obtain ⟨m, hm, hm'⟩ := h.exists_ne (i.1.succAbove l)
    rw [depth_index, length_tetraSide, Slant.height_eq_zero_iff.2 ⟨m, hm', ?_⟩]
    · exact zero_div _
    · show stdSimplex.map i.1.succAbove (stdSimplex.vertex l) m = 0
      rw [stdSimplex.map_vertex]
      exact Pi.single_eq_of_ne hm _
  · exact F.depth_old j hj _

variable (D : P.Model)

/-- The old triangles are pushed to the other sides of the tetrahedron. -/
theorem place_old (i : {i // h.slant.coord i < 0}) (q : stdSimplex ℝ (Fin 3)) :
    h.place D (tetraSide i q) = D.push F.depth (P.face (h.index i) q) := by
  have e : P.face (h.index i) q = h.rimFlat (tetraSide i q) := h.face_index_apply i q
  rw [e, D.push_rim, F.depth_rimFlat, place_apply, dip, h.length_tetraSide]

/-- **The pushed region and the tetrahedron** fill the region. -/
theorem carrier_subset :
    P.carrier ⊆ D.push F.depth '' P.carrier ∪ range (h.place D) := fun w hw => by
  by_cases hw' : w ∈ D.push F.depth '' P.carrier
  · exact .inl hw'
  obtain ⟨⟨t, y⟩, hp, rfl⟩ := D.exists_collar_eq F.depth F.depth_nonneg F.depth_lt hw hw'
  rcases F.exists_rimFlat_or y with ⟨z, rfl⟩ | hy
  · have hl := Slant.length_nonneg (w := h.slant) (y := z)
    have ht := halfLineCoord_nonneg t
    rw [depth_rimFlat, dip, lt_div_iff₀ (by linarith)] at hp
    have ht' := mul_nonneg ht (by linarith : 0 ≤ 1 + h.slant.length z)
    refine .inr ⟨h.slant.slide z (halfLineCoord t * (1 + h.slant.length z)) ht' hp.le, ?_⟩
    have hz := Slant.slide_apply (w := h.slant) (y := z) ht' hp.le
    rw [place_apply, Slant.height_slide, Slant.length_eq hz, mul_div_cancel_right₀ _ (by linarith),
      halfLineMk_coord]
    exact congrArg (fun p => D.place (D.collar (t, p)))
      (Subtype.ext (h.flat_eq_iff.2 ⟨_, hz⟩).symm)
  · exact absurd (hp.trans_eq hy) (halfLineCoord_nonneg t).not_gt

/-- The pushed region meets the tetrahedron in the old triangles. -/
theorem exists_face_eq (hP : P.IsProper) {p : P.around.W} (hp : p ∈ P.carrier)
    {y : stdSimplex ℝ (Fin 4)} (e : D.push F.depth p = h.place D y) :
    ∃ i q, P.face (h.index i) q = p := by
  have h₁ := (D.mem_image_push_iff F.depth F.depth_nonneg F.depth_lt _).1 ⟨p, hp, e⟩
  rw [halfLineCoord_mk_of_nonneg (h.div_nonneg_length y), F.depth_rimFlat, dip] at h₁
  have hl := Slant.length_nonneg (w := h.slant) (y := y)
  have h₂ := (div_le_div_iff_of_pos_right (by linarith)).1 h₁
  obtain ⟨i, hi, e'⟩ := Slant.length_eq_height_iff.1 (h₂.antisymm Slant.height_le_length)
  obtain ⟨q, rfl⟩ := exists_tetraSide_eq e'
  refine ⟨⟨i, hi⟩, q, D.injOn_push F.depth F.depth_nonneg F.depth_lt (hP.face_mem _ q) hp ?_⟩
  rw [e, ← F.place_old D ⟨i, hi⟩ q]

end Filling

end FurtherTheorems.GraphHQFT.Region.Fold

end
