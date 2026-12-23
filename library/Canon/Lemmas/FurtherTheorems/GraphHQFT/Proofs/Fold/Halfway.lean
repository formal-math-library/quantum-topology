/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Half

/-!
# A region with two triangles cut in halves

Two triangles of a region with a common side are cut in halves, one after the other: first their
common side is pushed to the second one, then the first triangle is exchanged for its halves and the
gap, then the second triangle and the gap for the other halves.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.cut`: the region with the halves.
* `FurtherTheorems.GraphHQFT.Region.IsPair.firstFold`: the first triangle is exchanged.
* `FurtherTheorems.GraphHQFT.Region.IsPair.secondFold`: the second triangle is exchanged.

## Main results

* `FurtherTheorems.GraphHQFT.Region.isRegular_cut`: the region with the halves is regular.
-/

open Function Set DefectTQFT FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface
open scoped unitInterval

universe w' v'

noncomputable section

namespace FurtherTheorems.GraphHQFT

theorem creaseSlant_neg_iff (front o : Bool) (i : Fin 4) : (creaseSlant front o).coord i < 0 ↔
    i = midCorner front ∨ o = true ∧ i = apexCorner front := by
  revert i
  rw [forall_corner front, creaseSlant_mid, creaseSlant_apex, creaseSlant_end, creaseSlant_end]
  have h₁ : ∀ front, apexCorner front ≠ midCorner front := by decide
  have h₂ : ∀ front upper, endCorner front upper ≠ midCorner front := by decide
  have h₃ : ∀ front upper, endCorner front upper ≠ apexCorner front := by decide
  cases o <;> norm_num [hemisphere, h₁ front, h₂ front, h₃ front]

theorem creaseSlant_pos_iff (front o : Bool) (i : Fin 4) : 0 < (creaseSlant front o).coord i ↔
    (∃ upper, i = endCorner front upper) ∨ o = false ∧ i = apexCorner front := by
  revert i
  rw [forall_corner front, creaseSlant_mid, creaseSlant_apex, creaseSlant_end, creaseSlant_end]
  have h₁ : ∀ front, midCorner front ≠ apexCorner front := by decide
  have h₂ : ∀ front upper, midCorner front ≠ endCorner front upper := by decide
  have h₃ : ∀ front upper, apexCorner front ≠ endCorner front upper := by decide
  cases o <;> norm_num [hemisphere, h₁ front, h₂ front, h₃ front]

theorem tetraSide_barycenter_apply (i j : Fin 4) :
    tetraSide i (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) j = if j = i then 0 else 3⁻¹ := by
  split_ifs with h
  · exact h ▸ tetraSide_apply_self _ _
  · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq h
    exact (stdSimplex.map_succAbove_apply i _ m).trans (by simp)

/-- The barycentres of the halves in the square. -/
theorem crease_end_barycenter (front o upper : Bool) :
    (crease front o (tetraSide (endCorner front upper) stdSimplex.barycenter)).1 =
      (hemisphere o * 3⁻¹, bif upper then -3⁻¹ else 3⁻¹) := by
  have h₁ : ∀ front upper, apexCorner front ≠ endCorner front upper := by decide
  have h₂ : ∀ front, endCorner front true ≠ endCorner front false := by decide
  have h₃ := h₂ front
  show (min _ _ + _ * _, _ - _) = _
  simp only [tetraSide_barycenter_apply]
  cases upper <;> norm_num [h₁ front, h₃, h₃.symm]

/-- The barycentre of the gap. -/
theorem crease_apex_barycenter (front : Bool) :
    (crease front true (tetraSide (apexCorner front) stdSimplex.barycenter)).1 = (3⁻¹, 0) := by
  have h₁ : ∀ front upper, endCorner front upper ≠ apexCorner front := by decide
  show (min _ _ + _ * _, _ - _) = _
  simp only [tetraSide_barycenter_apply]
  norm_num [h₁ front]

/-- The barycentre of the pushed triangle. -/
theorem crease_mid_barycenter (front : Bool) :
    (crease front true (tetraSide (midCorner front) stdSimplex.barycenter)).1 = (2 / 3, 0) := by
  have h₁ : ∀ front upper, endCorner front upper ≠ midCorner front := by decide
  have h₂ : ∀ front, apexCorner front ≠ midCorner front := by decide
  show (min _ _ + _ * _, _ - _) = _
  simp only [tetraSide_barycenter_apply]
  norm_num [h₁ front, h₂ front, hemisphere]

theorem creaseSlant_exists_ne (front o : Bool) (i : Fin 4) :
    ∃ j ≠ i, 0 < (creaseSlant front o).coord j := by
  by_cases hi : endCorner front false = i
  · exact ⟨endCorner front true, hi ▸ (by decide : ∀ front, endCorner front true ≠
      endCorner front false) front, (creaseSlant_pos_iff ..).2 (.inl ⟨_, rfl⟩)⟩
  · exact ⟨endCorner front false, hi, (creaseSlant_pos_iff ..).2 (.inl ⟨_, rfl⟩)⟩

namespace Region

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x}

/-- The triangles of a region with two triangles replaced. -/
def cutWith (P : Region X x) (c : Bool → P.Index)
    (g : Bool × Bool → C(stdSimplex ℝ (Fin 3), P.around.W)) :
    {i // i ∉ range c} ⊕ Bool × Bool → C(stdSimplex ℝ (Fin 3), P.around.W) :=
  Sum.elim (fun i => P.face i) g

/-- **The region with two triangles cut in halves.** -/
def cut (P : Region X x) (c : Bool → P.Index) (front : Bool) : Region X x :=
  P.withTriangles (P.cutWith c fun z => (P.face (c z.1)).comp (half front z.2))

namespace IsPair

variable {c : Bool → P.Index} {front : Bool} (h : P.IsPair c front)

/-- The flat tetrahedra in the region. -/
def flat (o : Bool) : C(stdSimplex ℝ (Fin 4), P.around.W) :=
  h.chart.comp (crease front o)

theorem flat_apex (o : Bool) :
    (h.flat o).comp (tetraSide (apexCorner front)) =
      (h.flat true).comp (tetraSide (apexCorner front)) :=
  ContinuousMap.ext fun q => congrArg h.chart (crease_apex front o q)

theorem flat_end (o upper : Bool) : (h.flat o).comp (tetraSide (endCorner front (!upper))) =
    (P.face (c o)).comp (half front upper) :=
  ContinuousMap.ext fun q => (congrArg h.chart (diamondHalf_half front o upper q)).symm.trans
    (h.chart_half o _)

/-- The triangles with their common side pushed to one of them. -/
def pushed : P.Index → C(stdSimplex ℝ (Fin 3), P.around.W) :=
  extend c (fun o => (h.flat o).comp (tetraSide (midCorner front))) P.face

theorem pushed_apply (o : Bool) :
    h.pushed (c o) = (h.flat o).comp (tetraSide (midCorner front)) :=
  h.injective.extend_apply ..

theorem pushed_of_notMem {i : P.Index} (hi : i ∉ range c) : h.pushed i = P.face i :=
  extend_apply' _ _ _ hi

theorem nonempty_pushIsotopy (hP : P.IsRegular) : Nonempty (P.RimIsotopy h.pushed P.path) :=
  h.nonempty_rimIsotopy hP bulge bijective_bulge bulge_zero bulge_of_eq
    (fun _ => h.pushed_of_notMem) fun o q =>
      (DFunLike.congr_fun (h.pushed_apply o) q).trans (congrArg h.chart (bulge_one front o q).symm)

/-- **The triangles with the halves of the first one**: the rest of the second one, pushed, is there
and the gap. -/
def halfway : Bool × Bool → C(stdSimplex ℝ (Fin 3), P.around.W)
  | (false, upper) => (h.flat false).comp (tetraSide (endCorner front (!upper)))
  | (true, false) => (h.flat true).comp (tetraSide (apexCorner front))
  | (true, true) => (h.flat true).comp (tetraSide (midCorner front))

/-- The region with the pushed triangles. -/
abbrev pushedRegion : Region X x :=
  P.withFaces h.pushed P.path

theorem isRegular_pushed (hP : P.IsRegular) : h.pushedRegion.IsRegular :=
  (h.nonempty_pushIsotopy hP).some.isRegular hP

theorem face_first (i : {i // (creaseSlant front false).coord i < 0}) :
    h.pushedRegion.face (c false) = (h.flat false).comp (tetraSide i) := by
  obtain ⟨i, hi⟩ := i
  obtain rfl := ((creaseSlant_neg_iff ..).1 hi).resolve_right fun h => Bool.false_ne_true h.1
  exact h.pushed_apply false

/-- **The first triangle is exchanged for its halves and the gap.** -/
def firstFold (hP : P.IsRegular) : h.pushedRegion.Fold (P.cutWith c h.halfway) where
  slant := creaseSlant front false
  exists_ne := creaseSlant_exists_ne front false
  flat := h.flat false
  flat_eq_iff := h.chart_crease_eq_iff hP
  index _ := c false
  face_index := h.face_first
  length_eq := (h.isRegular_pushed hP).length_eq_zero (creaseSlant_exists_ne front false)
    (h.chart_crease_eq_iff hP) h.face_first
  exists_old j hj := by
    by_cases hj' : j ∈ range c
    · obtain ⟨o, rfl⟩ := hj'
      cases o
      · exact absurd ⟨⟨midCorner front, (creaseSlant_neg_iff ..).2 (.inl rfl)⟩, rfl⟩ hj
      · exact ⟨.inr (true, true), (h.pushed_apply true).symm⟩
    · exact ⟨.inl ⟨j, hj'⟩, (h.pushed_of_notMem hj').symm⟩
  exists_new i hi := by
    rcases (creaseSlant_pos_iff ..).1 hi with ⟨upper, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨.inr (false, !upper), by cases upper <;> rfl⟩
    · exact ⟨.inr (true, false), (h.flat_apex false).symm⟩
  face_cases l := by
    rcases l with ⟨j, hj⟩ | ⟨_ | _, upper⟩
    · exact .inl ⟨j, fun ⟨_, e⟩ => hj ⟨false, e⟩, (h.pushed_of_notMem hj).symm⟩
    · exact .inr ⟨_, (creaseSlant_pos_iff ..).2 (.inl ⟨!upper, rfl⟩), rfl⟩
    · cases upper
      · exact .inr ⟨_, (creaseSlant_pos_iff ..).2 (.inr ⟨rfl, rfl⟩), (h.flat_apex false).symm⟩
      · exact .inl ⟨c true, fun ⟨_, e⟩ => h.ne e.symm, (h.pushed_apply true).symm⟩

omit h in
/-- Other triangles with different barycentres in the square. -/
theorem injective_cutWith (h : P.IsPair c front) (hP : P.IsRegular)
    {g : Bool × Bool → C(stdSimplex ℝ (Fin 3), P.around.W)} {b : Bool × Bool → Diamond}
    (hb : Injective b) (hb' : ∀ z, |(b z).1.1| + |(b z).1.2| < 1)
    (hg : ∀ z, g z stdSimplex.barycenter = h.chart (b z)) : Injective (P.cutWith c g) := by
  rintro (i | z) (j | z') e
  · exact congrArg Sum.inl (Subtype.ext (hP.isProper.injective_face e))
  · exact absurd ((hg z').symm.trans (DFunLike.congr_fun e _).symm)
      (h.chart_ne_face hP (hb' z') i.2 _)
  · exact absurd ((hg z).symm.trans (DFunLike.congr_fun e _)) (h.chart_ne_face hP (hb' z) j.2 _)
  · exact congrArg Sum.inr (hb (h.eq_of_chart_eq hP (hb' z)
      ((hg z).symm.trans ((DFunLike.congr_fun e _).trans (hg z')))))

theorem flat_vertex_notMem (hP : P.IsRegular)
    (hm : P.face (c true) (sideMiddlePoint (cutSide front)) ∉ P.graph) (o : Bool) (r : Fin 4) :
    h.flat o (stdSimplex.vertex r) ∉ P.graph := by
  by_cases hr : r = midCorner front
  · subst hr
    have e : crease front o (stdSimplex.vertex (midCorner front)) =
        diamondHalf (cutSide front) true (sideMiddlePoint (cutSide front)) := by
      have h₁ : ∀ front, apexCorner front ≠ midCorner front := by decide
      have h₂ : ∀ front upper, endCorner front upper ≠ midCorner front := by decide
      have key : ∀ r, r ≠ midCorner front →
          stdSimplex.vertex (S := ℝ) (midCorner front) r = 0 := fun r hr => Pi.single_eq_of_ne hr _
      refine Subtype.ext (Prod.ext ?_ ?_)
      · show min _ _ + _ * _ = _ * sideMiddlePoint (cutSide front) (cutSide front)
        rw [key _ (h₁ front), key _ (h₂ front _), key _ (h₂ front _), sideMiddlePoint_apply,
          if_pos rfl, mul_zero, mul_zero, min_self, add_zero]
      · show _ - _ = sideMiddlePoint (cutSide front) _ - sideMiddlePoint (cutSide front) _
        rw [key _ (h₂ front _), key _ (h₂ front _), sideMiddlePoint_apply, sideMiddlePoint_apply,
          if_neg (Fin.succAbove_ne _ _), if_neg (Fin.succAbove_ne _ _), sub_self, sub_self]
    rwa [show h.flat o _ = h.chart _ from congrArg h.chart e, h.chart_half]
  · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hr
    have e : h.pushed (c o) (stdSimplex.vertex m) = h.flat o (stdSimplex.vertex _) :=
      (DFunLike.congr_fun (h.pushed_apply o) _).trans (congrArg (h.flat o) (tetraSide_vertex _ m))
    exact e ▸ (h.isRegular_pushed hP).vertex_notMem (c o) m

/-- The region with the halves of the first triangle is regular. -/
theorem isRegular_halfway (hP : P.IsRegular)
    (hm : P.face (c true) (sideMiddlePoint (cutSide front)) ∉ P.graph) :
    (P.withTriangles (P.cutWith c h.halfway)).IsRegular := by
  let b : Bool × Bool → Diamond
    | (false, upper) =>
      crease front false (tetraSide (endCorner front (!upper)) stdSimplex.barycenter)
    | (true, false) => crease front true (tetraSide (apexCorner front) stdSimplex.barycenter)
    | (true, true) => crease front true (tetraSide (midCorner front) stdSimplex.barycenter)
  let v : Bool × Bool → ℝ × ℝ
    | (false, upper) => (-3⁻¹, bif upper then 3⁻¹ else -3⁻¹)
    | (true, false) => (3⁻¹, 0)
    | (true, true) => (2 / 3, 0)
  have hb : ∀ z, (b z).1 = v z := by
    rintro ⟨_ | _, _ | _⟩
    · exact (crease_end_barycenter ..).trans (by simp [v, hemisphere])
    · exact (crease_end_barycenter ..).trans (by simp [v, hemisphere])
    · exact crease_apex_barycenter front
    · exact crease_mid_barycenter front
  refine (h.firstFold hP).isRegular (h.isRegular_pushed hP)
    (h.injective_cutWith hP (b := b) (fun z z' e => ?_) (fun z => ?_) ?_) ?_
  · have e := (hb z).symm.trans ((congrArg Subtype.val e).trans (hb z'))
    rcases z with ⟨_ | _, _ | _⟩ <;> rcases z' with ⟨_ | _, _ | _⟩ <;>
      first | rfl | norm_num [v] at e
  · rw [hb]
    rcases z with ⟨_ | _, _ | _⟩ <;> norm_num [v, abs_of_pos]
  · rintro ⟨_ | _, _ | _⟩ <;> rfl
  · rintro (i | ⟨_ | _, _ | _⟩) m
    · exact hP.vertex_notMem i m
    all_goals
      refine (congrArg (h.flat _) (tetraSide_vertex _ m)).symm ▸ h.flat_vertex_notMem hP hm _ _

/-- The region with the halves of the first triangle. -/
abbrev halfwayRegion : Region X x :=
  P.withTriangles (P.cutWith c h.halfway)

/-- The pushed triangle and the gap as sides of a tetrahedron. -/
def secondIndex (i : {i // (creaseSlant front true).coord i < 0}) : h.halfwayRegion.Index :=
  .inr (true, i.1 = midCorner front)

theorem face_second (i : {i // (creaseSlant front true).coord i < 0}) :
    h.halfwayRegion.face (h.secondIndex i) = (h.flat true).comp (tetraSide i) := by
  obtain ⟨i, hi⟩ := i
  rcases (creaseSlant_neg_iff ..).1 hi with rfl | ⟨-, rfl⟩
  · rw [secondIndex, decide_eq_true rfl]
    rfl
  · rw [secondIndex, decide_eq_false ((by decide : ∀ front, apexCorner front ≠ midCorner front) _)]
    rfl

theorem mem_range_secondIndex {l : h.halfwayRegion.Index} :
    l ∈ range h.secondIndex ↔ ∃ b, l = .inr (true, b) := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨_ | _, rfl⟩
    · exact ⟨⟨apexCorner front, (creaseSlant_neg_iff ..).2 (.inr ⟨rfl, rfl⟩)⟩, by
        rw [secondIndex, decide_eq_false ((by decide : ∀ front, apexCorner front ≠
          midCorner front) _)]⟩
    · exact ⟨⟨midCorner front, (creaseSlant_neg_iff ..).2 (.inl rfl)⟩, by
        rw [secondIndex, decide_eq_true rfl]⟩

/-- **The second triangle, pushed, and the gap are exchanged for its halves.** -/
def secondFold (hP : P.IsRegular)
    (hm : P.face (c true) (sideMiddlePoint (cutSide front)) ∉ P.graph) :
    h.halfwayRegion.Fold (P.cut c front).face where
  slant := creaseSlant front true
  exists_ne := creaseSlant_exists_ne front true
  flat := h.flat true
  flat_eq_iff := h.chart_crease_eq_iff hP
  index := h.secondIndex
  face_index := h.face_second
  length_eq := (h.isRegular_halfway hP hm).length_eq_zero (creaseSlant_exists_ne front true)
    (h.chart_crease_eq_iff hP) h.face_second
  exists_old j hj := by
    rw [mem_range_secondIndex] at hj
    rcases j with i | ⟨_ | _, b⟩
    · exact ⟨.inl i, rfl⟩
    · exact ⟨.inr (false, b), (h.flat_end false b).symm⟩
    · exact absurd ⟨b, rfl⟩ hj
  exists_new i hi := by
    obtain ⟨upper, rfl⟩ := ((creaseSlant_pos_iff ..).1 hi).resolve_right fun h =>
      Bool.false_ne_true h.1.symm
    cases upper
    exacts [⟨.inr (true, true), (h.flat_end true true).symm⟩,
      ⟨.inr (true, false), (h.flat_end true false).symm⟩]
  face_cases l := by
    rcases l with i | ⟨_ | _, b⟩
    · exact .inl ⟨.inl i, fun hi => (nomatch h.mem_range_secondIndex.1 hi), rfl⟩
    · exact .inl ⟨.inr (false, b), fun hi => (nomatch h.mem_range_secondIndex.1 hi),
        (h.flat_end false b).symm⟩
    · exact .inr ⟨_, (creaseSlant_pos_iff ..).2 (.inl ⟨!b, rfl⟩), (h.flat_end true b).symm⟩

end IsPair

/-- The region with the halves is regular. -/
theorem isRegular_cut {c : Bool → P.Index} {front : Bool} (hP : P.IsRegular)
    (h : P.IsPair c front) (hm : P.face (c true) (sideMiddlePoint (cutSide front)) ∉ P.graph) :
    (P.cut c front).IsRegular := by
  refine (h.secondFold hP hm).isRegular (h.isRegular_halfway hP hm)
    (h.injective_cutWith hP (b := fun z => crease front z.1
      (tetraSide (endCorner front (!z.2)) stdSimplex.barycenter)) (fun z z' e => ?_) (fun z => ?_)
        fun z => (DFunLike.congr_fun (h.flat_end z.1 z.2) _).symm) ?_
  · have e := (crease_end_barycenter ..).symm.trans
      ((congrArg Subtype.val e).trans (crease_end_barycenter ..))
    rcases z with ⟨_ | _, _ | _⟩ <;> rcases z' with ⟨_ | _, _ | _⟩ <;>
      first | rfl | norm_num [hemisphere] at e
  · rw [crease_end_barycenter]
    rcases z with ⟨_ | _, _ | _⟩ <;> norm_num [hemisphere, abs_of_pos]
  · rintro (i | ⟨o, upper⟩) m
    · exact hP.vertex_notMem i m
    · have e : (P.cut c front).face (.inr (o, upper)) (stdSimplex.vertex m) =
          h.flat o (stdSimplex.vertex _) := (DFunLike.congr_fun (h.flat_end o upper) _).symm.trans
        (congrArg (h.flat o) (tetraSide_vertex _ m))
      exact e ▸ h.flat_vertex_notMem hP hm _ _

end Region

end FurtherTheorems.GraphHQFT

end
