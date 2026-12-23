/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Regular
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Slide.Isotopy

/-!
# The signs of the triangles of a region

All systems of a region leave it at a triangle in the same direction.  When triangles are exchanged
across a flat tetrahedron, the old triangles give the signs of the new ones.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.IsOutgoing`: the sign of a triangle.

## Main results

* `FurtherTheorems.GraphHQFT.Region.IsRegular.exists_isOutgoing`: every triangle has a sign.
* `FurtherTheorems.GraphHQFT.Region.Fold.isOutgoing_new`: the signs of the new triangles.
-/

open Function Set DefectTQFT HQFT DefectTQFT.TetraSystem FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface
open FieldTheoryResults.Orbifold (faceMapping outgoing_eq_of_faceMapping)

universe w' v'

noncomputable section

namespace FurtherTheorems.GraphHQFT

theorem map_succAbove_barycenter (m : Fin 3) :
    stdSimplex.map m.succAbove (stdSimplex.barycenter : stdSimplex ℝ (Fin 2)) = sideMiddlePoint m :=
  stdSimplex.ext (funext fun r => by
    rw [sideMiddlePoint_apply]
    rcases Fin.eq_self_or_eq_succAbove m r with rfl | ⟨r, rfl⟩
    · exact (stdSimplex.map_succAbove_apply_self _ _).trans (if_pos rfl).symm
    · rw [if_neg (Fin.succAbove_ne _ _)]
      exact (stdSimplex.map_succAbove_apply _ _ _).trans (by simp))

namespace Region

variable {X : Type v'} [TopologicalSpace X] {x : X} (P : Region X x) {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G)

/-- **The sign of a triangle**: systems leave the region there in the direction of its
orientation. -/
def IsOutgoing (i : P.Index) (b : Bool) : Prop :=
  ∀ (S : P.System φ) e, S.system.mate e = none →
    (∀ q, S.place (faceMapping S.system e q) = P.face i q) → S.system.outgoing e = b

variable {P φ} {ι : Type} {f : ι → C(stdSimplex ℝ (Fin 3), P.around.W)}

/-- Systems of regions with the same union of the triangles have one sign at a common triangle. -/
theorem outgoing_eq (hP : P.IsRegular) (hr : (P.withTriangles f).rim = P.rim) (S : P.System φ)
    (S' : (P.withTriangles f).System φ) {a b} (ha : S.system.mate a = none)
    (hb : S'.system.mate b = none)
    (hab : ∀ q, S.place (faceMapping S.system a q) = S'.place (faceMapping S'.system b q)) :
    S.system.outgoing a = S'.system.outgoing b := by
  obtain ⟨D⟩ := hP.nonempty_model
  let D' : (P.withTriangles f).Model := ⟨D.cob, D.isEmpty_out, D.place, D.injective_place,
    D.range_place, D.image_boundary.trans hr.symm, D.isLocalCycleAt_iff⟩
  refine outgoing_eq_of_faceMapping (V := D.bordism) (S.isOriented_onModel D)
    (S'.isOriented_onModel D') (a := a) (b := b) ha hb (funext fun q => D.injective_place ?_)
  exact (S.place_toModel D _).trans ((hab q).trans (S'.place_toModel D' _).symm)

/-- A triangle has one sign. -/
theorem IsOutgoing.eq {i : P.Index} {b b' : Bool} (h : P.IsOutgoing φ i b)
    (hP : P.IsRegular) (h' : P.IsOutgoing φ i b') : b = b' := by
  obtain ⟨S, -⟩ := hP.exists_system φ
  obtain ⟨a, ha, hai⟩ := S.exists_faceMapping_eq hP.isProper i
  exact (h S a ha hai).symm.trans (h' S a ha hai)

/-- **Every triangle has a sign**, and the signs direct the gluing of the triangles. -/
theorem IsRegular.exists_isOutgoing (hP : P.IsRegular) (φ : FundamentalGroup.Concat X x ≃* G)
    {n : ℕ} {e : Fin n ≃ P.Index} {positive : Fin n → Bool} {mate : Fin n × Fin 3 → Fin n × Fin 3}
    (H : IsClosedPattern (fun i => P.rimFace (e i)) positive mate) :
    ∃ σ : P.Index → Bool, (∀ i, P.IsOutgoing φ i (σ i)) ∧
      IsClosedPattern (fun i => P.rimFace (e i)) (fun i => !σ (e i)) mate := by
  obtain ⟨S, -⟩ := hP.exists_system φ
  choose a ha ha' using S.exists_faceMapping_eq hP.isProper
  refine ⟨fun i => S.system.outgoing (a i), fun i S' b hb hb' => (outgoing_eq (f := P.face) hP rfl
    S S' (ha i) hb fun q => (ha' i q).trans (hb' q).symm).symm, ?_⟩
  have hr : ∀ q : P.rim, (q : P.around.W) ∈ range S.place := fun q =>
    S.range_place ▸ hP.rim_subset q.2
  let j : C(P.rim, S.Space) := ⟨fun q => S.isEmbedding.toHomeomorph.symm ⟨q, hr q⟩,
    S.isEmbedding.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk hr)⟩
  have hj : ∀ q, S.place (j q) = q := fun q =>
    congrArg Subtype.val (S.isEmbedding.toHomeomorph.apply_symm_apply ⟨q, hr q⟩)
  refine isClosedPattern_freeSigns H S.system (j := j) (fun q q' h => Subtype.ext
    ((hj q).symm.trans ((congrArg S.place h).trans (hj q')))) (fun i => a (e i)) (fun i => ha _)
      (fun i => ContinuousMap.ext fun q => S.isEmbedding.injective
        ((ha' _ q).trans (hj (P.rimFace (e i) q)).symm)) fun b hb => ?_
  obtain ⟨i, hi⟩ := (S.mem_freeFaces _).1 ⟨b, hb, rfl⟩
  refine ⟨e.symm i, eq_of_mem_range (ha _) (q := stdSimplex.barycenter) (S.isEmbedding.injective
    ((hi _).trans (Eq.trans ?_ (ha' _ _).symm)))⟩
  rw [e.apply_symm_apply]

/-- Triangles keep their signs along an isotopy. -/
theorem RimIsotopy.isOutgoing {f : P.Index → C(stdSimplex ℝ (Fin 3), P.around.W)}
    {η : ∀ q, Path (P.map q) x} (h : P.RimIsotopy f η) (hP : P.IsRegular) {i : P.Index} {b : Bool}
    (hb : P.IsOutgoing φ i b) : (P.withFaces f η).IsOutgoing φ i b := by
  obtain ⟨S, -⟩ := hP.exists_system φ
  obtain ⟨D⟩ := hP.nonempty_model
  obtain ⟨a, ha, hai⟩ := S.exists_faceMapping_eq hP.isProper i
  intro S' e he hei
  rw [← hb S a ha hai]
  refine (outgoing_eq (P := P.withFaces f η) (f := f) (h.isRegular hP) rfl (h.system S D) S'
    (a := a) ha he fun q => Eq.trans ?_ (hei q).symm).symm
  exact (h.endPlace_eq_iff D).2 ((S.place_toModel D _).trans (hai q))

namespace Fold

variable (h : P.Fold f)

include h

/-- The other triangles keep their signs. -/
theorem isOutgoing_old (hP : P.IsRegular) {j : P.Index} {b : Bool} (hb : P.IsOutgoing φ j b)
    {l : ι} (hl : f l = P.face j) : (P.withTriangles f).IsOutgoing φ l b := by
  obtain ⟨S, -⟩ := hP.exists_system φ
  obtain ⟨a, ha, haj⟩ := S.exists_faceMapping_eq hP.isProper j
  intro S' e he hel
  rw [← hb S a ha haj]
  exact (outgoing_eq hP h.rim_eq S S' ha he fun q => (haj q).trans
    ((DFunLike.congr_fun hl q).symm.trans (hel q).symm)).symm

omit h in
/-- A side of an old triangle on the border of the tetrahedron is not glued to another one. -/
theorem notMem_range_of_border (h : P.Fold f) {i : {i // h.slant.coord i < 0}} {m : Fin 3}
    (hi : 0 < h.slant.coord (i.1.succAbove m)) {j : P.Index} {m' : Fin 3}
    (hj : P.face (h.index i) (sideMiddlePoint m) = P.face j (sideMiddlePoint m'))
    (hne : j = h.index i → m' ≠ m) : j ∉ range h.index := by
  rintro ⟨k, rfl⟩
  rw [h.face_index_apply, h.face_index_apply] at hj
  have hz : ∀ (i : Fin 4) (m : Fin 3) r, tetraSide i (sideMiddlePoint m) r = 0 ↔
      r = i ∨ r = i.succAbove m := fun i m r => by
    by_cases hr : r = i
    · exact hr ▸ iff_of_true (tetraSide_apply_self _ _) (.inl rfl)
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hr
      rw [or_iff_right hr, Fin.succAbove_right_inj]
      exact (Eq.congr_left ((stdSimplex.map_succAbove_apply i _ r).trans
        (sideMiddlePoint_apply m r))).trans (by simp)
  have h₀ : h.slant.length (tetraSide i (sideMiddlePoint m)) = 0 := by
    rw [length_tetraSide, Slant.height_eq_zero_iff]
    exact ⟨_, hi, (hz _ _ _).2 (.inr rfl)⟩
  have h₁ := h.length_congr hj
  rw [h₀, h.length_tetraSide] at h₁
  rw [h.length_tetraSide] at h₀
  have e := h.eq_of_flat_eq hj (h₀.trans h₁)
  have hk := (hz i.1 m k).1 (e ▸ (hz _ _ _).2 (.inl rfl))
  obtain rfl : k = i := Subtype.ext (hk.resolve_right fun h' => k.2.not_gt (h' ▸ hi))
  have hm := (hz k.1 m (k.1.succAbove m')).1 (e ▸ (hz _ _ _).2 (.inr rfl))
  exact hne rfl (Fin.succAbove_right_injective (hm.resolve_left (Fin.succAbove_ne _ _)))

omit h in
/-- A new triangle is not one of the others. -/
theorem notMem_range_of_new (h : P.Fold f) {i : Fin 4} (hi : 0 < h.slant.coord i) {j : P.Index}
    (hj : P.face j = h.flat.comp (tetraSide i)) : ¬ j ∉ range h.index := fun hj' => by
  obtain ⟨k, q, e, e'⟩ := h.exists_face_eq (tetraSide i stdSimplex.barycenter)
  have h₀ := h.length_eq k q j stdSimplex.barycenter hj' (e.trans (DFunLike.congr_fun hj _).symm)
  rw [e', Slant.length, add_eq_zero_iff_of_nonneg Slant.height_nonneg Slant.height_nonneg] at h₀
  obtain ⟨i', hi', hz⟩ := Slant.height_eq_zero_iff.1 h₀.2
  obtain rfl := (faceMiddle_eq_zero_iff _ _).1 hz
  exact (neg_pos.1 hi').not_gt hi

/-- **The signs of the new triangles.** -/
theorem isOutgoing_new (hP : P.IsRegular) (hP' : (P.withTriangles f).IsRegular)
    {i : {i // h.slant.coord i < 0}} {b : Bool} (hb : P.IsOutgoing φ (h.index i) b) {i' : Fin 4}
    (hi' : 0 < h.slant.coord i') {l : ι} (hl : f l = h.flat.comp (tetraSide i')) :
    (P.withTriangles f).IsOutgoing φ l
      ((b == decide ((i.1 : ℕ) % 2 = 0)) != decide ((i' : ℕ) % 2 = 0)) := by
  obtain ⟨n, e, positive, mate, H⟩ := hP.isClosedPattern
  obtain ⟨σ, hσ, H⟩ := hP.exists_isOutgoing φ H
  obtain ⟨n', e', positive', mate', K⟩ := hP'.isClosedPattern
  obtain ⟨σ', hσ', K⟩ := hP'.exists_isOutgoing φ K
  obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq (fun h' => i.2.not_gt (h' ▸ hi') : i' ≠ i.1)
  set a : Fin n × Fin 3 := (e.symm (h.index i), m) with ha
  have hq : ∀ q : stdSimplex ℝ (Fin 2), P.face (h.index i) (stdSimplex.map m.succAbove q) =
      P.face (e (mate a).1) (stdSimplex.map (mate a).2.succAbove q) := fun q => by
    have := congrArg Subtype.val (H.tri_edge a q)
    rwa [show P.rimFace (e a.1) = P.rimFace (h.index i) by rw [ha, e.apply_symm_apply]] at this
  have hj : e (mate a).1 ∉ range h.index := by
    refine h.notMem_range_of_border hi' (m' := (mate a).2) ?_ fun h₁ h₂ => H.mate_ne a
      (Prod.ext (e.eq_symm_apply.2 h₁) h₂)
    rw [← map_succAbove_barycenter, hq, map_succAbove_barycenter]
  obtain ⟨l', hl'⟩ := h.exists_old _ hj
  have he : ∀ l : ι, e' (e'.symm l) = l := e'.apply_symm_apply
  have h₃ : (e'.symm l', (mate a).2) = mate' (e'.symm l, m.predAbove i.1) := by
    refine (eq_or_eq_mate_of_side_eq K (ContinuousMap.ext fun q => Subtype.ext ?_)).resolve_left
      fun h' => ?_
    · show f (e' (e'.symm l')) (stdSimplex.map (mate a).2.succAbove q) =
        f (e' (e'.symm l)) (stdSimplex.map (m.predAbove i.1).succAbove q)
      rw [he, he, hl', hl, ← hq, h.face_index_apply]
      exact congrArg h.flat (tetraSide_predAbove i.1 m q).symm
    · obtain rfl : l' = l := e'.symm.injective (congrArg Prod.fst h')
      exact h.notMem_range_of_new hi' (hl'.symm.trans hl) hj
  have h₁ := H.direction a
  have h₂ := K.direction (e'.symm l, m.predAbove i.1)
  rw [← h₃] at h₂
  change ((!σ' (e' (e'.symm l))) == _) = !((!σ' (e' (e'.symm l'))) == _) at h₂
  rw [he, he, (hσ' l').eq hP' (h.isOutgoing_old hP (hσ _) hl')] at h₂
  have h₄ : σ (e a.1) = b := by
    rw [ha, e.apply_symm_apply]
    exact (hσ _).eq hP hb
  have key : ∀ (i : Fin 4) (m : Fin 3) (s s' : Bool),
      ((!s) == decide (m = 1)) = ((!s') == decide (m.predAbove i = 1)) →
        s' = ((s == decide ((i : ℕ) % 2 = 0)) != decide ((i.succAbove m : ℕ) % 2 = 0)) := by
    decide
  exact h₄ ▸ key i.1 m _ _ (h₁.trans h₂.symm) ▸ hσ' l

end Fold

end Region

end FurtherTheorems.GraphHQFT

end
