/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.Image
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Change
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Union

/-!
# Systems of tetrahedra attached to a region

A system of tetrahedra is attached to a region along some of its triangles, and its other free faces
take their place.  Points of the system may be identified where it is attached.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.Attachment`: the attached system.

## Main results

* `FurtherTheorems.GraphHQFT.Region.Attachment.exists_union`: with a system in the region it makes a
  system in the region with the other triangles.
-/

open Function Set HQFT DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.TetraSystem FieldTheoryResults.RimSystem
  FieldTheoryResults.DeltaSurface AlgebraicTopology Module
open FieldTheoryResults.Orbifold (faceMapping freeFaces)
open Relation (EqvGen)
open scoped Manifold

universe w' v'

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G] {V : Type}
  [TopologicalSpace V] {B : Set V}

/-- **A system attached to a region** along the triangles `first`.  The triangles `f` are those of
the region without these, and the other free faces of the system.  The region is moved to make
room. -/
structure Attachment (P : Region X x) {ι : Type} (f : ι → C(stdSimplex ℝ (Fin 3), P.around.W))
    (φ : FundamentalGroup.Concat X x ≃* G) (A : TetraSystem V B) (κ : Type) where
  /-- The moved region. -/
  move : P.Part (P.withTriangles f) φ
  /-- The place of the system. -/
  place : C(V, P.around.W)
  place_mem : ∀ v, place v ∈ P.carrier
  /-- The triangles where the system is attached. -/
  first : κ → P.Index
  /-- The faces by which the system is attached. -/
  second : κ → Fin A.card × Fin 4
  injective_first : Injective first
  mate_second : ∀ c, A.mate (second c) = none
  face_eq : ∀ c q, place (faceMapping A (second c) q) = move.map (P.face (first c) q)
  carrier_subset : P.carrier ⊆ move.map '' P.carrier ∪ range place
  /-- The moved region meets the system in these faces only. -/
  exists_of_map_eq : ∀ p ∈ P.carrier, ∀ v, move.map p = place v →
    ∃ c q, faceMapping A (second c) q = v
  /-- Points of the system are identified in these faces only. -/
  eq_or_of_place_eq : ∀ v v', place v = place v' → v = v' ∨ ∃ c q, faceMapping A (second c) q = v
  map_face : ∀ i ∉ range first, ∀ q, move.map (P.face i q) = P.face i q
  exists_old : ∀ i ∉ range first, ∃ j, f j = P.face i
  exists_new : ∀ a, A.mate a = none → a ∉ range second → ∃ j, ∀ q, f j q = place (faceMapping A a q)
  face_cases : ∀ j, (∃ i ∉ range first, f j = P.face i) ∨
    ∃ a, A.mate a = none ∧ a ∉ range second ∧ ∀ q, f j q = place (faceMapping A a q)
  /-- The moved region reaches every component. -/
  exists_mem : ∀ w ∈ P.carrier \ (P.withTriangles f).rim, ∃ p ∈ P.carrier,
    move.map p ∈ connectedComponentIn (P.carrier \ (P.withTriangles f).rim) w

namespace Attachment

variable {P : Region X x} {ι : Type} {f : ι → C(stdSimplex ℝ (Fin 3), P.around.W)}
  {φ : FundamentalGroup.Concat X x ≃* G} {A : TetraSystem V B} {κ : Type}
  (h : Attachment P f φ A κ) (S : P.System φ) (T : (P.withTriangles f).System φ) (hP : P.IsProper)

/-- The attached system in the space of a system with the new triangles. -/
def lift : C(V, T.Space) :=
  ⟨fun v => T.isEmbedding.toHomeomorph.symm ⟨h.place v, T.range_place.ge (h.place_mem v)⟩,
    T.isEmbedding.toHomeomorph.symm.continuous.comp (h.place.continuous.subtype_mk _)⟩

theorem place_lift (v : V) : T.place (h.lift T v) = h.place v :=
  congrArg Subtype.val (T.isEmbedding.toHomeomorph.apply_symm_apply _)

theorem lift_eq_iff {v v' : V} : h.lift T v = h.lift T v' ↔ h.place v = h.place v' :=
  T.isEmbedding.injective.eq_iff.symm.trans
    (Iff.of_eq (congrArg₂ Eq (h.place_lift T v) (h.place_lift T v')))

theorem move_lift_eq_iff {z : S.Space} {v : V} :
    h.move.lift S T z = h.lift T v ↔ h.move.map (S.place z) = h.place v := by
  rw [← T.isEmbedding.injective.eq_iff, place_lift, h.move.place_lift S T]

include S hP in
/-- **Inner points of the faces** by which the system is attached are not identified with others. -/
theorem eq_of_place_eq {c : κ} {q : stdSimplex ℝ (Fin 3)} (hq : ∀ l, q l ≠ 0) {v : V}
    (e : h.place v = h.place (faceMapping A (h.second c) q)) :
    v = faceMapping A (h.second c) q := by
  rcases h.eq_or_of_place_eq _ _ e with e' | ⟨c', q', rfl⟩
  · exact e'
  rw [h.face_eq, h.face_eq] at e
  obtain ⟨e₁, rfl⟩ := S.eq_of_face_eq hP hq
    (h.move.injOn (hP.face_mem _ _) (hP.face_mem _ _) e).symm
  rw [h.injective_first e₁]

/-- A point of an open tetrahedron or an open face on a free face is an inner point of it. -/
theorem _root_.FurtherTheorems.GraphHQFT.ne_zero_of_faceMapping_eq {a : Fin A.card × Fin 4}
    (ha : A.mate a = none) {t : Fin A.card} {y : stdSimplex ℝ (Fin 4)}
    (hy : (Finset.univ.filter fun i => y i = 0).card ≤ 1) {q : stdSimplex ℝ (Fin 3)}
    (e : faceMapping A a q = A.cell t y) :
    t = a.1 ∧ y = stdSimplex.map a.2.succAbove q ∧ ∀ l, q l ≠ 0 := by
  obtain ⟨rfl, rfl⟩ := eq_face_of_cell_eq ha hy e.symm
  exact ⟨rfl, rfl, fun l hl => Fin.succAbove_ne a.2 l <| Finset.card_le_one.1 hy _
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, (stdSimplex.map_succAbove_apply a.2 q l).trans hl⟩)
    a.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, stdSimplex.map_succAbove_apply_self a.2 q⟩)⟩

/-- An inner point of a free face is on no other one. -/
theorem _root_.FurtherTheorems.GraphHQFT.eq_of_inner_eq {a b : Fin A.card × Fin 4}
    (hb : A.mate b = none) {q q' : stdSimplex ℝ (Fin 3)} (hq : ∀ l, q l ≠ 0)
    (e : faceMapping A a q = faceMapping A b q') : a = b := by
  have only : ∀ i, stdSimplex.map a.2.succAbove q i = 0 → i = a.2 := fun i hi => by
    rcases Fin.eq_self_or_eq_succAbove a.2 i with h | ⟨l, rfl⟩
    · exact h
    · exact absurd ((stdSimplex.map_succAbove_apply a.2 q l).symm.trans hi) (hq l)
  obtain ⟨h₁, h₂, -⟩ := ne_zero_of_faceMapping_eq hb (Finset.card_le_one.2 fun i hi j hj =>
    (only i (Finset.mem_filter.1 hi).2).trans (only j (Finset.mem_filter.1 hj).2).symm) e.symm
  exact Prod.ext h₁ (only b.2 (h₂ ▸ stdSimplex.map_succAbove_apply_self b.2 q')).symm

include S hP in
/-- **Open tetrahedra and open faces** are not identified with others. -/
theorem isAlone : IsAlone (fun _ : Unit => A) fun _ => h.lift T := by
  intro _ t y hy _ v e
  have e := (h.lift_eq_iff T).1 e
  refine congrArg (Sigma.mk ()) ?_
  rcases h.eq_or_of_place_eq _ _ e.symm with e' | ⟨c, q, e'⟩
  · exact e'.symm
  obtain ⟨-, -, hq⟩ := ne_zero_of_faceMapping_eq (h.mate_second c) hy e'
  rw [← e'] at e ⊢
  exact h.eq_of_place_eq S hP hq e

/-- The attached system in the space of a system with the new triangles, where points may be
identified. -/
abbrev image : TetraSystem (imageSet fun _ : Unit => h.lift T)
    {w | ∃ _ : Unit, ∃ v ∈ B, toImage (fun _ : Unit => h.lift T) () v = w} :=
  imageSystem (fun _ : Unit => A) (fun _ => h.lift T) (h.isAlone S T hP)

/-- The inclusion of the attached system. -/
abbrev incl : C(imageSet fun _ : Unit => h.lift T, T.Space) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- A face of the attached system in the image. -/
def imageFace (a : Fin A.card × Fin 4) : Fin (h.image S T hP).card × Fin 4 :=
  (imageIndex (fun _ : Unit => A) ⟨(), a.1⟩, a.2)

theorem exists_imageFace (b : Fin (h.image S T hP).card × Fin 4) :
    ∃ a, h.imageFace S T hP a = b := by
  obtain ⟨⟨⟨⟩, t⟩, ht⟩ := (imageIndex fun _ : Unit => A).surjective b.1
  exact ⟨(t, b.2), Prod.ext ht rfl⟩

theorem mate_imageFace (a : Fin A.card × Fin 4) :
    (h.image S T hP).mate (h.imageFace S T hP a) = none ↔ A.mate a = none := by
  have := imageMate_index (fun _ : Unit => A) (c := ()) a
  exact (Eq.congr_left this).trans Option.map_eq_none_iff

theorem cell_image (t : Fin A.card) (y : stdSimplex ℝ (Fin 4)) :
    h.incl T ((h.image S T hP).cell (imageIndex (fun _ : Unit => A) ⟨(), t⟩) y) =
      h.lift T (A.cell t y) :=
  congrArg (fun g : C(stdSimplex ℝ (Fin 4), imageSet fun _ : Unit => h.lift T) => (g y).1)
    (imageCell_index (fun _ : Unit => A) (fun _ => h.lift T) () t)

theorem faceMapping_image (a : Fin A.card × Fin 4) (q : stdSimplex ℝ (Fin 3)) :
    h.incl T (faceMapping (h.image S T hP) (h.imageFace S T hP a) q) =
      h.lift T (faceMapping A a q) :=
  h.cell_image S T hP a.1 _

/-- **Matched faces** are those by which the system is attached. -/
theorem isMatched_iff {a : Fin A.card × Fin 4} {b : Fin S.system.card × Fin 4} :
    IsMatched (h.image S T hP) S.system (h.incl T) (h.move.lift S T) (h.imageFace S T hP a) b ↔
      ∃ c, h.second c = a ∧ S.system.mate b = none ∧
        ∀ q, S.place (faceMapping S.system b q) = P.face (h.first c) q := by
  constructor
  · rintro ⟨ha, hb, e⟩
    have e' : ∀ q, h.move.map (S.place (faceMapping S.system b q)) = h.place (faceMapping A a q) :=
      fun q => (h.move_lift_eq_iff S T).1 ((e q).symm.trans (h.faceMapping_image S T hP a q))
    obtain ⟨c, q, hc⟩ := h.exists_of_map_eq _ (S.place_mem _) _ (e' stdSimplex.barycenter)
    obtain rfl := eq_of_mem_range ((h.mate_imageFace S T hP a).1 ha) hc
    refine ⟨c, rfl, hb, fun q => h.move.injOn (S.place_mem _) (hP.face_mem _ _) ?_⟩
    rw [e', h.face_eq]
  · rintro ⟨c, rfl, hb, e⟩
    refine ⟨(h.mate_imageFace S T hP _).2 (h.mate_second c), hb, fun q => ?_⟩
    refine (h.faceMapping_image S T hP _ q).trans ((h.move_lift_eq_iff S T).2 ?_).symm
    rw [e, h.face_eq]

/-- Free faces of the attached system that are not matched. -/
theorem forall_not_isMatched_iff {a : Fin A.card × Fin 4} :
    (∀ b, ¬IsMatched (h.image S T hP) S.system (h.incl T) (h.move.lift S T)
      (h.imageFace S T hP a) b) ↔
      a ∉ range h.second := by
  constructor
  · rintro H ⟨c, rfl⟩
    obtain ⟨b, hb, e⟩ := S.exists_faceMapping_eq hP (h.first c)
    exact H b ((h.isMatched_iff S T hP).2 ⟨c, rfl, hb, e⟩)
  · intro H b hb
    obtain ⟨c, hc, -⟩ := (h.isMatched_iff S T hP).1 hb
    exact H ⟨c, hc⟩

/-- Free faces of the region that are not matched. -/
theorem forall_not_isMatched_iff' {b : Fin S.system.card × Fin 4} (hb : S.system.mate b = none)
    {i : P.Index} (hi : ∀ q, S.place (faceMapping S.system b q) = P.face i q) :
    (∀ a, ¬IsMatched (h.image S T hP) S.system (h.incl T) (h.move.lift S T) a b) ↔
      i ∉ range h.first := by
  constructor
  · rintro H ⟨c, rfl⟩
    exact H _ ((h.isMatched_iff S T hP).2 ⟨c, rfl, hb, hi⟩)
  · intro H a ha
    obtain ⟨a, rfl⟩ := h.exists_imageFace S T hP a
    obtain ⟨c, -, -, hc⟩ := (h.isMatched_iff S T hP).1 ha
    obtain ⟨rfl, -⟩ := S.eq_of_face_eq hP barycenter_ne_zero ((hc _).symm.trans (hi _))
    exact H ⟨c, rfl⟩

variable (hA : A.IsGlued) (hs : ∀ c b, S.system.mate b = none →
  (∀ q, S.place (faceMapping S.system b q) = P.face (h.first c) q) →
    A.outgoing (h.second c) = !S.system.outgoing b)

include hA hs in
/-- **The attached system and one in the region** meet in a seam. -/
theorem isSeam :
    IsSeam (h.image S T hP) S.system (h.incl T) (h.move.lift S T) where
  injective₁ := Subtype.val_injective
  injective₂ := h.move.injective_lift S T
  cover w := by
    rcases h.carrier_subset (T.place_mem w) with ⟨p, hp, e⟩ | ⟨v, e⟩
    · obtain ⟨z, rfl⟩ := S.range_place.ge hp
      exact .inr ⟨z, T.isEmbedding.injective ((h.move.place_lift S T z).trans e)⟩
    · exact .inl ⟨toImage (fun _ : Unit => h.lift T) () v,
        T.isEmbedding.injective ((h.place_lift T v).trans e)⟩
  outgoing_eq a b hab := by
    obtain ⟨a, rfl⟩ := h.exists_imageFace S T hP a
    obtain ⟨c, rfl, hb, hc⟩ := (h.isMatched_iff S T hP).1 hab
    exact (outgoing_imageIndex (fun _ : Unit => A) (fun _ => h.lift T)
      (h.isAlone S T hP) () _).trans (hs c b hb hc)
  glued_off t y t' y' e hr := by
    obtain ⟨⟨⟨⟩, t⟩, rfl⟩ := (imageIndex fun _ : Unit => A).surjective t
    obtain ⟨⟨⟨⟩, t'⟩, rfl⟩ := (imageIndex fun _ : Unit => A).surjective t'
    have e := congrArg (h.incl T) e
    rw [cell_image, cell_image, lift_eq_iff] at e
    rcases h.eq_or_of_place_eq _ _ e with e' | ⟨c, q, hc⟩
    · exact eqvGen_imageSystem (fun _ : Unit => A) (fun _ => h.lift T) (h.isAlone S T hP)
        (x := (t, y)) (x' := (t', y')) (hA (t, y) (t', y') e')
    · refine absurd ?_ hr
      obtain ⟨z, hz⟩ := S.range_place.ge (hP.face_mem (h.first c) q)
      exact ⟨z, ((h.move_lift_eq_iff S T).2 (by rw [hz, ← h.face_eq, hc])).trans
        (h.cell_image S T hP t y).symm⟩
  reaches t y hr := by
    obtain ⟨⟨⟨⟩, t⟩, rfl⟩ := (imageIndex fun _ : Unit => A).surjective t
    obtain ⟨z, hz⟩ := hr
    obtain ⟨c, q, hc⟩ := h.exists_of_map_eq _ (S.place_mem z) (A.cell t y)
      ((h.move_lift_eq_iff S T).1 (hz.trans (h.cell_image S T hP t y)))
    obtain ⟨b, hb, e⟩ := S.exists_faceMapping_eq hP (h.first c)
    exact ⟨h.imageFace S T hP (h.second c), b, q, (h.isMatched_iff S T hP).2 ⟨c, rfl, hb, e⟩,
      eqvGen_imageSystem (fun _ : Unit => A) (fun _ => h.lift T) (h.isAlone S T hP)
        (x := (t, y)) (x' := ((h.second c).1, _)) (hA (t, y) (_, _) hc.symm)⟩
  isGlued₂ := S.isGlued

/-- Points of the attached system on the new triangles. -/
theorem image_cell_mem_iff (t : Fin (h.image S T hP).card) (y : stdSimplex ℝ (Fin 4))
    (hy : (Finset.univ.filter fun i => y i = 0).card ≤ 1) :
    h.incl T ((h.image S T hP).cell t y) ∈ T.place ⁻¹' (P.withTriangles f).rim ↔
      ∃ j, y j = 0 ∧ (h.image S T hP).mate (t, j) = none ∧
        ∀ b, ¬IsMatched (h.image S T hP) S.system (h.incl T) (h.move.lift S T) (t, j) b := by
  obtain ⟨⟨⟨⟩, t⟩, rfl⟩ := (imageIndex fun _ : Unit => A).surjective t
  rw [mem_preimage, cell_image, place_lift]
  constructor
  · intro hr
    obtain ⟨j, q, e⟩ := mem_iUnion.1 hr
    change f j q = _ at e
    rcases h.face_cases j with ⟨i, hi, hj⟩ | ⟨a, ha, ha', hj⟩
    · rw [hj] at e
      obtain ⟨c, q', hc⟩ := h.exists_of_map_eq _ (hP.face_mem i q) (A.cell t y)
        ((h.map_face i hi q).trans e)
      obtain ⟨-, -, hq⟩ := ne_zero_of_faceMapping_eq (h.mate_second c) hy hc
      rw [← hc, h.face_eq, ← h.map_face i hi] at e
      obtain ⟨rfl, -⟩ := S.eq_of_face_eq hP hq
        (h.move.injOn (hP.face_mem _ _) (hP.face_mem _ _) e).symm
      exact absurd (mem_range_self c) hi
    · rw [hj] at e
      have e' : faceMapping A a q = A.cell t y := by
        rcases h.eq_or_of_place_eq _ _ e.symm with e' | ⟨c, q', hc⟩
        · exact e'.symm
        · obtain ⟨-, -, hq⟩ := ne_zero_of_faceMapping_eq (h.mate_second c) hy hc
          rw [← hc] at e ⊢
          exact h.eq_of_place_eq S hP hq e
      obtain ⟨rfl, rfl, -⟩ := ne_zero_of_faceMapping_eq ha hy e'
      exact ⟨a.2, stdSimplex.map_succAbove_apply_self a.2 q, (h.mate_imageFace S T hP a).2 ha,
        (h.forall_not_isMatched_iff S T hP).2 ha'⟩
  · rintro ⟨j, hj, hm, hb⟩
    obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq j y hj
    obtain ⟨j', hj'⟩ := h.exists_new (t, j) ((h.mate_imageFace S T hP (t, j)).1 hm)
      ((h.forall_not_isMatched_iff S T hP (a := (t, j))).1 hb)
    exact mem_iUnion.2 ⟨j', q, hj' q⟩

/-- Points of the moved region on the new triangles. -/
theorem move_cell_mem_iff (t : Fin S.system.card) (y : stdSimplex ℝ (Fin 4))
    (hy : (Finset.univ.filter fun i => y i = 0).card ≤ 1) :
    h.move.lift S T (S.system.cell t y) ∈ T.place ⁻¹' (P.withTriangles f).rim ↔
      ∃ j, y j = 0 ∧ S.system.mate (t, j) = none ∧
        ∀ a, ¬IsMatched (h.image S T hP) S.system (h.incl T) (h.move.lift S T) a (t, j) := by
  have hface : ∀ {i q}, P.face i q = S.place (S.system.cell t y) →
      ∃ j, y = stdSimplex.map j.succAbove q ∧ (∀ l, q l ≠ 0) ∧ S.system.mate (t, j) = none ∧
        ∀ q, S.place (faceMapping S.system (t, j) q) = P.face i q := fun {i q} e => by
    obtain ⟨⟨t', j⟩, ha, hi⟩ := S.exists_faceMapping_eq hP i
    obtain ⟨rfl, rfl, hq⟩ := ne_zero_of_faceMapping_eq ha hy
      (S.isEmbedding.injective ((hi q).trans e))
    exact ⟨j, rfl, hq, ha, hi⟩
  rw [mem_preimage, h.move.place_lift]
  constructor
  · intro hr
    obtain ⟨j, q, e⟩ := mem_iUnion.1 hr
    change f j q = _ at e
    rcases h.face_cases j with ⟨i, hi, hj⟩ | ⟨a, ha, ha', hj⟩
    · rw [hj, ← h.map_face i hi] at e
      obtain ⟨j, rfl, -, hm, hj⟩ := hface (h.move.injOn (hP.face_mem i q) (S.place_mem _) e)
      exact ⟨j, stdSimplex.map_succAbove_apply_self j q, hm,
        (h.forall_not_isMatched_iff' S T hP hm hj).2 hi⟩
    · rw [hj] at e
      obtain ⟨c, q', hc⟩ := h.exists_of_map_eq _ (S.place_mem _) _ e.symm
      rw [← hc, h.face_eq] at e
      obtain ⟨j', rfl, hq, -, -⟩ := hface (h.move.injOn (hP.face_mem _ q') (S.place_mem _) e)
      exact absurd ⟨c, eq_of_inner_eq ha hq hc⟩ ha'
  · rintro ⟨j, hj, hm, ha⟩
    obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq j y hj
    obtain ⟨i, hi⟩ := (S.mem_freeFaces _).1 ⟨(t, j), hm, rfl⟩
    have hi' := (h.forall_not_isMatched_iff' S T hP hm hi).1 ha
    obtain ⟨j', hj'⟩ := h.exists_old i hi'
    refine mem_iUnion.2 ⟨j', q, ?_⟩
    exact (DFunLike.congr_fun hj' q).trans ((h.map_face i hi' q).symm.trans
      (congrArg h.move.map (hi q).symm))

include hA hs in
/-- **The attached system and one in the region make a system** in the region with the new
triangles. -/
theorem exists_union (hP' : (P.withTriangles f).IsRegular) :
    ∃ (U : TetraSystem T.Space (T.place ⁻¹' (P.withTriangles f).rim))
      (e : Fin (h.image S T hP).card ⊕ Fin S.system.card ≃ Fin U.card),
      IsPart (h.image S T hP) U (h.incl T) (e ∘ Sum.inl) ∧
      IsPart S.system U (h.move.lift S T) (e ∘ Sum.inr) ∧ U.IsGlued ∧
      (∀ z, T.place z ∉ (P.withTriangles f).rim →
        Manifold.IsLocalCycleAt (P.withTriangles f).around.orientation.toOrientation
          (singularChainPush 3 T.place U.chain) (T.place z)) ∧
      ∀ g, g ∈ freeFaces U ↔ ∃ j, ∀ q, T.place (g q) = f j q := by
  obtain ⟨U, e, hU₀, hU₁, hU, -, -, -, hfree⟩ := (h.isSeam S T hP hA hs).exists_join
    (T.place ⁻¹' (P.withTriangles f).rim) (h.image_cell_mem_iff S T hP) (h.move_cell_mem_iff S T hP)
  refine ⟨U, e, hU₀, hU₁, hU, fun z hz => ?_, fun g => ?_⟩
  · have : LocallyConnectedSpace (P.withTriangles f).around.W :=
      ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) (P.withTriangles f).around.W
    set Ω : Set (P.withTriangles f).around.W :=
      connectedComponentIn ((P.withTriangles f).carrier \ (P.withTriangles f).rim) (T.place z)
    have hΩ : IsOpen Ω := hP'.isOpen_inner.connectedComponentIn
    have hzΩ : T.place z ∈ Ω := mem_connectedComponentIn ⟨T.place_mem z, hz⟩
    have hchain : singularChainPush 3 T.place U.chain =
        singularChainPush 3 (T.place.comp (h.incl T)) (h.image S T hP).chain +
          singularChainPush 3 (h.move.onSpace S) S.system.chain := by
      rw [chain_eq_push_add_push e hU₀ hU₁, map_add, ← singularChainPush_comp,
        ← singularChainPush_comp, show T.place.comp (h.move.lift S T) = h.move.onSpace S
          from ContinuousMap.ext (h.move.place_lift S T)]
    obtain ⟨p, hp, hpΩ⟩ := h.exists_mem _ ⟨T.place_mem z, hz⟩
    obtain ⟨w, rfl⟩ := S.range_place.ge hp
    obtain ⟨t, y, hy, hyΩ⟩ := exists_inner_mem S.system (h.move.onSpace S) hΩ hpΩ
    refine Manifold.IsLocalCycleAt.of_isPreconnected finrank_euclideanSpace_fin hΩ
      isPreconnected_connectedComponentIn
      (fun w hw => hP'.inner_subset (connectedComponentIn_subset _ _ hw)) ?_ hyΩ hzΩ ?_
    · rw [singularChainBoundary_singularChainPush]
      refine singularChainPush_mem_singularChainsIn _ T.place (T := Ωᶜ)
        (fun w hw hwΩ => (connectedComponentIn_subset _ _ hwΩ).2 hw)
        (U.boundary_chain_mem (hP'.isClosed_rim.preimage T.place.continuous))
    · have hav : ∀ v, T.place (h.incl T v) ≠ h.move.onSpace S (S.system.cell t y) := by
        rintro ⟨-, v, ⟨⟨⟩, rfl⟩, v, rfl⟩ e
        have e : h.move.map (S.place (S.system.cell t y)) = h.place v :=
          e.symm.trans (h.place_lift T v)
        obtain ⟨c, q, rfl⟩ := h.exists_of_map_eq _ (S.place_mem _) _ e
        rw [h.face_eq] at e
        exact S.place_cell_notMem hy (mem_iUnion.2
          ⟨_, q, (h.move.injOn (S.place_mem _) (hP.face_mem _ _) e).symm⟩)
      have h₁ := (HomologousRel.refl {h.move.onSpace S (S.system.cell t y)}ᶜ
        (singularChainPush 3 (h.move.onSpace S) S.system.chain)).add (HomologousRel.of_mem
          (singularChainPush_mem_singularChainsIn_of_forall 3 (T.place.comp (h.incl T))
            (T := {h.move.onSpace S (S.system.cell t y)}ᶜ) (fun v e => hav v e)
              (h.image S T hP).chain))
      rw [add_zero, add_comm, ← hchain] at h₁
      exact (h.move.isLocalCycleAt_place S (S.place_cell_notMem hy)).of_homologousRel h₁.symm
  · rw [hfree]
    constructor
    · rintro (⟨a, ha, hb, rfl⟩ | ⟨b, hb, ha, rfl⟩)
      · obtain ⟨a, rfl⟩ := h.exists_imageFace S T hP a
        obtain ⟨j, hj⟩ := h.exists_new a ((h.mate_imageFace S T hP a).1 ha)
          ((h.forall_not_isMatched_iff S T hP).1 hb)
        exact ⟨j, fun q => ((congrArg T.place (h.faceMapping_image S T hP a q)).trans
          (h.place_lift T _)).trans (hj q).symm⟩
      · obtain ⟨i, hi⟩ := (S.mem_freeFaces _).1 ⟨b, hb, rfl⟩
        have hi' := (h.forall_not_isMatched_iff' S T hP hb hi).1 ha
        obtain ⟨j, hj⟩ := h.exists_old i hi'
        exact ⟨j, fun q => (h.move.place_lift S T _).trans ((congrArg h.move.map (hi q)).trans
          ((h.map_face i hi' q).trans (DFunLike.congr_fun hj q).symm))⟩
    · rintro ⟨j, hj⟩
      rcases h.face_cases j with ⟨i, hi, hi'⟩ | ⟨a, ha, ha', hj'⟩
      · obtain ⟨b, hb, hbi⟩ := S.exists_faceMapping_eq hP i
        refine .inr ⟨b, hb, (h.forall_not_isMatched_iff' S T hP hb hbi).2 hi, funext fun q =>
          T.isEmbedding.injective ?_⟩
        exact (hj q).trans ((DFunLike.congr_fun hi' q).trans ((h.map_face i hi q).symm.trans
          ((congrArg h.move.map (hbi q).symm).trans (h.move.place_lift S T _).symm)))
      · refine .inl ⟨_, (h.mate_imageFace S T hP a).2 ha, (h.forall_not_isMatched_iff S T hP).2 ha',
          funext fun q => T.isEmbedding.injective ?_⟩
        exact (hj q).trans ((hj' q).trans
          (((congrArg T.place (h.faceMapping_image S T hP a q)).trans (h.place_lift T _)).symm))

end Attachment

end FurtherTheorems.GraphHQFT.Region

end
