import Canon.Lemmas.FurtherTheory.PointDefects.Rest
import Canon.Lemmas.FurtherTheory.PointDefects.SubdividedPieces

/-!
# Pieces of a subdivided bordism

A piece inserted in a bordism is subdivided with the bordism, and what is left around it is the
same up to the changes of the triangulation of the ends.

* `FurtherTheory.isoHom_comp_rest`: isomorphic rests.
* `FurtherTheory.IsSubdivision.exists_isInsertion`: the subdivided piece.
-/

open Finset CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex
  FurtherTheory.RTDefect FurtherTheory.PointDefects
open DefectTQFT.DefectBordism (IsInsertion remainder remainder_inMap_two_mul
  remainder_inMap_two_mul_add_one)

noncomputable section

universe u

namespace FurtherTheory

variable {n : ℕ} {E : DefectTQFT.DefectData.{u} (n + 1)} {M M' N N' S S' : DefectObj E}
  {P : DefectBordism M N} {P' : DefectBordism M' N'} {B : DefectBordism (DefectObj.empty E) S}
  {f : ℕ → ℕ} {R : StratifiedComplex E.Label 0}

/-- If what is left around two pieces is isomorphic along changes of the ends and of the boundary
of the piece, it represents one morphism up to these changes. -/
theorem isoHom_comp_rest {B' : DefectBordism (DefectObj.empty E) S'} {f' : ℕ → ℕ}
    {R' : StratifiedComplex E.Label 0} (h : IsInsertion P B f R) (h' : IsInsertion P' B' f' R')
    {a : Iso M'.complex M.complex} {b : Iso N'.complex N.complex} {s : Iso S'.complex S.complex}
    {C : Iso R' R} (hi : IsAlong C P'.inMap P.inMap a.toHomeomorph)
    (ho : IsAlong C P'.outMap P.outMap b.toHomeomorph) (hs : IsAlong C f' f s.toHomeomorph) :
    (isoHom a ⊗ₘ isoHom s) ≫ (rest h).toHom = (rest h').toHom ≫ isoHom b := by
  obtain ⟨t, ht⟩ := exists_iso_tensor a s
  have hrem : IsoAlong (remainder M' N' S' R' P'.inMap f' P'.outMap)
      (remainder M N S R P.inMap f P.outMap) t.toHomeomorph b.toHomeomorph := by
    refine ⟨C, fun x y hy => ?_, ho⟩
    rcases exists_point_tensor x with ⟨z, hz⟩ | ⟨z, hz⟩
    · rw [hz, markPoint_markPoint (marks_left.mem_vertexFinset z)] at hy
      rw [ht.left z x hz, markPoint_markPoint (marks_left.mem_vertexFinset _)]
      simp only [Function.comp_def, remainder_inMap_two_mul] at hy ⊢
      exact hi z y hy
    · rw [hz, markPoint_markPoint (marks_right.mem_vertexFinset z)] at hy
      rw [ht.right z x hz, markPoint_markPoint (marks_right.mem_vertexFinset _)]
      simp only [Function.comp_def, remainder_inMap_two_mul_add_one] at hy ⊢
      exact hs z y hy
  have := ((IsoAlong.of_isoRelEnds (Prebordism.isoRelEnds_attach h'.hasEnds_remainder)).trans
    (IsoAlong.comp (Prebordism.hasEnds_cylinder _) h'.hasEnds_remainder
      (Prebordism.hasEnds_cylinder _) h.hasEnds_remainder (IsoAlong.cylinder t) hrem)).trans
    (.of_isoRelEnds (Prebordism.isoRelEnds_attach h.hasEnds_remainder).symm)
  rw [← isoHom_comp_toHom (W := rest h) (W' := rest h') (e := t) this, isoHom_tensor ht]
  rfl

variable {A : StratifiedComplex E.Label 0} {C : Iso A P.complex} {g : ℕ → ℕ → ℝ}

/-- The part of a linear subdivision over an inserted piece is a subdivided piece. -/
theorem exists_subdivided_piece (hC : IsLinearChart A P.complex g C.toHomeomorph)
    (h : IsInsertion P B f R) :
    ∃ (S' : DefectObj E) (B' : DefectBordism (DefectObj.empty E) S')
      (s : Iso S'.complex S.complex), Set.EqOn B'.outMap id S'.complex.vertices ∧
      Sub B'.complex A ∧ IsAlong C id f s.toHomeomorph ∧ B'.toHom ≫ isoHom s = B.toHom ∧
      (∀ t, t ∈ S'.complex.faces ↔
        t ∈ A.faces ∧ ∃ t' ∈ S.complex.faces, t'.image f = imageSimplex P.complex g t) ∧
      ∀ t, t ∈ B'.complex.faces ↔
        t ∈ A.faces ∧ imageSimplex P.complex g t ∈ (B.complex.map f).faces := by
  have sB : Sub (B.complex.map f) P.complex :=
    h.complex_eq ▸ Sub.union_right h.meet.label_eq h.meet.orient_eq
  obtain ⟨Q, sQ, CQ, -, hCQ, hQ⟩ := exists_subdivided_subcomplex hC sB
  obtain ⟨S', s, hs, hl, hS'⟩ := exists_subdivided_object hC S (m := f)
    ⟨h.injOn.mono h.vertices_boundary, fun t ht => h.sub_remainder.mem_faces (h.image_mem t ht)⟩
    fun t ht => (h.sub_remainder.label_eq _ (h.image_mem t ht)).trans (h.label_image ht)
  have hSQ : ∀ t ∈ S'.complex.faces, t ∈ Q.faces := fun t ht => by
    obtain ⟨htA, t', ht', htt⟩ := (hS' t).1 ht
    exact (hQ t).2 ⟨htA, htt ▸ (mem_faces_map h.injOn).2 ⟨t', (h.label_piece ht').1, rfl⟩⟩
  have h0 : ∀ s, s ∉ (DefectObj.empty E).complex.faces := fun s => Bool.false_ne_true
  have hK : (Prebordism.mk Q id id : Prebordism (DefectObj.empty E) S').HasEnds :=
    { injOn_in := Set.injOn_id _
      injOn_out := Set.injOn_id _
      label_in := fun t ht => absurd ht (h0 t)
      label_out := fun t ht => by
        rw [Prebordism.outMap_mk, image_id]
        exact (sQ.label_eq t (hSQ t ht)).symm.trans (hl t ht)
      disjoint_ends := Set.disjoint_left.2 fun v ⟨u, hu, _⟩ => absurd hu (h0 _) }
  obtain ⟨i, hi⟩ := exists_iso_map B.complex h.injOn
  have hal : IsoAlong (Prebordism.mk Q id id : Prebordism (DefectObj.empty E) S') B.toPrebordism
      (Iso.refl (DefectObj.empty E).complex).toHomeomorph s.toHomeomorph := by
    refine ⟨CQ.trans i.symm, fun x => absurd x.2.2.2.1 (h0 _), fun x y hy => ?_⟩
    have hB : Marks S.complex B.complex B.outMap := marks_out B.hasEnds
    obtain ⟨z, hz⟩ := hB.exists_point (s.toHomeomorph x)
    have hiz : i.toHomeomorph z = CQ.toHomeomorph y := Subtype.ext <| by
      rw [hi, hz, markPoint_markPoint (hB.mem_vertexFinset _), hCQ, hs x (sQ.point y) hy]
      exact markPoint_congr (fun v hv => congrArg f (h.outMap_eq (mem_vertexFinset.1 hv))) _
    exact (congrArg Subtype.val (i.toHomeomorph.symm_apply_eq.2 hiz.symm)).trans hz
  have hd := isDecorated_of_isoAlong (Prebordism.isDecorated_toPrebordism B) hK _ s hal
  refine ⟨S', hd.bordism, s, fun _ _ => rfl, sQ, hs, ?_, hS', hQ⟩
  have := isoHom_comp_toHom (W := B) (W' := hd.bordism) (e := Iso.refl _) (f := s) hal
  rw [isoHom_refl, Category.id_comp] at this
  exact this.symm

/-- A part of a linear subdivision over a part away from marked points is away from their part. -/
theorem disjoint_of_isAlong (hC : IsLinearChart A P.complex g C.toHomeomorph)
    {X X' : StratifiedComplex E.Label 1} {m m' : ℕ → ℕ} {e : X'.Space → X.Space}
    (hm : Marks X P.complex m) (hm' : Marks X' A m') (he : IsAlong C m' m e)
    {Q : StratifiedComplex E.Label 0} {F : Set ℕ}
    (hQ : ∀ v ∈ Q.vertices, v ∈ A.vertices ∧ (imageSimplex P.complex g {v} : Set ℕ) ⊆ F)
    (hd : Disjoint F (m '' X.vertices)) : Disjoint Q.vertices (m' '' X'.vertices) := by
  refine Set.disjoint_left.2 fun v hv ⟨u, hu, huv⟩ => ?_
  let x : X'.Space := ⟨_, single_mem_points hu⟩
  obtain ⟨y, hy⟩ := hm'.exists_point x
  have hvy : v ∈ A.support y.1 := by
    rw [support_of_marks hm' hy, ← huv]
    exact mem_image_of_mem m' ((ne_zero_iff_mem_support x u).1 (by simp [x]))
  obtain ⟨hvA, hvF⟩ := hQ v hv
  obtain ⟨p, hp⟩ := nonempty_of_mem_faces (hC.mem_points hvA).2.2.1
  have hpy : p ∈ P.complex.support (C.toHomeomorph y).1 :=
    hC.support_apply y ▸ mem_biUnion.2 ⟨v, hvy, hp⟩
  rw [support_of_marks hm (he x y hy)] at hpy
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hpy
  exact Set.disjoint_left.1 hd (hvF (mem_biUnion.2 ⟨v, mem_singleton_self v, hp⟩))
    ⟨w, mem_vertices_of_mem (e x).2.2.2.1 hw, rfl⟩

namespace IsSubdivision

/-- **Subdivided pieces.**  A piece inserted in a bordism is subdivided with it, and what is left
around it is the same up to the changes of the ends. -/
theorem exists_isInsertion {a : Iso M'.complex M.complex} {b : Iso N'.complex N.complex}
    (hP : IsSubdivision P' P C g a b) (h : IsInsertion P B f R) :
    ∃ (S' : DefectObj E) (B' : DefectBordism (DefectObj.empty E) S')
      (R' : StratifiedComplex E.Label 0) (h' : IsInsertion P' B' id R')
      (s : Iso S'.complex S.complex), B'.toHom ≫ isoHom s = B.toHom ∧
      (isoHom a ⊗ₘ isoHom s) ≫ (rest h).toHom = (rest h').toHom ≫ isoHom b ∧
      (∀ t, t ∈ B'.complex.faces ↔
        t ∈ A.faces ∧ imageSimplex P.complex g t ∈ (B.complex.map f).faces) ∧
      ∀ t, t ∈ R'.faces ↔ t ∈ A.faces ∧ imageSimplex P.complex g t ∈ R.faces := by
  obtain ⟨rfl, hC, ha, hb⟩ := hP
  obtain ⟨R', sR, CR, -, hCR, hR⟩ := exists_subdivided_subcomplex hC h.sub_remainder
  obtain ⟨S', B', s, ho, sB, hs, hB, hS, hBf⟩ := exists_subdivided_piece hC h
  have hrest : ∀ {X X' : DefectObj E} {m m' : ℕ → ℕ} {e : X'.complex.Space → X.complex.Space},
      IsAlong C m' m e → IsAlong CR m' m e := fun k x y hy => (hCR y).trans (k x (sR.point y) hy)
  have hv : ∀ v ∈ B'.complex.vertices, v ∈ P'.complex.vertices ∧
      (imageSimplex P.complex g {v} : Set ℕ) ⊆ f '' B.complex.vertices := fun v hv => by
    obtain ⟨hA, hf⟩ := (hBf {v}).1 hv
    exact ⟨hA, fun p hp => vertices_map h.injOn ▸ mem_vertices_of_mem hf hp⟩
  have h' : IsInsertion P' B' id R' := by
    refine ⟨ho, Set.injOn_id _, ?_, ?_, fun t ht => ?_, ?_, ?_⟩
    · rw [map_id]
      refine eq_union_of_subs sR sB fun t ht => ?_
      obtain ⟨x, rfl⟩ := exists_support_eq ht
      have hx := (C.toHomeomorph x).2.2.2.1
      rw [hC.support_apply, h.complex_eq, faces_union, ← h.complex_eq] at hx
      exact hx.imp (fun hx => (hR _).2 ⟨ht, hx⟩) fun hx => (hBf _).2 ⟨ht, hx⟩
    · rw [map_id]
      refine .of_subs sR sB fun t ht ht' => ⟨t, (hS t).2 ?_, image_id, Set.injOn_id _⟩
      obtain ⟨hA, htR⟩ := (hR t).1 ht
      obtain ⟨t', ht', htt, -⟩ := h.meet.exists_image _ htR ((hBf t).1 ht').2
      exact ⟨hA, t', ht', htt⟩
    · obtain ⟨hA, t', ht', htt⟩ := (hS t).1 ht
      rw [image_id]
      exact (hR t).2 ⟨hA, htt ▸ h.image_mem t' ht'⟩
    · rw [Set.image_id]
      exact disjoint_of_isAlong hC (marks_in P.hasEnds) (marks_in P'.hasEnds) ha hv h.disjoint_in
    · rw [Set.image_id]
      exact disjoint_of_isAlong hC (marks_out P.hasEnds) (marks_out P'.hasEnds) hb hv
        h.disjoint_out
  exact ⟨S', B', R', h', s, hB, isoHom_comp_rest h h' (hrest ha) (hrest hb) (hrest hs), hBf, hR⟩

end IsSubdivision

end FurtherTheory
