import Canon.Lemmas.DefectTQFT.Bord.SphereCone
import Canon.Lemmas.FurtherTheory.PointDefects.NestedPieces

/-!
# Disjoint pieces

Two disjoint pieces of a bordism form one piece.  So the rest around either of them is the common
rest with the boundary of the other one filled.

* `FurtherTheory.pair B T`: two pieces side by side.
* `FurtherTheory.exists_common_rest`: what is left around two disjoint pieces.
* `FurtherTheory.exists_rest_exchange`: the rests around two disjoint pieces.
-/

open Finset CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex
open DefectTQFT.DefectBordism (IsInsertion)

noncomputable section

universe u

namespace FurtherTheory

variable {n : ℕ} {E : DefectTQFT.DefectData.{u} (n + 1)} {M N S L : DefectObj E}
  {P : DefectBordism M N} {B : DefectBordism (DefectObj.empty E) S}
  {T : DefectBordism (DefectObj.empty E) L} {f f' : ℕ → ℕ} {R R' : StratifiedComplex E.Label 0}

theorem vertices_empty_tensor_empty :
    ((DefectObj.empty E).tensor (DefectObj.empty E)).complex.vertices = ∅ := by
  rw [DefectObj.complex_empty_tensor]
  exact (congrArg _ (StratifiedComplex.map_empty _)).trans StratifiedComplex.vertices_empty

/-- Two pieces side by side, as one piece. -/
def pair (B : DefectBordism (DefectObj.empty E) S) (T : DefectBordism (DefectObj.empty E) L) :
    DefectBordism (DefectObj.empty E) (S.tensor L) where
  complex := (B.tensor T).complex
  inMap := id
  outMap := (B.tensor T).outMap
  injOn_in := Set.injOn_id _
  injOn_out := (B.tensor T).injOn_out
  label_in _ hs := absurd hs Bool.false_ne_true
  label_out := (B.tensor T).label_out
  disjoint_ends := by
    rw [DefectObj.vertices_empty_eq, Set.image_empty]
    exact Set.empty_disjoint _
  isModelled v hv _ ho := (B.tensor T).isModelled v hv
    (by rw [vertices_empty_tensor_empty, Set.image_empty]; exact id) ho
  cone_in _ hv := absurd hv Bool.false_ne_true
  cone_out := (B.tensor T).cone_out

theorem map_pair (hB : IsInsertion P B f R) (hT : IsInsertion P T f' R')
    (hd : Disjoint (f '' B.complex.vertices) (f' '' T.complex.vertices)) :
    Set.InjOn (sumMap f f') (pair B T).complex.vertices ∧
      (pair B T).complex.map (sumMap f f') = (B.complex.map f).union (T.complex.map f') :=
  map_sumMap hB.injOn hT.injOn fun x hx y hy => hd.ne_of_mem ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

/-- What is left around both of two disjoint pieces. -/
theorem exists_common_rest (hB : IsInsertion P B f R) (hT : IsInsertion P T f' R')
    (hd : Disjoint (f '' B.complex.vertices) (f' '' T.complex.vertices)) :
    ∃ R₂ : StratifiedComplex E.Label 0, R = (T.complex.map f').union R₂ ∧
      R' = (B.complex.map f).union R₂ ∧ IsInsertion P (pair B T) (sumMap f f') R₂ := by
  have hd' : Disjoint (B.complex.map f).vertices (T.complex.map f').vertices := by
    rwa [vertices_map hB.injOn, vertices_map hT.injOn]
  have sB : Sub (B.complex.map f) P.complex :=
    hB.complex_eq ▸ Sub.union_right hB.meet.label_eq hB.meet.orient_eq
  have sT : Sub (T.complex.map f') P.complex :=
    hT.complex_eq ▸ Sub.union_right hT.meet.label_eq hT.meet.orient_eq
  have sR := hB.sub_remainder
  have sR' := hT.sub_remainder
  let R₂ := P.complex.restrict (fun s => s ∈ R.faces ∧ s ∈ R'.faces) fun s t _ hs hts ht =>
    ⟨R.isSome_of_subset hs.1 hts ht, R'.isSome_of_subset hs.2 hts ht⟩
  have s2 : Sub R₂ P.complex := sub_restrict _ _ _
  have h2 : ∀ s, s ∈ R₂.faces ↔ s ∈ R.faces ∧ s ∈ R'.faces := fun s =>
    mem_faces_restrict.trans (and_iff_right_of_imp fun h => sR.mem_faces h.1)
  have hPB : ∀ s ∈ P.complex.faces, s ∈ R.faces ∨ s ∈ (B.complex.map f).faces := fun s hs =>
    (faces_union _ _).subset (hB.complex_eq ▸ hs)
  have hPT : ∀ s ∈ P.complex.faces, s ∈ R'.faces ∨ s ∈ (T.complex.map f').faces := fun s hs =>
    (faces_union _ _).subset (hT.complex_eq ▸ hs)
  have hS : ∀ t ∈ S.complex.faces, t.image f ∈ R₂.faces := fun t ht => by
    refine (h2 _).2 ⟨hB.image_mem t ht, ?_⟩
    exact (hPT _ (sR.mem_faces (hB.image_mem t ht))).resolve_right (not_mem_faces_of_disjoint hd'
      ((mem_faces_map hB.injOn).2 ⟨t, (hB.label_piece ht).1, rfl⟩))
  have hL : ∀ t ∈ L.complex.faces, t.image f' ∈ R₂.faces := fun t ht => by
    refine (h2 _).2 ⟨?_, hT.image_mem t ht⟩
    exact (hPB _ (sR'.mem_faces (hT.image_mem t ht))).resolve_right
      (not_mem_faces_of_disjoint hd'.symm
        ((mem_faces_map hT.injOn).2 ⟨t, (hT.label_piece ht).1, rfl⟩))
  refine ⟨R₂, ?_, ?_, ?_⟩
  · refine eq_of_isInsertion hB (sT.union s2) (fun s hs => ?_) (fun s hs hsB => ?_) fun t ht =>
      (faces_union _ _).ge (Or.inr (hS t ht))
    · rw [faces_union]
      exact (hPB s hs).imp (fun hR => (hPT s hs).symm.imp id fun hR' => (h2 s).2 ⟨hR, hR'⟩) id
    · rw [faces_union] at hs
      obtain ⟨t, ht, hts, -⟩ := hB.meet.exists_image s
        ((h2 s).1 (hs.resolve_left (not_mem_faces_of_disjoint hd' hsB))).1 hsB
      exact ⟨t, ht, hts⟩
  · refine eq_of_isInsertion hT (sB.union s2) (fun s hs => ?_) (fun s hs hsT => ?_) fun t ht =>
      (faces_union _ _).ge (Or.inr (hL t ht))
    · rw [faces_union]
      exact (hPT s hs).imp (fun hR' => (hPB s hs).symm.imp id fun hR => (h2 s).2 ⟨hR, hR'⟩) id
    · rw [faces_union] at hs
      obtain ⟨t, ht, hts, -⟩ := hT.meet.exists_image s
        ((h2 s).1 (hs.resolve_left (not_mem_faces_of_disjoint hd'.symm hsT))).2 hsT
      exact ⟨t, ht, hts⟩
  · obtain ⟨hF, hU⟩ := map_pair hB hT hd
    have hFv : sumMap f f' '' (pair B T).complex.vertices =
        f '' B.complex.vertices ∪ f' '' T.complex.vertices := by
      rw [← vertices_map hF, hU, vertices_union, vertices_map hB.injOn, vertices_map hT.injOn]
    have e0 : sumMap f f' ∘ (2 * ·) = f := funext (sumMap_two_mul f f')
    have e1 : sumMap f f' ∘ (2 * · + 1) = f' := funext (sumMap_two_mul_add_one f f')
    refine ⟨fun v hv => ?_, hF, ?_, hU ▸ MeetAlong.of_subs s2 (sB.union sT) fun s hs hs' => ?_,
      fun t ht => ?_, ?_, ?_⟩
    · rcases mem_vertices_tensor S L v hv with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · exact (ite_two_mul _ _ a).trans (congrArg (2 * ·) (hB.outMap_eq ha))
      · exact (ite_two_mul_add_one _ _ a).trans (congrArg (2 * · + 1) (hT.outMap_eq ha))
    · rw [hU]
      refine eq_union_of_subs s2 (sB.union sT) fun s hs => ?_
      rw [faces_union (B.complex.map f)]
      exact (hPB s hs).elim (fun hR => (hPT s hs).imp (fun hR' => (h2 s).2 ⟨hR, hR'⟩) Or.inr)
        fun h => Or.inr (Or.inl h)
    · obtain ⟨hR, hR'⟩ := (h2 s).1 hs
      rw [faces_union] at hs'
      rcases hs' with hs' | hs'
      · obtain ⟨t, ht, rfl, hinj⟩ := hB.meet.exists_image s hR hs'
        refine ⟨t.image (2 * ·), (faces_union _ _).ge (Or.inl
          ((mem_faces_map (injOn_two_mul _)).2 ⟨t, ht, rfl⟩)), by rw [image_image, e0], ?_⟩
        rw [coe_image]
        exact Set.InjOn.image_of_comp (e0.symm ▸ hinj)
      · obtain ⟨t, ht, rfl, hinj⟩ := hT.meet.exists_image s hR' hs'
        refine ⟨t.image (2 * · + 1), (faces_union _ _).ge (Or.inr
          ((mem_faces_map (injOn_two_mul_add_one _)).2 ⟨t, ht, rfl⟩)), by rw [image_image, e1], ?_⟩
        rw [coe_image]
        exact Set.InjOn.image_of_comp (e1.symm ▸ hinj)
    · rcases (faces_union _ _).subset ht with ht | ht
      · obtain ⟨w, hw, rfl⟩ := exists_of_mem_faces_map ht
        rw [image_image]
        exact e0.symm ▸ hS w hw
      · obtain ⟨w, hw, rfl⟩ := exists_of_mem_faces_map ht
        rw [image_image]
        exact e1.symm ▸ hL w hw
    · rw [hFv]
      exact hB.disjoint_in.union_left hT.disjoint_in
    · rw [hFv]
      exact hB.disjoint_out.union_left hT.disjoint_out

/-- The cylinder on the boundary of a piece is disjoint from the other piece. -/
theorem stem_ne (hB : IsInsertion P B f R)
    (hd : Disjoint (f '' B.complex.vertices) (f' '' T.complex.vertices)) :
    ∀ x ∈ (Prebordism.prism S.complex).vertices, ∀ b ∈ T.complex.vertices,
      stem 1 f x ≠ 3 * f' b + 2 := fun x hx b hb he => by
  have hm := stem_mod 1 f x
  have hs := stem_high 1 f (x / 3)
  rw [show 3 * (x / 3) + 2 = x by omega] at hs
  exact hd.ne_of_mem ⟨x / 3, hB.vertices_boundary (mem_vertices_prism.1 hx), rfl⟩ ⟨b, hb, rfl⟩
    (by omega)

/-- **Disjoint pieces**: the rests around two disjoint pieces are the common rest, with the boundary
of the other piece filled. -/
theorem exists_rest_exchange (hB : IsInsertion P B f R) (hT : IsInsertion P T f' R')
    (hd : Disjoint (f '' B.complex.vertices) (f' '' T.complex.vertices)) :
    ∃ u : (M ⊗ S) ⊗ L ⟶ N, (rest hB).toHom = fill T.toHom u ∧
      (rest hT).toHom = fill B.toHom (exchange u) := by
  have i3 := Prebordism.injOn_three_add_two
  obtain ⟨R₂, rfl, rfl, h⟩ := exists_common_rest hB hT hd
  have hU := (map_pair hB hT hd).2
  have iS := (complex_rest hB).2.2
  have iL := (complex_rest hT).2.2
  have hBp : (B.complex.map f).faces ⊆ ((pair B T).complex.map (sumMap f f')).faces := by
    rw [hU, faces_union]
    exact Set.subset_union_left
  have hTp : (T.complex.map f').faces ⊆ ((pair B T).complex.map (sumMap f f')).faces := by
    rw [hU, faces_union]
    exact Set.subset_union_right
  have i₁ : Set.InjOn (fun b => 3 * f b + 2) B.complex.vertices :=
    (i3 Set.univ).comp hB.injOn (Set.mapsTo_univ _ _)
  have i₂ : Set.InjOn (fun b => 3 * f' b + 2) T.complex.vertices :=
    (i3 Set.univ).comp hT.injOn (Set.mapsTo_univ _ _)
  have n₁ := stem_ne hB hd
  have n₂ := stem_ne hT hd.symm
  have key₁ : M ◁ (S ◁ T.toHom) ≫ (rest h).toHom = M ◁ (ρ_ S).hom ≫ (rest hB).toHom := by
    obtain ⟨hr, hc⟩ := map_sumMap iS i₂ n₁
    refine whisker_comp_rest h hB hTp (fun t ht => hBp ?_) ((DefectBordism.cylinder S).tensor T)
      (DefectObj.injOn_half_tensorEmpty S) (DefectObj.complex_half_tensorEmpty S) hr
      (hc.trans (by rw [map_map hT.injOn (i3 _)]; rfl)) (fun v hv => ?_) fun v hv => ?_
    · exact (mem_faces_map hB.injOn).2 ⟨t, (hB.label_piece ht).1, rfl⟩
    · rcases mem_vertices_tensor S _ v hv with ⟨a, -, rfl⟩ | ⟨a, ha, -⟩
      · rw [show ((DefectBordism.cylinder S).tensor T).inMap (2 * a) = 2 * (3 * a) from
          ite_two_mul _ _ a, sumMap_two_mul, Nat.mul_div_cancel_left a two_pos]
      · exact absurd ha Bool.false_ne_true
    · rcases mem_vertices_tensor S L v hv with ⟨a, -, rfl⟩ | ⟨a, ha, rfl⟩
      · rw [show ((DefectBordism.cylinder S).tensor T).outMap (2 * a) = 2 * (3 * a + 2) from
          ite_two_mul _ _ a, sumMap_two_mul, sumMap_two_mul, stem_high]
      · rw [show ((DefectBordism.cylinder S).tensor T).outMap (2 * a + 1) = 2 * T.outMap a + 1 from
          ite_two_mul_add_one _ _ a, sumMap_two_mul_add_one, sumMap_two_mul_add_one,
          hT.outMap_eq ha, id_eq]
  have key₂ : M ◁ (B.toHom ▷ L) ≫ (rest h).toHom = M ◁ (λ_ L).hom ≫ (rest hT).toHom := by
    obtain ⟨hr, hc⟩ := map_sumMap i₁ iL fun x hx y hy => (n₂ y hy x hx).symm
    refine whisker_comp_rest h hT hBp (fun t ht => hTp ?_) (B.tensor (DefectBordism.cylinder L))
      (DefectObj.injOn_half_emptyTensor L) (DefectObj.complex_half_emptyTensor L) hr
      (hc.trans ?_) (fun v hv => ?_) fun v hv => ?_
    · exact (mem_faces_map hT.injOn).2 ⟨t, (hT.label_piece ht).1, rfl⟩
    · rw [map_map hB.injOn (i3 _)]
      refine union_comm_of_disjoint ?_
      rw [vertices_map i₁, vertices_map iL]
      exact Set.disjoint_left.2 fun _ ⟨x, hx, he⟩ ⟨y, hy, he'⟩ => n₂ y hy x hx (he'.trans he.symm)
    · rcases mem_vertices_tensor _ L v hv with ⟨a, ha, -⟩ | ⟨a, -, rfl⟩
      · exact absurd ha Bool.false_ne_true
      · rw [show (B.tensor (DefectBordism.cylinder L)).inMap (2 * a + 1) = 2 * (3 * a) + 1 from
          ite_two_mul_add_one _ _ a, sumMap_two_mul_add_one, show (2 * a + 1) / 2 = a by omega]
    · rcases mem_vertices_tensor S L v hv with ⟨a, ha, rfl⟩ | ⟨a, -, rfl⟩
      · rw [show (B.tensor (DefectBordism.cylinder L)).outMap (2 * a) = 2 * B.outMap a from
          ite_two_mul _ _ a, sumMap_two_mul, sumMap_two_mul, hB.outMap_eq ha, id_eq]
      · rw [show (B.tensor (DefectBordism.cylinder L)).outMap (2 * a + 1) = 2 * (3 * a + 2) + 1 from
          ite_two_mul_add_one _ _ a, sumMap_two_mul_add_one, sumMap_two_mul_add_one, stem_high]
  refine ⟨(α_ M S L).hom ≫ (rest h).toHom, ?_, ?_⟩
  · simp [fill, key₁]
  · have e : M ◁ (L ◁ B.toHom) ≫ M ◁ (β_ L S).hom ≫ (rest h).toHom =
        M ◁ (ρ_ L).hom ≫ (rest hT).toHom := by
      rw [← whiskerLeft_comp_assoc, BraidedCategory.braiding_naturality_right,
        whiskerLeft_comp_assoc, key₂, ← whiskerLeft_comp_assoc]
      exact congrArg (M ◁ · ≫ _) (braiding_leftUnitor L)
    simp [fill, exchange, e]

end FurtherTheory
