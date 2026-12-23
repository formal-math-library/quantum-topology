/-
The cells of a placed complex are polyhedral realisations.
-/
import Canon.Lemmas.Links2.Proofs.PlacedComplex.Face
import Canon.Lemmas.Links2.Proofs.PlacedComplex.Polytope
import Canon.Published2.PolyhedralRealization

/-!
# The cells of a placed complex

The points of the darts of a placed complex span a polytope for every vertex, edge, region and cell.
For one cell these polytopes form a polyhedral realisation.

## Main definitions

* `Published2.Links.PlacedComplex.body`: the polytope of a face.

## Main results

* `Published2.Links.PlacedComplex.isPolyhedralRealization`: the faces of a placed cell are realised.
-/

open Module Set NormalSurfaces.Knottedness PatternedComplex LowDimensionalTopology.Tower
open Published2.Links.PolytopeFace

namespace Published2.Links.PlacedComplex

variable {Q : PatternedComplex} {d e : Fin Q.size} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {pos : Fin Q.size → E} {k l : Fin 4} {x y : Face Q}

/-- The polytope of a face: the convex hull of the points of its darts. -/
def body (pos : Fin Q.size → E) (x : Face Q) : Set E :=
  convexHull ℝ (pos '' x.darts)

instance : Finite (Face Q) :=
  Finite.of_injective (fun x => (x.dim, x.darts)) fun _ _ h =>
    Face.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The polytope of an edge is a segment. -/
theorem body_one : body pos (face Q 1 d) = segment ℝ (pos d) (pos (Q.flip d)) := by
  have : {e | faceSetoid Q 1 d e} = {d, Q.flip d} := Set.ext fun e => sameCycle_flip_iff
  show convexHull ℝ (pos '' {e | faceSetoid Q 1 d e}) = _
  rw [this, image_pair, convexHull_pair]

/-- A dart is one of the darts of its face. -/
theorem self_mem_darts : d ∈ (face Q k d).darts :=
  Setoid.refl' _ d

/-- A face has a dart. -/
theorem darts_nonempty (x : Face Q) : x.darts.Nonempty := by
  obtain ⟨d, hd⟩ := x.exists_dart
  exact ⟨d, hd.ge (Setoid.refl' _ d)⟩

/-- The polytope of a face lies in that of its cell. -/
theorem body_subset_cell (h : x ≤ face Q 3 d) : body pos x ⊆ cellBody Q pos d := by
  obtain ⟨k, _, e, rfl⟩ := x
  obtain ⟨-, c, hec, hdc⟩ := h
  exact convexHull_mono (image_mono fun f hf =>
    Setoid.trans' _ hdc (faceSetoid_le_cell k (Setoid.trans' _ (Setoid.symm' _ hec) hf)))

/-- A face below a cell is the face of one of its darts. -/
theorem exists_eq_of_le_cell (h : x ≤ face Q 3 d) :
    ∃ e, Q.cellSetoid d e ∧ x = face Q x.dim e := by
  obtain ⟨k, _, e, rfl⟩ := x
  obtain ⟨-, c, hec, hdc⟩ := h
  exact ⟨c, hdc, face_eq_face.2 hec⟩

/-- The faces of the darts of a cell are faces of the cell. -/
theorem face_le_cell (h : Q.cellSetoid d e) (k : Fin 4) : face Q k e ≤ face Q 3 d :=
  ⟨Fin.le_last k, e, Setoid.refl' _ _, h⟩

/-- The faces of one dart lie on one another. -/
theorem face_mono (h : k ≤ l) : face Q k d ≤ face Q l d :=
  ⟨h, d, Setoid.refl' _ _, Setoid.refl' _ _⟩

section placed

variable (h : IsPlaced Q pos)
include h

/-- The polytope of a vertex is a point. -/
theorem body_zero : body pos (face Q 0 d) = {pos d} := by
  refine Subset.antisymm (convexHull_min ?_ (convex_singleton _))
    (singleton_subset_iff.2 (subset_convexHull ℝ _ ⟨d, self_mem_darts, rfl⟩))
  rintro _ ⟨e, he, rfl⟩
  rcases sameCycle_rot_iff.1 he with rfl | rfl | rfl <;> simp [h.pos_rot]

/-- The polytope of a face on the boundary of another lies in the polytope of the other. -/
theorem body_mono (hxy : x ≤ y) : body pos x ⊆ body pos y := by
  obtain ⟨k, _, d, rfl⟩ := x
  obtain ⟨l, _, e, rfl⟩ := y
  obtain ⟨hkl, c, hdc, hec⟩ := hxy
  change k ≤ l at hkl
  have hd : face Q k d = face Q k c := face_eq_face.2 hdc
  have he : face Q l e = face Q l c := face_eq_face.2 hec
  change body pos (face Q k d) ⊆ body pos (face Q l e)
  rw [hd, he]
  clear hd he hdc hec d e
  rcases hkl.eq_or_lt with rfl | hkl
  · exact subset_rfl
  by_cases hl : l = 3
  · subst hl
    exact body_subset_cell (face_mono hkl.le)
  by_cases hk : k = 0
  · subst hk
    rw [body_zero h]
    exact singleton_subset_iff.2 (subset_convexHull ℝ _ ⟨c, self_mem_darts, rfl⟩)
  · obtain rfl : k = 1 := by omega
    obtain rfl : l = 2 := by omega
    rw [body_one]
    exact h.segment_subset_facet (.refl _ _)

/-- The polytope of a face of a cell is a face of the polytope of the cell. -/
theorem isExposed_body (hx : x ≤ face Q 3 d) : IsExposed ℝ (cellBody Q pos d) (body pos x) := by
  obtain ⟨e, he, hxe⟩ := exists_eq_of_le_cell hx
  obtain ⟨k, D, hD⟩ := x
  change _ = face Q k e at hxe
  rw [hxe, cellBody_congr he]
  have hfin : (pos '' {f | Q.cellSetoid e f}).Finite := Set.toFinite _
  have h2 : IsExposed ℝ (cellBody Q pos e) (facet Q pos e) := by
    exact (isExposed_iff_affine ⟨_, pos_mem_facet (.refl _ _)⟩
      (facet_subset_cellBody (Q.cellSetoid.refl' e))).2 (h.exists_support e)
  have h1 : IsExposed ℝ (cellBody Q pos e) (segment ℝ (pos e) (pos (Q.flip e))) := by
    exact isExposed_trans hfin h2 ((isExposed_iff_affine ⟨_, left_mem_segment ℝ _ _⟩
      (h.segment_subset_facet (.refl _ _))).2 (h.exists_side e))
  by_cases hk : k = 3
  · subst hk
    exact .refl _
  by_cases hk : k = 2
  · subst hk
    exact h2
  by_cases hk : k = 1
  · subst hk
    rw [body_one]
    exact h1
  obtain rfl : k = 0 := by omega
  rw [body_zero h]
  refine isExposed_trans hfin h1 ?_
  have h3 := PlaneConvex.left_mem_extremePoints_segment (pos e) (pos (Q.flip e))
  rw [← convexHull_pair] at h3 ⊢
  exact isExposed_singleton_of_mem_extremePoints_convexHull (Set.toFinite _) h3

/-- A face of a cell whose polytope lies in that of another face of the cell is on the boundary of
the other face. -/
theorem le_of_body_subset (hx : x ≤ face Q 3 d) (hy : y ≤ face Q 3 d)
    (hxy : body pos x ⊆ body pos y) : x ≤ y := by
  obtain ⟨a, ha, hxa⟩ := exists_eq_of_le_cell hx
  obtain ⟨b, hb, hyb⟩ := exists_eq_of_le_cell hy
  obtain ⟨k, D, hD⟩ := x
  obtain ⟨l, D', hD'⟩ := y
  change _ = face Q k a at hxa
  change _ = face Q l b at hyb
  have hab : Q.cellSetoid a b := Q.cellSetoid.trans' (Q.cellSetoid.symm' ha) hb
  have hexp : IsExposed ℝ (cellBody Q pos a) (body pos (face Q 0 a)) :=
    isExposed_body h (face_le_cell (Q.cellSetoid.refl' a) 0)
  have hsub := body_subset_cell (pos := pos) (face_le_cell hab l)
  rw [hxa, hyb] at hxy ⊢
  clear hxa hyb hD hD' hx hy D D' ha hb
  by_cases hl : l = 3
  · subst hl
    exact face_le_cell (Q.cellSetoid.symm' hab) k
  by_cases hk : k = 0
  · subst hk
    rw [body_zero h] at hxy hexp
    have hmem := extremePoints_convexHull_subset (exposedPoints_subset_extremePoints
      (mem_exposedPoints_iff_exposed_singleton.2 (hexp.mono hsub hxy)))
    obtain ⟨c, hc, hca⟩ := hmem
    exact ⟨Fin.zero_le l, c, sameCycle_rot_of_pos_eq h
      (Q.cellSetoid.trans' hab (faceSetoid_le_cell l hc)) hca, hc⟩
  have hrank : ∀ {A B : Set E}, A ⊆ B → 0 < finrank ℝ (vectorSpan ℝ B) →
      finrank ℝ (vectorSpan ℝ A) ≤ finrank ℝ (vectorSpan ℝ B) := fun hAB hB =>
    have := FiniteDimensional.of_finrank_pos hB
    Submodule.finrank_mono (vectorSpan_mono ℝ hAB)
  have h2 : body pos (face Q k a) ⊆ facet Q pos b :=
    hxy.trans (body_mono h (face_mono (by omega : l ≤ 2)))
  by_cases hk3 : k = 3
  · subst hk3
    have := hrank h2 (by rw [h.finrank_facet]; norm_num)
    rw [h.finrank_facet, show body pos (face Q 3 a) = cellBody Q pos a from rfl,
      h.finrank_cellBody] at this
    omega
  by_cases hk1 : k = 1
  · subst hk1
    rw [body_one] at h2 hxy
    have hmid : midpoint ℝ (pos a) (pos (Q.flip a)) ∈ openEdge Q pos a :=
      midpoint_mem_openSegment _ _
    have hreg := region_of_mem h hab (h2 (left_mem_segment ℝ _ _)) (h2 (right_mem_segment ℝ _ _))
    by_cases hl0 : l = 0
    · subst hl0
      rw [body_zero h] at hxy
      exact absurd ((hxy (right_mem_segment ℝ _ _)).trans (hxy (left_mem_segment ℝ _ _)).symm)
        (h.pos_flip_ne a)
    by_cases hl1 : l = 1
    · subst hl1
      rw [body_one] at hxy
      have hmid' := hxy (openSegment_subset_segment ℝ _ _ hmid)
      rcases hreg with h3 | h3
      · exact (congrArg _ (h.eq_of_mem_openEdge a b h3 ⟨_, hmid, hmid'⟩)).le
      · have h4 := h.eq_of_mem_openEdge _ b h3 ⟨_, by
          rwa [openEdge, Q.flip_flip, openSegment_symm], hmid'⟩
        exact (face_eq_face.2 (sameCycle_flip_iff.2 (.inr h4.symm))).le
    obtain rfl : l = 2 := by omega
    rcases hreg with h3 | h3
    · exact ⟨(by decide : (1 : Fin 4) ≤ 2), a, self_mem_darts, h3.symm⟩
    · exact ⟨(by decide : (1 : Fin 4) ≤ 2), Q.flip a, sameCycle_flip_iff.2 (.inr rfl), h3.symm⟩
  obtain rfl : k = 2 := by omega
  by_cases hl1 : l = 2
  · subst hl1
    obtain ⟨p, hp⟩ := intrinsicInterior_nonempty (S := pos '' {e | Q.SameRegion a e})
      (Set.toFinite _) ⟨_, a, .refl _ _, rfl⟩
    rcases h.region_of_mem_inner a b ⟨p, hp, h2 (intrinsicInterior_subset hp)⟩ with h3 | ⟨hg, h3⟩
    · exact (face_eq_face.2 h3).le
    · exact absurd (Q.cellSetoid.trans' hab (cellSetoid_of_sameRegion h3.symm))
        (h.not_cellSetoid_glue hg)
  have h3 : facet Q pos a ⊆ segment ℝ (pos b) (pos (Q.flip b)) := by
    rw [← body_one]
    exact hxy.trans (body_mono h (face_mono (by omega : l ≤ 1)))
  have h4 := finrank_vectorSpan_segment (h.pos_flip_ne b)
  have := hrank h3 (by rw [h4]; norm_num)
  rw [h.finrank_facet, h4] at this
  omega

/-- The non-empty faces of the polytope of a cell are the polytopes of its faces. -/
theorem exists_body_eq {F : Set E} (hF : IsExposed ℝ (cellBody Q pos d) F) (hne : F.Nonempty) :
    ∃ x ≤ face Q 3 d, body pos x = F := by
  have hfin : (pos '' {e | Q.cellSetoid d e}).Finite := toFinite _
  obtain ⟨p, hp⟩ : (intrinsicInterior ℝ F).Nonempty := by
    obtain ⟨T, hTS, hT, rfl⟩ := exists_eq_convexHull hF hne
    exact intrinsicInterior_nonempty (hfin.subset hTS) hT
  have hpF := intrinsicInterior_subset hp
  by_cases h3 : p ∈ intrinsicInterior ℝ (cellBody Q pos d)
  · exact ⟨_, le_rfl, Subset.antisymm (subset_of_inter_nonempty hF subset_rfl ⟨p, h3, hpF⟩)
      hF.subset⟩
  obtain ⟨e, he, hpe⟩ := mem_iUnion₂.1 (h.frontier_cell d (not_imp_comm.1
    (mem_intrinsicInterior_of_notMem_frontier (hF.subset hpF)) h3))
  -- a face that contains an inner point of `F` contains `F`
  have key : ∀ x ≤ face Q 3 d, p ∈ body pos x → F ⊆ body pos x ∧ IsExposed ℝ (body pos x) F :=
    fun x hx hpx =>
      have hFx := subset_of_inter_nonempty (isExposed_body h hx) hF.subset ⟨p, hp, hpx⟩
      ⟨hFx, hF.mono (isExposed_body h hx).subset hFx⟩
  have he2 := face_le_cell he 2
  obtain ⟨hsub, hexp⟩ := key _ he2 hpe
  by_cases h2 : p ∈ intrinsicInterior ℝ (facet Q pos e)
  · exact ⟨_, he2, Subset.antisymm (subset_of_inter_nonempty hexp subset_rfl ⟨p, h2, hpF⟩) hsub⟩
  obtain ⟨f, hf, hpf⟩ := mem_iUnion₂.1 (h.frontier_region e (not_imp_comm.1
    (mem_intrinsicInterior_of_notMem_frontier hpe) h2))
  have hdf := Q.cellSetoid.trans' he (cellSetoid_of_sameRegion hf)
  have hend : ∀ g, Q.cellSetoid d g → p = pos g → ∃ x ≤ face Q 3 d, body pos x = F := by
    rintro g hg rfl
    have h0 := (key _ (face_le_cell hg 0) (by rw [body_zero h]; rfl)).1
    refine ⟨_, face_le_cell hg 0, Subset.antisymm ?_ h0⟩
    rw [body_zero h]
    exact singleton_subset_iff.2 hpF
  by_cases hp0 : p = pos f
  · exact hend f hdf hp0
  by_cases hp1 : p = pos (Q.flip f)
  · exact hend _ (Q.cellSetoid.trans' hdf (StateCircles.circleSetoid_apply_right _ _ _)) hp1
  have hf1 := face_le_cell hdf 1
  obtain ⟨hsub, hexp⟩ := key _ hf1 (by rwa [body_one])
  refine ⟨_, hf1, Subset.antisymm ?_ hsub⟩
  rw [body_one] at hexp ⊢
  have ho := mem_openSegment_of_ne_left_right (Ne.symm hp0) (Ne.symm hp1) hpf
  exact (hexp.convex (convex_segment _ _)).segment_subset
    (hexp.isExtreme.left_mem_of_mem_openSegment (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      hpF ho)
    (hexp.isExtreme.right_mem_of_mem_openSegment (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      hpF ho)

/-- **A placed cell is a polyhedral realisation of its faces.** -/
theorem isPolyhedralRealization (d : Fin Q.size) :
    IsPolyhedralRealization fun x : Iic (face Q 3 d) => body pos x.1 := by
  refine ⟨⟨?_, ?_, ?_, locallyFinite_of_finite _⟩, fun x y =>
    ⟨le_of_body_subset h x.2 y.2, body_mono h⟩⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨(toFinite (pos '' x.1.darts)).toFinset, by simpa using darts_nonempty x.1,
      by simp [body]⟩
  · rintro _ ⟨x, rfl⟩ F hF hx
    have hfin : (pos '' {e | Q.cellSetoid d e}).Finite := toFinite _
    obtain ⟨y, hy, he⟩ := exists_body_eq h (isExposed_trans hfin (isExposed_body h x.2) hx) hF
    exact ⟨⟨y, hy⟩, he⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    have hxy := (isExposed_body h x.2).inter (isExposed_body h y.2)
    exact ⟨hxy.mono (isExposed_body h x.2).subset inter_subset_left,
      hxy.mono (isExposed_body h y.2).subset inter_subset_right⟩

end placed

end Published2.Links.PlacedComplex
