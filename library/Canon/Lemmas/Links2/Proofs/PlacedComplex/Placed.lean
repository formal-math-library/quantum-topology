/-
Placed complexes in the proofs and polyhedral realisations.
-/
import Canon.Lemmas.Links2.Proofs.PlacedComplex.Realization

/-!
# Placed complexes and polyhedral realisations

The proofs place a patterned complex in a normed space by one point for the tail of every dart, and
`LowDimensionalTopology.Tower.IsPlaced` collects the conditions on these points.  Officially a complex of
polytopes is a polyhedral realisation of the partially ordered set of its cells.  Both notions are
compared here for the convex hulls of the points of the darts of the vertices, edges, regions and
cells.

## Main results

* `Published2.Links.PlacedComplex.isPlaced_iff`: a complex is placed exactly when the faces of each
  of its cells form a polyhedral realisation, glued darts fit, and neither two cells nor two regions
  have a common inner point, unless the regions are glued.
* `Published2.Links.PlacedComplex.placedSpace_eq_iUnion`: the space of a placed complex is the
  underlying space of the polytopes.
* `Published2.Links.PlacedComplex.isPolyhedralRealization_iff`: the polytopes of all cells together
  form one realisation exactly when any two cells meet in a common face.
-/

open Module Set NormalSurfaces.Knottedness PatternedComplex LowDimensionalTopology.Tower
open Published2.Links.PolytopeFace

namespace Published2.Links.PlacedComplex

variable {Q : PatternedComplex} {d e : Fin Q.size} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {pos : Fin Q.size → E} {k l : Fin 4} {x y : Face Q}

/-- Every face belongs to a cell. -/
theorem exists_le_cell (x : Face Q) : ∃ d, x ≤ face Q 3 d := by
  obtain ⟨k, _, d, rfl⟩ := x
  exact ⟨d, face_le_cell (Setoid.refl' _ d) k⟩

/-- A face on the boundary of a face of the same dimension is that face. -/
theorem eq_of_le_of_dim_eq (hxy : x ≤ y) (h : x.dim = y.dim) : x = y :=
  le_antisymm hxy ⟨h.ge, by rw [inter_comm]; exact hxy.2⟩

/-- A smaller face on the boundary of a face is on the boundary of a face of one dimension less. -/
theorem exists_le_face (hkl : (l : ℕ) = k + 1) (hx : x ≤ face Q l d) (hne : x ≠ face Q l d) :
    ∃ c, faceSetoid Q l d c ∧ x ≤ face Q k c := by
  obtain ⟨hdim, c, hcx, hdc⟩ := id hx
  refine ⟨c, hdc, ?_, c, hcx, self_mem_darts⟩
  have h1 : (x.dim : ℕ) ≤ l := hdim
  have h2 : (x.dim : ℕ) ≠ l := fun h => hne (eq_of_le_of_dim_eq hx (Fin.ext h))
  show (x.dim : ℕ) ≤ k
  omega

/-- The polytope of a face has a point. -/
theorem body_nonempty (x : Face Q) : (body pos x).Nonempty :=
  convexHull_nonempty_iff.2 ((darts_nonempty x).image _)

section realised

variable (H : ∀ d, IsPolyhedralRealization fun x : Iic (face Q 3 d) => body pos x.1)
include H

/-- The polytope of a face on the boundary of another is a face of the polytope of the other. -/
theorem isExposed_of_le (hxy : x ≤ y) : IsExposed ℝ (body pos y) (body pos x) := by
  obtain ⟨d, hy⟩ := exists_le_cell y
  have h := ((H d).1.2.2.1 _ ⟨⟨y, hy⟩, rfl⟩ _ ⟨⟨x, hxy.trans hy⟩, rfl⟩).1
  rwa [inter_eq_right.2 (((H d).2 ⟨x, hxy.trans hy⟩ ⟨y, hy⟩).2 hxy)] at h

/-- The non-empty faces of the polytope of a face are the polytopes of the faces on its boundary. -/
theorem exists_le_of_isExposed {F : Set E} (hF : IsExposed ℝ (body pos y) F) (hne : F.Nonempty) :
    ∃ x ≤ y, body pos x = F := by
  obtain ⟨d, hy⟩ := exists_le_cell y
  obtain ⟨x, hx⟩ := (H d).1.2.1 _ ⟨⟨y, hy⟩, rfl⟩ F hne hF
  exact ⟨x, ((H d).2 x ⟨y, hy⟩).1 (hx.trans_subset hF.subset), hx⟩

/-- The points of the darts at one tail agree. -/
theorem body_zero_eq (d : Fin Q.size) : body pos (face Q 0 d) = {pos d} := by
  have hfin : (pos '' (face Q 0 d).darts).Finite := toFinite _
  obtain ⟨p, hp⟩ := (hfin.isCompact_convexHull (𝕜 := ℝ)).extremePoints_nonempty
    (body_nonempty (face Q 0 d))
  obtain ⟨x, hx, he⟩ := exists_le_of_isExposed H (y := face Q 0 d)
    (isExposed_singleton_of_mem_extremePoints_convexHull hfin hp) (singleton_nonempty p)
  rw [eq_of_le_of_dim_eq hx (le_antisymm hx.1 (Fin.zero_le _))] at he
  have : pos d ∈ body pos (face Q 0 d) := subset_convexHull ℝ _ ⟨d, self_mem_darts, rfl⟩
  rw [he] at this ⊢
  rw [this]

/-- An edge has two ends. -/
theorem pos_flip_ne (d : Fin Q.size) : pos (Q.flip d) ≠ pos d := by
  intro he
  have h1 : body pos (face Q 1 d) ⊆ body pos (face Q 0 d) := by
    rw [body_one, he, segment_same, body_zero_eq H]
  have h2 := ((H d).2 ⟨_, face_le_cell (Setoid.refl' _ d) 1⟩
    ⟨_, face_le_cell (Setoid.refl' _ d) 0⟩).1 h1
  exact absurd h2.1 (by decide : ¬ (1 : Fin 4) ≤ 0)

/-- The dimension goes up by one from a face to the next. -/
theorem finrank_body (hxy : x ≤ y) (hdim : (y.dim : ℕ) = x.dim + 1) :
    finrank ℝ (vectorSpan ℝ (body pos y)) = finrank ℝ (vectorSpan ℝ (body pos x)) + 1 := by
  have hfin : (pos '' y.darts).Finite := toFinite _
  have : FiniteDimensional ℝ (vectorSpan ℝ (body pos y)) := finiteDimensional hfin
  obtain ⟨d, hy⟩ := exists_le_cell y
  have hle : ∀ {a b : Face Q}, a ≤ y → b ≤ y → body pos a ⊆ body pos b → a ≤ b := fun ha hb hab =>
    ((H d).2 ⟨_, ha.trans hy⟩ ⟨_, hb.trans hy⟩).1 hab
  have hne : body pos x ≠ body pos y := fun h => by
    have : (y.dim : ℕ) ≤ x.dim := (hle le_rfl hxy h.ge).1
    omega
  have h1 := finrank_lt (isExposed_of_le H hxy) (body_nonempty x) hne
  by_contra hn
  obtain ⟨F₁, F₂, h₁, h₂, hF, hne₁, hne₂⟩ := exists_two_faces hfin (isExposed_of_le H hxy)
    (body_nonempty x) (by change _ < finrank ℝ (vectorSpan ℝ (body pos y)); omega)
  have key : ∀ F, IsExposed ℝ (body pos y) F → body pos x ⊆ F → F ≠ body pos x →
      F = body pos y := by
    intro F hF hxF hne
    obtain ⟨z, hz, rfl⟩ := exists_le_of_isExposed H hF ((body_nonempty x).mono hxF)
    have hxz := hle hxy hz hxF
    by_cases hdz : z.dim = y.dim
    · rw [eq_of_le_of_dim_eq hz hdz]
    · have h3 : (x.dim : ℕ) ≤ z.dim := hxz.1
      have h4 : (z.dim : ℕ) ≤ y.dim := hz.1
      have h5 : (z.dim : ℕ) ≠ y.dim := fun h => hdz (Fin.ext h)
      exact absurd (by rw [eq_of_le_of_dim_eq hxz (Fin.ext (by omega))]) hne
  rw [key F₁ h₁ (hF.ge.trans inter_subset_left) hne₁,
    key F₂ h₂ (hF.ge.trans inter_subset_right) hne₂, inter_self] at hF
  exact hne hF.symm

/-- The points of a polytope that are not inner points lie in the polytopes of smaller faces. -/
theorem exists_of_mem_intrinsicFrontier {p : E} (hp : p ∈ intrinsicFrontier ℝ (body pos y)) :
    ∃ x ≤ y, x ≠ y ∧ p ∈ body pos x := by
  have hfin : (pos '' y.darts).Finite := toFinite _
  have : FiniteDimensional ℝ (vectorSpan ℝ (body pos y)) := finiteDimensional hfin
  have hp' : p ∉ intrinsicInterior ℝ (body pos y) := by
    rw [← intrinsicClosure_sdiff_intrinsicInterior] at hp
    exact hp.2
  obtain ⟨F, hF, hpF, hne⟩ := exists_isExposed (C := body pos y) (convex_convexHull ℝ _)
    (intrinsicFrontier_subset (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed hp) hp'
  obtain ⟨x, hx, rfl⟩ := exists_le_of_isExposed H hF ⟨p, hpF⟩
  exact ⟨x, hx, fun h => hne (by rw [h]), hpF⟩

/-- An edge that meets the polytope of a face of its cell between its ends is on the boundary of the
face. -/
theorem face_one_le (hc : Q.cellSetoid d e)
    (h : (openEdge Q pos d ∩ body pos (face Q l e)).Nonempty) : face Q 1 d ≤ face Q l e := by
  obtain ⟨p, hp, hp'⟩ := h
  have h1 := face_le_cell (Q.cellSetoid.refl' d) 1
  have h2 := face_le_cell hc l
  have h3 := ((H d).1.2.2.1 _ ⟨⟨_, h1⟩, rfl⟩ _ ⟨⟨_, h2⟩, rfl⟩).1
  refine ((H d).2 ⟨_, h1⟩ ⟨_, h2⟩).1 ?_
  simp only [body_one] at h3 ⊢
  have hpm := And.intro (openSegment_subset_segment ℝ _ _ hp) hp'
  exact ((convex_convexHull ℝ _).segment_subset
    (h3.isExtreme.left_mem_of_mem_openSegment (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      hpm hp).2
    (h3.isExtreme.right_mem_of_mem_openSegment (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      hpm hp).2)

/-- A region spans a plane. -/
theorem finrank_region (d : Fin Q.size) : finrank ℝ (vectorSpan ℝ (facet Q pos d)) = 2 := by
  have h := finrank_body H (pos := pos) (face_mono (by decide : (1 : Fin 4) ≤ 2) (d := d)) rfl
  rwa [body_one, finrank_vectorSpan_segment (pos_flip_ne H d)] at h

/-- A cell spans a space of three dimensions. -/
theorem finrank_cell (d : Fin Q.size) : finrank ℝ (vectorSpan ℝ (cellBody Q pos d)) = 3 := by
  have h := finrank_body H (pos := pos) (face_mono (by decide : (2 : Fin 4) ≤ 3) (d := d)) rfl
  rwa [show body pos (face Q 2 d) = facet Q pos d from rfl, finrank_region H] at h

/-- The two regions at an edge differ, as an edge lies in two facets of a polytope. -/
theorem not_sameRegion_flip (d : Fin Q.size) : ¬ Q.SameRegion d (Q.flip d) := by
  intro hd
  have hfin : (pos '' {e | Q.cellSetoid d e}).Finite := toFinite _
  have hedge : face Q 1 d ≤ face Q 3 d := face_mono (by decide)
  obtain ⟨F₁, F₂, h₁, h₂, hF, hne₁, hne₂⟩ := exists_two_faces hfin (isExposed_of_le H hedge)
    (body_nonempty _) (by
      change _ < finrank ℝ (vectorSpan ℝ (cellBody Q pos d))
      rw [finrank_cell H, body_one, finrank_vectorSpan_segment (pos_flip_ne H d)]
      norm_num)
  have key : ∀ F, IsExposed ℝ (cellBody Q pos d) F → body pos (face Q 1 d) ⊆ F →
      F ≠ body pos (face Q 1 d) → facet Q pos d ⊆ F := by
    intro F hF hdF hne
    obtain ⟨z, hz, rfl⟩ := exists_le_of_isExposed H (y := face Q 3 d) hF
      ((body_nonempty _).mono hdF)
    obtain ⟨hdim, c, hdc, hcz⟩ := ((H d).2 ⟨_, hedge⟩ ⟨_, hz⟩).1 hdF
    have hdim' : (2 : Fin 4) ≤ z.dim := by
      by_contra hlt
      have h1 : (1 : Fin 4) = z.dim := by
        change (1 : Fin 4) ≤ z.dim at hdim
        omega
      exact hne (by rw [eq_of_le_of_dim_eq (x := face Q 1 d) ⟨hdim, c, hdc, hcz⟩ h1])
    have hreg : Q.SameRegion d c := by
      rcases sameCycle_flip_iff.1 hdc with rfl | rfl
      · exact .refl _ _
      · exact hd
    exact ((H d).2 ⟨face Q 2 d, face_mono (by decide)⟩ ⟨z, hz⟩).2 ⟨hdim', c, hreg, hcz⟩
  have hsub : facet Q pos d ⊆ body pos (face Q 1 d) := hF ▸ subset_inter
    (key F₁ h₁ (hF.ge.trans inter_subset_left) hne₁)
    (key F₂ h₂ (hF.ge.trans inter_subset_right) hne₂)
  exact absurd (((H d).2 ⟨face Q 2 d, face_mono (by decide)⟩ ⟨_, hedge⟩).1 hsub).1
    (by decide : ¬ (2 : Fin 4) ≤ 1)

end realised

/-- **Placed complexes and polyhedral realisations.**  The points `pos` place a patterned complex in
the sense of the proofs exactly when

* for every cell the convex hulls of the points of the darts of the cell and of its vertices, edges
  and regions form a polyhedral realisation,
* glued darts run between the same two points in opposite directions,
* two regions with a common inner point are equal or glued, and
* two cells with a common inner point are equal. -/
theorem isPlaced_iff : IsPlaced Q pos ↔
    (∀ d, IsPolyhedralRealization fun x : Iic (face Q 3 d) => body pos x.1) ∧
    (∀ d, Q.kind d = .glued → pos (Q.glue d) = pos (Q.flip d)) ∧
    (∀ d e, (intrinsicInterior ℝ (body pos (face Q 2 d)) ∩ body pos (face Q 2 e)).Nonempty →
      face Q 2 d = face Q 2 e ∨ Q.kind d = .glued ∧ face Q 2 (Q.glue d) = face Q 2 e) ∧
    ∀ d e, (intrinsicInterior ℝ (body pos (face Q 3 d)) ∩ body pos (face Q 3 e)).Nonempty →
      face Q 3 d = face Q 3 e := by
  simp only [face_eq_face]
  constructor
  · exact fun h => ⟨isPolyhedralRealization h, h.pos_glue, h.region_of_mem_inner,
      h.cell_of_mem_inner⟩
  · rintro ⟨H, h1, h2, h3⟩
    have hseg : ∀ d, segment ℝ (pos d) (pos (Q.flip d)) ⊆ facet Q pos d := fun d => by
      rw [← body_one]
      exact (isExposed_of_le H (face_mono (by decide : (1 : Fin 4) ≤ 2))).subset
    exact {
      pos_rot := fun d => by
        have : pos (Q.rot d) ∈ body pos (face Q 0 d) :=
          subset_convexHull ℝ _ ⟨Q.rot d, ⟨1, by simp⟩, rfl⟩
        rwa [body_zero_eq H] at this
      pos_glue := h1
      pos_flip_ne := pos_flip_ne H
      finrank_region := fun d => by rw [← vectorSpan_facet, finrank_region H]
      finrank_cell := fun d => by rw [← vectorSpan_cellBody, finrank_cell H]
      exists_support := fun d => (isExposed_iff_affine (body_nonempty (face Q 2 d))
        (facet_subset_cellBody (Q.cellSetoid.refl' d))).1
          (isExposed_of_le H (face_mono (by decide : (2 : Fin 4) ≤ 3)))
      exists_side := fun d => (isExposed_iff_affine ⟨_, left_mem_segment ℝ _ _⟩ (hseg d)).1 (by
        rw [← body_one]
        exact isExposed_of_le H (face_mono (by decide : (1 : Fin 4) ≤ 2)))
      frontier_cell := fun d p hp => by
        obtain ⟨x, hx, hne, hpx⟩ := exists_of_mem_intrinsicFrontier H (y := face Q 3 d) hp
        obtain ⟨c, hc, hxc⟩ := exists_le_face (k := 2) rfl hx hne
        exact mem_iUnion₂.2 ⟨c, hc, (isExposed_of_le H hxc).subset hpx⟩
      frontier_region := fun d p hp => by
        obtain ⟨x, hx, hne, hpx⟩ := exists_of_mem_intrinsicFrontier H (y := face Q 2 d) hp
        obtain ⟨c, hc, hxc⟩ := exists_le_face (k := 1) rfl hx hne
        refine mem_iUnion₂.2 ⟨c, hc, ?_⟩
        rw [← body_one]
        exact (isExposed_of_le H hxc).subset hpx
      eq_of_mem_openEdge := fun d e hde hne => by
        rw [← body_one] at hne
        obtain ⟨-, c, hdc, hec⟩ := face_one_le H (cellSetoid_of_sameRegion hde) hne
        have hflip := sameCycle_flip_iff.1 (hdc.trans hec.symm)
        exact (hflip.resolve_right fun h => not_sameRegion_flip H d (h ▸ hde)).symm
      region_of_mem_openEdge := fun d e hde hne => by
        obtain ⟨-, c, hdc, hec⟩ := face_one_le H (l := 2) hde hne
        rcases sameCycle_flip_iff.1 hdc with rfl | rfl
        · exact .inl hec.symm
        · exact .inr hec.symm
      not_sameRegion_flip := not_sameRegion_flip H
      region_of_mem_inner := h2
      cell_of_mem_inner := h3 }

/-- **The space of a placed complex** is the union of the polytopes of all faces, the underlying
space of the realisation.  This holds for all points `pos`. -/
theorem placedSpace_eq_iUnion (pos : Fin Q.size → E) :
    placedSpace Q pos = ⋃ x : Face Q, body pos x := by
  refine Subset.antisymm (iUnion_subset fun d => subset_iUnion (body pos) (face Q 3 d))
    (iUnion_subset fun x => ?_)
  obtain ⟨d, hd⟩ := exists_le_cell x
  exact (body_subset_cell hd).trans (subset_iUnion (cellBody Q pos) d)

/-- The polytopes of all faces of a placed complex, ordered by inclusion, form a polyhedral
realisation exactly when any two cells meet in a common face or not at all. -/
theorem isPolyhedralRealization_iff (h : IsPlaced Q pos) :
    IsPolyhedralRealization (fun c : range (body pos) => (c : Set E)) ↔
      ∀ d e, IsExposed ℝ (cellBody Q pos d) (cellBody Q pos d ∩ cellBody Q pos e) := by
  have hr : range (fun c : range (body pos) => (c : Set E)) = range (body pos) :=
    Subtype.range_coe
  rw [IsPolyhedralRealization, hr]
  constructor
  · exact fun H d e => (H.1.2.2.1 _ ⟨face Q 3 d, rfl⟩ _ ⟨face Q 3 e, rfl⟩).1
  · intro H
    have key : ∀ x y, IsExposed ℝ (body pos x) (body pos x ∩ body pos y) := by
      intro x y
      obtain ⟨d, hx⟩ := exists_le_cell x
      obtain ⟨e, hy⟩ := exists_le_cell y
      have h1 := isExposed_body h hx
      have h2 := isExposed_body h hy
      have hfin : (pos '' {f | Q.cellSetoid d f}).Finite := toFinite _
      have h3 : IsExposed ℝ (cellBody Q pos d)
          (body pos y ∩ (cellBody Q pos e ∩ cellBody Q pos d)) :=
        isExposed_trans hfin (H d e)
          ((h2.inter (H e d)).mono inter_subset_right fun p hp => hp.2.symm)
      have h4 : body pos x ∩ (body pos y ∩ (cellBody Q pos e ∩ cellBody Q pos d)) =
          body pos x ∩ body pos y :=
        Subset.antisymm (fun p hp => ⟨hp.1, hp.2.1⟩) fun p hp =>
          ⟨hp.1, hp.2, h2.subset hp.2, h1.subset hp.1⟩
      exact h4 ▸ (h1.inter h3).mono h1.subset inter_subset_left
    refine ⟨⟨?_, ?_, ?_, locallyFinite_of_finite _⟩, fun _ _ => Iff.rfl⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨(toFinite (pos '' x.darts)).toFinset, by simpa using darts_nonempty x, by simp [body]⟩
    · rintro _ ⟨x, rfl⟩ F hF hx
      obtain ⟨y, -, he⟩ := exists_le_of_isExposed (isPolyhedralRealization h) hx hF
      exact ⟨y, he⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      exact ⟨key x y, inter_comm (body pos x) _ ▸ key y x⟩

end Published2.Links.PlacedComplex
