/-
The faces of the cells of a patterned complex.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.Facets

/-!
# The faces of the cells of a patterned complex

The cells of a patterned complex are balls with a trivalent map on the boundary sphere.  This file
gives the partially ordered set of the vertices, edges, regions and cells, in which a face is below
another when it lies on its boundary.  It also shows that the vertices of one cell of a placed
complex are different points.

## Main definitions

* `Published2.Links.PlacedComplex.Face`: the faces of the cells.

## Main results

* `Published2.Links.PlacedComplex.sameCycle_rot_of_pos_eq`: different vertices of a placed cell are
  different points.
-/

open Module Set NormalSurfaces.Knottedness PatternedComplex LowDimensionalTopology.Tower

namespace Published2.Links.PlacedComplex

variable (Q : PatternedComplex)

/-- Two darts have the same tail, the same edge, the same region or the same cell. -/
def faceSetoid : Fin 4 → Setoid (Fin Q.size)
  | 0 => Equiv.Perm.SameCycle.setoid Q.rot
  | 1 => Equiv.Perm.SameCycle.setoid Q.flip
  | 2 => Equiv.Perm.SameCycle.setoid Q.next
  | 3 => Q.cellSetoid

/-- The vertices, edges and regions of the cells and the cells themselves, each given by its
dimension and its darts. -/
@[ext]
structure Face where
  /-- The dimension. -/
  dim : Fin 4
  /-- The darts. -/
  darts : Set (Fin Q.size)
  /-- The darts of a face are those that belong with one of them. -/
  exists_dart : ∃ d, darts = {e | faceSetoid Q dim d e}

/-- The face of a dart. -/
def face (k : Fin 4) (d : Fin Q.size) : Face Q :=
  ⟨k, {e | faceSetoid Q k d e}, d, rfl⟩

variable {Q} {d e : Fin Q.size} {k l : Fin 4}

/-- Three darts have the same tail. -/
theorem sameCycle_rot_iff : Q.rot.SameCycle d e ↔ e = d ∨ e = Q.rot d ∨ e = Q.rot (Q.rot d) := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    induction n with
    | zero => exact .inl rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih ⟨n, by simp⟩ with h | h | h <;> rw [h]
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
      · exact .inl (Q.rot_rot_rot d)
  · rintro (rfl | rfl | rfl)
    · exact .refl _ _
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp [sq]⟩

/-- Two darts belong to the same edge of a cell. -/
theorem sameCycle_flip_iff : Q.flip.SameCycle d e ↔ e = d ∨ e = Q.flip d := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    induction n with
    | zero => exact .inl rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih ⟨n, by simp⟩ with h | h <;> rw [h]
      · exact .inr rfl
      · exact .inl (Q.flip_flip d)
  · rintro (rfl | rfl)
    · exact .refl _ _
    · exact ⟨1, by simp⟩

/-- The darts of an edge or region belong to one cell. -/
theorem faceSetoid_le_cell (k : Fin 4) (h : faceSetoid Q k d e) : Q.cellSetoid d e := by
  match k with
  | 0 =>
    have hrot : ∀ x, Q.cellSetoid x (Q.rot x) := StateCircles.circleSetoid_apply_left _ _
    rcases sameCycle_rot_iff.1 h with rfl | rfl | rfl
    · exact Q.cellSetoid.refl' _
    · exact hrot _
    · exact Q.cellSetoid.trans' (hrot _) (hrot _)
  | 1 =>
    rcases sameCycle_flip_iff.1 h with rfl | rfl
    · exact Q.cellSetoid.refl' _
    · exact StateCircles.circleSetoid_apply_right _ _ _
  | 2 => exact cellSetoid_of_sameRegion h
  | 3 => exact h

/-- A face of a face is a face. -/
theorem exists_faceSetoid {k l m : Fin 4} (hkl : k ≤ l) (hlm : l ≤ m) (h : faceSetoid Q l d e) :
    ∃ x, faceSetoid Q k d x ∧ faceSetoid Q m e x := by
  rcases hkl.eq_or_lt with rfl | hkl
  · exact ⟨e, h, Setoid.refl' _ _⟩
  rcases hlm.eq_or_lt with rfl | hlm
  · exact ⟨d, Setoid.refl' _ _, Setoid.symm' _ h⟩
  by_cases hm : m = 3
  · subst hm
    exact ⟨d, Setoid.refl' _ _, Setoid.symm' _ (faceSetoid_le_cell l h)⟩
  obtain rfl : l = 1 := by omega
  obtain rfl : k = 0 := by omega
  obtain rfl : m = 2 := by omega
  rcases sameCycle_flip_iff.1 h with rfl | rfl
  · exact ⟨e, Setoid.refl' _ _, Setoid.refl' _ _⟩
  · exact ⟨Q.rot d, ⟨1, by simp⟩, ⟨1, by simp [Q.flip_flip]⟩⟩

/-- One face is on the boundary of another, or equal to it, when its dimension is not greater and
they have a dart in common. -/
instance : PartialOrder (Face Q) where
  le x y := x.dim ≤ y.dim ∧ (x.darts ∩ y.darts).Nonempty
  le_refl := by
    rintro ⟨k, _, d, rfl⟩
    exact ⟨le_rfl, d, Setoid.refl' _ _, Setoid.refl' _ _⟩
  le_trans := by
    rintro ⟨k, _, d, rfl⟩ ⟨l, _, e, rfl⟩ ⟨m, _, f, rfl⟩ ⟨hkl, a, hda, hea⟩ ⟨hlm, b, heb, hfb⟩
    obtain ⟨c, hac, hbc⟩ := exists_faceSetoid hkl hlm (Setoid.trans' _ (Setoid.symm' _ hea) heb)
    exact ⟨hkl.trans hlm, c, Setoid.trans' _ hda hac, Setoid.trans' _ hfb hbc⟩
  le_antisymm := by
    rintro ⟨k, _, d, rfl⟩ ⟨l, _, e, rfl⟩ ⟨hkl, a, hda, hea⟩ ⟨hlk, -⟩
    obtain rfl : k = l := le_antisymm hkl hlk
    have hde : faceSetoid Q k d e := Setoid.trans' _ hda (Setoid.symm' _ hea)
    exact Face.ext rfl (Set.ext fun x =>
      ⟨Setoid.trans' _ (Setoid.symm' _ hde), Setoid.trans' _ hde⟩)

/-- Two darts have the same face of a given dimension when they belong together. -/
theorem face_eq_face : face Q k d = face Q k e ↔ faceSetoid Q k d e := by
  constructor
  · intro h
    exact (congrArg Face.darts h).ge (Setoid.refl' _ e)
  · exact fun h => Face.ext rfl (Set.ext fun x =>
      ⟨Setoid.trans' _ (Setoid.symm' _ h), Setoid.trans' _ h⟩)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {pos : Fin Q.size → E}

/-- A region of a cell with both ends of an edge is one of the two regions at the edge. -/
theorem region_of_mem (h : IsPlaced Q pos) (hc : Q.cellSetoid d e) (h1 : pos d ∈ facet Q pos e)
    (h2 : pos (Q.flip d) ∈ facet Q pos e) : Q.SameRegion d e ∨ Q.SameRegion (Q.flip d) e := by
  have hmid : midpoint ℝ (pos d) (pos (Q.flip d)) ∈ openEdge Q pos d :=
    midpoint_mem_openSegment _ _
  exact h.region_of_mem_openEdge d e hc ⟨_, hmid, (convex_convexHull ℝ _).segment_subset h1 h2
    (openSegment_subset_segment ℝ _ _ hmid)⟩

/-- **The vertices of a placed cell are different points**: two darts of a cell whose tails have the
same point have the same tail. -/
theorem sameCycle_rot_of_pos_eq (h : IsPlaced Q pos) (hc : Q.cellSetoid d e) (hp : pos e = pos d) :
    Q.rot.SameCycle d e := by
  -- the three darts at the tail, whose regions are different
  let D : Fin 3 → Fin Q.size := ![d, Q.rot d, Q.rot (Q.rot d)]
  have hD : ∀ i, D (i + 1) = Q.rot (D i) := fun i => by
    fin_cases i <;> simp [D, Q.rot_rot_rot]
  have hD0 : ∀ i, Q.rot.SameCycle d (D i) := fun i => by
    fin_cases i
    · exact .refl _ _
    · exact ⟨1, by simp [D]⟩
    · exact ⟨2, by simp [D, sq]⟩
  have hpD : ∀ i, pos (D i) = pos d := fun i => by
    fin_cases i <;> simp [D, h.pos_rot]
  have hcD : ∀ i, Q.cellSetoid d (D i) := fun i => by
    have hrot : ∀ x, Q.cellSetoid x (Q.rot x) := StateCircles.circleSetoid_apply_left _ _
    fin_cases i
    · exact Q.cellSetoid.refl' _
    · exact hrot _
    · exact Q.cellSetoid.trans' (hrot _) (hrot _)
  have hreg : ∀ i, Q.SameRegion (Q.flip (D i)) (D (i + 1)) := fun i =>
    ⟨1, by simp [hD, Q.flip_flip]⟩
  have hne1 : ∀ i, ¬ Q.SameRegion (D i) (D (i + 1)) := fun i hi =>
    h.not_sameRegion_flip (D i) (hi.trans (hreg i).symm)
  have hsub : ∀ i x, Q.cellSetoid d x → pos d ∈ facet Q pos x → pos (Q.flip (D i)) ∈ facet Q pos x →
      Q.SameRegion (D i) x ∨ Q.SameRegion (D (i + 1)) x := fun i x hx h1 h2 =>
    (region_of_mem h (Q.cellSetoid.trans' (Q.cellSetoid.symm' (hcD i)) hx) (hpD i ▸ h1)
      h2).imp_right (hreg i).symm.trans
  -- a region as a half-space at the tail
  have hform : ∀ x, Q.cellSetoid d x → pos d ∈ facet Q pos x → ∃ φ : E →ₗ[ℝ] ℝ,
      ∀ y ∈ cellBody Q pos d, φ (y - pos d) ≤ 0 ∧ (φ (y - pos d) = 0 ↔ y ∈ facet Q pos x) := by
    intro x hx hpx
    obtain ⟨f, hf, hf0⟩ := h.exists_support x
    rw [← cellBody_congr hx] at hf hf0
    have h0 : f (pos d) = 0 := (hf0 _ (facet_subset_cellBody hx hpx)).2 hpx
    have hlin : ∀ y, (f : E →ᵃ[ℝ] ℝ).linear (y - pos d) = f y := fun y => by
      have := (f : E →ᵃ[ℝ] ℝ).linearMap_vsub y (pos d)
      simpa [h0] using this
    exact ⟨(f : E →ᵃ[ℝ] ℝ).linear, fun y hy => ⟨(hlin y).trans_le (hf y hy), by
      rw [hlin, hf0 y hy]⟩⟩
  have hflip : ∀ x, Q.cellSetoid d x → Q.cellSetoid d (Q.flip x) := fun x hx =>
    Q.cellSetoid.trans' hx (StateCircles.circleSetoid_apply_right _ _ _)
  have hbody : ∀ x, Q.cellSetoid d x → pos (Q.flip x) ∈ cellBody Q pos d := fun x hx =>
    subset_convexHull ℝ _ ⟨_, hflip x hx, rfl⟩
  have hpF : ∀ i, pos d ∈ facet Q pos (D i) := fun i =>
    hpD i ▸ pos_mem_facet (.refl _ _)
  have hhead : ∀ x, pos (Q.flip x) ∈ facet Q pos x := fun x =>
    h.pos_next x ▸ pos_mem_facet ⟨1, by simp⟩
  choose φ hφ using fun i => hform (D i) (hcD i) (hpF i)
  -- the directions of the three edges, a basis
  set a : Fin 3 → E := fun i => pos (Q.flip (D i)) - pos d
  have h1 : ∀ i, φ i (a i) = 0 := fun i => (hφ i _ (hbody _ (hcD i))).2.2 (hhead _)
  have h2 : ∀ i, φ (i + 1) (a i) = 0 := fun i =>
    (hφ (i + 1) _ (hbody _ (hcD i))).2.2 (pos_mem_facet (hreg i).symm)
  have h3 : ∀ i, φ (i + 2) (a i) < 0 := fun i =>
    (hφ (i + 2) _ (hbody _ (hcD i))).1.lt_of_ne fun h0 => by
      have he : i + 2 + 1 = i := by fin_cases i <;> rfl
      rcases hsub i _ (hcD _) (hpF _) ((hφ (i + 2) _ (hbody _ (hcD i))).2.1 h0) with h4 | h4
      · exact hne1 (i + 2) (he.symm ▸ h4.symm)
      · exact hne1 (i + 1) (by rwa [add_assoc])
  have hsum : ∀ (c : Fin 3 → ℝ) i, φ (i + 2) (∑ j, c j • a j) = c i * φ (i + 2) (a i) := by
    intro c i
    rw [map_sum, Finset.sum_eq_single i, map_smul, smul_eq_mul]
    · intro j _ hj
      have hfin : ∀ i j : Fin 3, j ≠ i → i + 2 = j ∨ i + 2 = j + 1 := by decide
      rcases hfin i j hj with h | h <;> rw [h, map_smul]
      · rw [h1, smul_zero]
      · rw [h2, smul_zero]
    · simp
  have hli : LinearIndependent ℝ a := by
    refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
    have := hsum c i
    rw [hc, map_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_right (h3 i).ne
  set V := vectorSpan ℝ (cellCorners Q pos d)
  have hmemV : ∀ x, Q.cellSetoid d x → pos x - pos d ∈ V := fun x hx =>
    vsub_mem_vectorSpan ℝ ⟨x, hx, rfl⟩ ⟨d, Q.cellSetoid.refl' d, rfl⟩
  have hV : Submodule.span ℝ (range a) = V := by
    have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by
      rw [h.finrank_cell]; norm_num)
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact hmemV _ (hflip _ (hcD i))
    · rw [finrank_span_eq_card hli, h.finrank_cell, Fintype.card_fin]
  -- the direction of the other edge
  obtain ⟨c, hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hV ▸ hmemV _ (hflip e hc))
  have hc0 : ∀ i, 0 ≤ c i := fun i => by
    have := (hφ (i + 2) _ (hbody e hc)).1
    rw [← hu, hsum] at this
    by_contra! hneg
    exact absurd this (mul_pos_of_neg_of_neg hneg (h3 i)).not_ge
  -- a region at the other edge contains the edges with a positive part in its direction
  have hS : ∀ x, Q.cellSetoid d x → pos d ∈ facet Q pos x → pos (Q.flip e) ∈ facet Q pos x →
      ∀ i, c i ≠ 0 → Q.SameRegion (D i) x ∨ Q.SameRegion (D (i + 1)) x := by
    intro x hx hpx hqx i hi
    obtain ⟨γ, hγ⟩ := hform x hx hpx
    have h0 := (hγ _ (hbody e hc)).2.2 hqx
    rw [← hu, map_sum] at h0
    have h4 := (Finset.sum_eq_zero_iff_of_nonpos fun j _ => by
      rw [map_smul]
      exact mul_nonpos_of_nonneg_of_nonpos (hc0 j) (hγ _ (hbody _ (hcD j))).1).1 h0 i
        (Finset.mem_univ i)
    rw [map_smul] at h4
    exact hsub i x hx hpx ((hγ _ (hbody _ (hcD i))).2.1 ((mul_eq_zero.1 h4).resolve_left hi))
  have hpe : pos d ∈ facet Q pos e := hp ▸ pos_mem_facet (.refl _ _)
  have hpe' : pos d ∈ facet Q pos (Q.flip e) := by
    rw [← hp, ← h.pos_rot e]
    exact pos_mem_facet ⟨1, by simp [Q.flip_flip]⟩
  have htwo : ∀ i, c i ≠ 0 → c (i + 1) ≠ 0 → False := by
    intro i hi hi'
    have hcommon : ∀ x, Q.cellSetoid d x → pos d ∈ facet Q pos x → pos (Q.flip e) ∈ facet Q pos x →
        Q.SameRegion (D (i + 1)) x := by
      intro x hx hpx hqx
      rcases hS x hx hpx hqx i hi with h4 | h4
      · rcases hS x hx hpx hqx (i + 1) hi' with h5 | h5
        · exact h5
        · have h6 := hne1 (i + 1 + 1)
          rw [show i + 1 + 1 + 1 = i by fin_cases i <;> rfl] at h6
          exact absurd (h5.trans h4.symm) h6
      · exact h4
    exact h.not_sameRegion_flip e ((hcommon e hc hpe (hhead e)).symm.trans
      (hcommon _ (hflip e hc) hpe' (pos_mem_facet (.refl _ _))))
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! hall
    rw [Finset.sum_eq_zero fun i _ => by rw [hall i, zero_smul], eq_comm, sub_eq_zero, ← hp] at hu
    exact h.pos_flip_ne e hu
  have hother : ∀ j, j ≠ i → c j = 0 := by
    intro j hj
    by_contra hcj
    have hfin : ∀ i j : Fin 3, j ≠ i → j = i + 1 ∨ i = j + 1 := by decide
    rcases hfin i j hj with rfl | rfl
    · exact htwo i hi hcj
    · exact htwo j hcj hi
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [hother j hj, zero_smul]) (by simp)] at hu
  -- the two edges have a point in common
  have hci : 0 < c i := (hc0 i).lt_of_ne' hi
  have hpt : pos d + (1 + c i)⁻¹ • (pos (Q.flip e) - pos d) ∈ openEdge Q pos e := by
    rw [openEdge, openSegment_eq_image', hp]
    exact ⟨_, ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩, rfl⟩
  have hpt' : pos d + (1 + c i)⁻¹ • (pos (Q.flip e) - pos d) ∈
      segment ℝ (pos (D i)) (pos (Q.flip (D i))) := by
    rw [segment_eq_image', hpD, ← hu, smul_smul]
    exact ⟨_, ⟨by positivity, by rw [inv_mul_le_one₀ (by linarith)]; linarith⟩, rfl⟩
  rcases h.region_of_mem_openEdge e (D i) (Q.cellSetoid.trans' (Q.cellSetoid.symm' hc) (hcD i))
    ⟨_, hpt, h.segment_subset_facet (.refl _ _) hpt'⟩ with h4 | h4
  · exact h.eq_of_mem_openEdge e (D i) h4 ⟨_, hpt, hpt'⟩ ▸ hD0 i
  · have he : Q.flip e = D i := h.eq_of_mem_openEdge _ _ h4 ⟨_, by
      rw [openEdge, Q.flip_flip, openSegment_symm]
      exact hpt, hpt'⟩
    exact absurd (by rw [he, hpD, hp]) (h.pos_flip_ne e)

end Published2.Links.PlacedComplex
