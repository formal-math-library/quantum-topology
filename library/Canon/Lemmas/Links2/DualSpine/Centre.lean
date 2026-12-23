/-
The dual spine near the centre of a tetrahedron is a cone over the edges of a tetrahedron.
-/
import Canon.Lemmas.Links2.DualSpine.Butterfly
import Canon.Lemmas.Topology.TetrahedralGluing.Interiors
import Canon.Topology.PiecewiseLinear.SpecialPolyhedron

/-!
# The centre of a tetrahedron in the dual spine

The affine map `Published2.DualSpine.centreMap` carries the cone over the edges of a regular
tetrahedron, the model of a vertex of a simple polyhedron, onto a neighbourhood of the centre in the
butterfly.  So the centres of the tetrahedra are vertices of the dual spine.
-/

noncomputable section

namespace Published2.DualSpine

open Finset SpineModel Topology

/-- The affine map from `ℝ³` to the barycentric coordinates of a tetrahedron that sends `0` to the
centre and the corners of a regular tetrahedron towards the centres of the faces. -/
def centreMap (y : Fin 3 → ℝ) (i : Fin 4) : ℝ :=
  1 / 4 - (∑ a, y a * tetrahedronCorner i a) / 24

/-- The linear map that inverts `Published2.DualSpine.centreMap`. -/
def centreMapInv (x : Fin 4 → ℝ) (a : Fin 3) : ℝ :=
  -6 * ∑ i, x i * tetrahedronCorner i a

/-- The corners of the regular tetrahedron have sum zero. -/
theorem sum_corners (a : Fin 3) : ∑ i, tetrahedronCorner i a = 0 := by
  fin_cases a <;> simp [tetrahedronCorner, Fin.sum_univ_four]

/-- The corners of the regular tetrahedron form a tight frame. -/
theorem sum_inner_corners (y : Fin 3 → ℝ) (a : Fin 3) :
    ∑ i, (∑ b, y b * tetrahedronCorner i b) * tetrahedronCorner i a = 4 * y a := by
  fin_cases a <;> simp [tetrahedronCorner, Fin.sum_univ_four, Fin.sum_univ_three] <;> ring

/-- The coordinates of the image have sum one. -/
theorem sum_centreMap (y : Fin 3 → ℝ) : ∑ i, centreMap y i = 1 := by
  simp [centreMap, tetrahedronCorner, Fin.sum_univ_four, Fin.sum_univ_three]
  ring

/-- The inverse of the map. -/
theorem centreMapInv_centreMap (y : Fin 3 → ℝ) : centreMapInv (centreMap y) = y := by
  ext a
  have h1 := sum_inner_corners y a
  have h2 := sum_corners a
  simp only [centreMapInv, centreMap, sub_mul, sum_sub_distrib, ← mul_sum, h2, div_mul_eq_mul_div,
    ← sum_div, h1]
  ring

/-- The map on the points of the tetrahedron. -/
theorem centreMap_centreMapInv {x : Fin 4 → ℝ} (hx : ∑ i, x i = 1) :
    centreMap (centreMapInv x) = x := by
  rw [Fin.sum_univ_four] at hx
  ext i
  fin_cases i <;>
    simp [centreMap, centreMapInv, tetrahedronCorner, Fin.sum_univ_four, Fin.sum_univ_three] <;>
    linarith

/-- The points of the cone over the edges of the regular tetrahedron. -/
theorem mem_vertexCone_iff (y : Fin 3 → ℝ) : y ∈ vertexCone ↔
    ∃ k l, k ≠ l ∧ ∃ s r : ℝ, 0 ≤ s ∧ 0 ≤ r ∧ s + r ≤ 1 ∧
      s • tetrahedronCorner k + r • tetrahedronCorner l = y := by
  simp only [vertexCone, Set.mem_iUnion, exists_prop, mem_convexHull_triple]
  refine exists_congr fun k => exists_congr fun l => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨p, q, r, hp, hq, hr, h1, rfl⟩
    exact ⟨q, r, hq, hr, by linarith, by simp⟩
  · rintro ⟨q, r, hq, hr, h1, rfl⟩
    exact ⟨1 - q - r, q, r, by linarith, hq, hr, by ring, by simp⟩

/-- A sum over the four vertices. -/
theorem sum_eq_of_distinct {M : Type*} [AddCommMonoid M] {i j k l : Fin 4} (hij : i ≠ j)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (f : Fin 4 → M) :
    ∑ a, f a = f i + (f j + (f k + f l)) := by
  have hu : (univ : Finset (Fin 4)) = {i, j, k, l} := by
    refine (eq_of_subset_of_card_le (subset_univ _) ?_).symm
    rw [card_insert_of_notMem (by simp [hij, hik, hil]), card_insert_of_notMem (by simp [hjk, hjl]),
      card_pair hkl]
    rfl
  rw [hu, sum_insert (by simp [hij, hik, hil]), sum_insert (by simp [hjk, hjl]), sum_pair hkl]

/-- The cone over the edges of the regular tetrahedron goes onto the part of the butterfly with
coordinates at most `7/24`. -/
theorem mem_vertexCone_iff_centreMap (y : Fin 3 → ℝ) : y ∈ vertexCone ↔
    (∃ i j, i ≠ j ∧ centreMap y i = centreMap y j ∧ ∀ k, centreMap y k ≤ centreMap y i) ∧
      ∀ i, centreMap y i ≤ 7 / 24 := by
  rw [mem_vertexCone_iff]
  constructor
  · rintro ⟨k, l, hkl, s, r, hs, hr, h1, rfl⟩
    obtain ⟨i, j, hij, hik, hil, hjk, hjl⟩ : ∃ i j, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l := by
      clear h1 hs hr
      decide +revert
    have key (a : Fin 4) : centreMap (s • tetrahedronCorner k + r • tetrahedronCorner l) a =
        1 / 4 - (s * (if a = k then 3 else -1) + r * (if a = l then 3 else -1)) / 24 := by
      have h (b : Fin 4) : ∑ c, tetrahedronCorner b c * tetrahedronCorner a c =
          if a = b then 3 else -1 := by
        fin_cases a <;> fin_cases b <;>
          simp [tetrahedronCorner, Fin.sum_univ_three] <;> norm_num
      simp only [centreMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        sum_add_distrib, ← mul_sum, h]
    simp only [key]
    refine ⟨⟨i, j, hij, ?_, fun a => ?_⟩, fun a => ?_⟩
    · simp [hik, hil, hjk, hjl]
    · simp only [hik, hil, if_false]
      split_ifs <;> linarith
    · split_ifs <;> linarith
  · rintro ⟨⟨i, j, hij, he, hmax⟩, hle⟩
    obtain ⟨k, l, hik, hil, hjk, hjl, hkl⟩ :
        ∃ k l, i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
      clear he hmax hle
      decide +revert
    have hk := hmax k
    have hl := hmax l
    have hi := hle i
    have h1 := sum_centreMap y
    rw [sum_eq_of_distinct hij hik hil hjk hjl hkl] at h1
    refine ⟨k, l, hkl, 6 * (centreMap y i - centreMap y k), 6 * (centreMap y i - centreMap y l),
      by linarith, by linarith, by linarith, ?_⟩
    ext a
    have h2 := congrFun (centreMapInv_centreMap y) a
    have h3 := sum_corners a
    rw [centreMapInv, sum_eq_of_distinct hij hik hil hjk hjl hkl] at h2
    rw [sum_eq_of_distinct hij hik hil hjk hjl hkl] at h3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← h2, ← he]
    linear_combination 6 * centreMap y i * h3

variable {τ : Type*} (g : TetrahedralGluing τ)

/-- The condition on the largest coordinate is kept by a relabelling of the vertices. -/
theorem exists_max_iff_of_perm {x y : Fin 4 → ℝ} (σ : Equiv.Perm (Fin 4))
    (h : ∀ c, y (σ c) = x c) :
    (∃ i j, i ≠ j ∧ x i = x j ∧ ∀ k, x k ≤ x i) ↔
      ∃ i j, i ≠ j ∧ y i = y j ∧ ∀ k, y k ≤ y i := by
  constructor
  · rintro ⟨i, j, hij, he, hmax⟩
    refine ⟨σ i, σ j, σ.injective.ne hij, by rw [h, h, he], fun k => ?_⟩
    obtain ⟨k, rfl⟩ := σ.surjective k
    rw [h, h]
    exact hmax k
  · rintro ⟨i, j, hij, he, hmax⟩
    obtain ⟨i, rfl⟩ := σ.surjective i
    obtain ⟨j, rfl⟩ := σ.surjective j
    exact ⟨i, j, fun h => hij (h ▸ rfl), by rw [← h, ← h, he], fun k => by
      rw [← h, ← h]
      exact hmax _⟩

/-- Points with coordinates at most `7/24` lie inside the tetrahedron. -/
theorem pos_of_le {x : stdSimplex ℝ (Fin 4)} (hx : ∀ i, x i ≤ 7 / 24) (i : Fin 4) : 0 < x i := by
  have h := x.2.2
  obtain ⟨j, k, l, hij, hik, hil, hjk, hjl, hkl⟩ :
      ∃ j k l, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
    clear hx h
    decide +revert
  rw [sum_eq_of_distinct hij hik hil hjk hjl hkl] at h
  have hj := hx j
  have hk := hx k
  have hl := hx l
  change (x.1 i) + (x.1 j + (x.1 k + x.1 l)) = 1 at h
  change 0 < x.1 i
  change x.1 j ≤ _ at hj
  change x.1 k ≤ _ at hk
  change x.1 l ≤ _ at hl
  linarith

/-- The preimage in the tetrahedra of a set of points inside one tetrahedron. -/
theorem preimage_image_mk (t : τ) {S : Set (stdSimplex ℝ (Fin 4))} (hS : ∀ x ∈ S, ∀ i, 0 < x i) :
    Quot.mk g.Glued ⁻¹' ((fun x => Quot.mk g.Glued ⟨t, x⟩) '' S) =
      Sigma.mk (β := fun _ : τ => stdSimplex ℝ (Fin 4)) t '' S := by
  ext p
  constructor
  · rintro ⟨x, hx, he⟩
    exact ⟨x, hx, TetrahedralGluing.eq_of_mk_eq_of_interior (fun i => (hS x hx i).ne') he⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- A closed set of points inside one tetrahedron is closed in the space of the gluing. -/
theorem isClosed_image_mk (t : τ) {S : Set (stdSimplex ℝ (Fin 4))} (hc : IsClosed S)
    (hS : ∀ x ∈ S, ∀ i, 0 < x i) : IsClosed ((fun x => Quot.mk g.Glued ⟨t, x⟩) '' S) := by
  rw [← isQuotientMap_quot_mk.isClosed_preimage, preimage_image_mk g t hS]
  exact isClosedMap_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4)) (i := t) S hc

/-- An open set of points inside one tetrahedron is open in the space of the gluing. -/
theorem isOpen_image_mk (t : τ) {S : Set (stdSimplex ℝ (Fin 4))} (ho : IsOpen S)
    (hS : ∀ x ∈ S, ∀ i, 0 < x i) : IsOpen ((fun x => Quot.mk g.Glued ⟨t, x⟩) '' S) := by
  rw [← isQuotientMap_quot_mk.isOpen_preimage, preimage_image_mk g t hS]
  exact isOpenMap_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4)) (i := t) S ho

/-- The points of the dual spine in terms of barycentric coordinates. -/
theorem mk_mem_dualSpine_iff (t : τ) (x : stdSimplex ℝ (Fin 4)) :
    Quot.mk g.Glued ⟨t, x⟩ ∈ dualSpine g ↔ ∃ i j, i ≠ j ∧ x i = x j ∧ ∀ k, x k ≤ x i := by
  let P : g.space → Prop := Quot.lift
    (fun p => ∃ i j, i ≠ j ∧ p.2 i = p.2 j ∧ ∀ k, p.2 k ≤ p.2 i)
    fun p q ⟨a, _, _, h⟩ => propext (exists_max_iff_of_perm _ h)
  constructor
  · rintro ⟨y, hy, he⟩
    have h : P (Quot.mk _ y) := ((mem_butterfly_single_iff _).1 hy).2
    rw [he] at h
    exact h
  · intro h
    exact ⟨⟨t, x⟩, (mem_butterfly_single_iff _).2 ⟨x.2, h⟩, rfl⟩

/-- The point of the tetrahedron with coordinates `centreMap y`. -/
def centrePoint (y : vertexCone) : stdSimplex ℝ (Fin 4) :=
  ⟨centreMap y, fun i => by
    have h := ((mem_vertexCone_iff_centreMap y).1 y.2).2
    have h1 := sum_centreMap (y : Fin 3 → ℝ)
    obtain ⟨j, k, l, hij, hik, hil, hjk, hjl, hkl⟩ :
        ∃ j k l, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
      clear h h1
      decide +revert
    rw [sum_eq_of_distinct hij hik hil hjk hjl hkl] at h1
    linarith [h j, h k, h l], sum_centreMap _⟩

/-- The coordinates of this point depend continuously on `y`. -/
theorem continuous_centrePoint : Continuous centrePoint :=
  Continuous.subtype_mk (continuous_pi fun _ => continuous_const.sub
    ((continuous_finsetSum _ fun a _ => ((continuous_apply a).comp continuous_subtype_val).mul
      continuous_const).div_const _)) _

/-- Different points have different images. -/
theorem injective_centrePoint : Function.Injective centrePoint := fun y z h => by
  have h1 : centreMap y = centreMap z := congrArg Subtype.val h
  have h2 := congrArg centreMapInv h1
  rw [centreMapInv_centreMap, centreMapInv_centreMap] at h2
  exact Subtype.ext h2

/-- The image is the part of the butterfly with coordinates at most `7/24`. -/
theorem range_centrePoint : Set.range centrePoint =
    {x | (∃ i j, i ≠ j ∧ x i = x j ∧ ∀ k, x k ≤ x i) ∧ ∀ i, x i ≤ 7 / 24} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (mem_vertexCone_iff_centreMap y).1 y.2
  · intro hx
    have h1 : centreMap (centreMapInv x) = x := centreMap_centreMapInv x.2.2
    have h2 : centreMapInv x ∈ vertexCone := by
      rw [mem_vertexCone_iff_centreMap, h1]
      exact hx
    exact ⟨⟨_, h2⟩, Subtype.ext h1⟩

/-- The model of a vertex is compact. -/
theorem isCompact_vertexCone : IsCompact vertexCone :=
  isCompact_iUnion fun _ => isCompact_iUnion fun _ => isCompact_iUnion fun _ =>
    (Set.toFinite _).isCompact_convexHull ℝ

/-- The centre of a tetrahedron lies on the dual spine. -/
theorem centre_mem (t : τ) : Quot.mk g.Glued ⟨t, stdSimplex.barycenter⟩ ∈ dualSpine g :=
  (mk_mem_dualSpine_iff g t _).2 ⟨0, 1, by decide, rfl, fun _ => le_rfl⟩

/-- The centre of a tetrahedron is a vertex of the dual spine. -/
theorem isSpinePointOfKind_centre (t : τ) :
    IsSpinePointOfKind (dualSpine g) vertexCone ⟨_, centre_mem g t⟩ := by
  have hle (y : vertexCone) (i : Fin 4) : centrePoint y i ≤ 7 / 24 :=
    ((range_centrePoint ▸ Set.mem_range_self y :) :
      centrePoint y ∈ {x : stdSimplex ℝ (Fin 4) | _ ∧ _}).2 i
  have hmem (y : vertexCone) : Quot.mk g.Glued ⟨t, centrePoint y⟩ ∈ dualSpine g :=
    (mk_mem_dualSpine_iff g t _).2 ((mem_vertexCone_iff_centreMap y).1 y.2).1
  let f : vertexCone → dualSpine g := fun y => ⟨_, hmem y⟩
  have hf : IsClosedEmbedding f := by
    have : CompactSpace vertexCone := isCompact_iff_compactSpace.1 isCompact_vertexCone
    refine .of_continuous_injective_isClosedMap ?_ ?_ ?_
    · exact Continuous.subtype_mk (continuous_quot_mk.comp
        ((continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4))).comp
          continuous_centrePoint)) _
    · intro y z h
      have h1 := TetrahedralGluing.eq_of_mk_eq_of_interior
        (fun i => (pos_of_le (hle y) i).ne') (congrArg Subtype.val h)
      exact injective_centrePoint (eq_of_heq (Sigma.mk.inj_iff.1 h1).2)
    · intro C hC
      have h1 := isClosed_image_mk g t (continuous_centrePoint.isClosedMap C hC) (by
        rintro _ ⟨y, -, rfl⟩
        exact pos_of_le (hle y))
      convert h1.preimage continuous_subtype_val
      ext p
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
        exact ⟨y, hy, Subtype.ext he⟩
  have h0 : (0 : Fin 3 → ℝ) ∈ vertexCone :=
    (mem_vertexCone_iff 0).2 ⟨0, 1, by decide, 0, 0, le_rfl, le_rfl, by norm_num, by simp⟩
  have h1 : f ⟨0, h0⟩ = ⟨_, centre_mem g t⟩ := by
    refine Subtype.ext (congrArg (fun x => Quot.mk g.Glued ⟨t, x⟩)
      (Subtype.ext (funext fun i => ?_)))
    simp [centrePoint, centreMap, stdSimplex.barycenter]
  refine ⟨Set.range f, ?_, hf.isClosed_range, hf.isEmbedding.toHomeomorph.symm, ⟨_, h1⟩, ?_⟩
  · have ho : IsOpen {x : stdSimplex ℝ (Fin 4) | ∀ i, x i < 7 / 24} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt ((continuous_apply i).comp continuous_subtype_val) continuous_const
    have h2 := (isOpen_image_mk g t ho fun x hx => pos_of_le fun i => (hx i).le).preimage
      (continuous_subtype_val (p := (· ∈ dualSpine g)))
    refine Filter.mem_of_superset (h2.mem_nhds ?_) ?_
    · refine ⟨_, fun i => ?_, rfl⟩
      change (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)).val i < 7 / 24
      rw [stdSimplex.barycenter_apply, Fintype.card_fin]
      norm_num
    · rintro ⟨_, hp⟩ ⟨x, hx, rfl⟩
      obtain ⟨y, rfl⟩ : x ∈ Set.range centrePoint := by
        rw [range_centrePoint]
        exact ⟨(mk_mem_dualSpine_iff g t x).1 hp, fun i => (hx i).le⟩
      exact ⟨y, rfl⟩
  · have h2 : (⟨⟨_, centre_mem g t⟩, ⟨_, h1⟩⟩ : Set.range f) =
        hf.isEmbedding.toHomeomorph ⟨0, h0⟩ := Subtype.ext h1.symm
    rw [h2, Homeomorph.symm_apply_apply]

end Published2.DualSpine
