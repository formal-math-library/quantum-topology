/-
The standard simplex, triangulated by its faces.
-/
import Canon.Lemmas.Links2.NormalPosition.Characteristic
import Canon.Lemmas.Topology.PiecewiseLinear.StandardSimplex
import Canon.Published2.SimplicialSkeleton

/-!
# The standard simplex, triangulated by its faces

The standard simplex is triangulated by its faces.  The map of a simplex of this triangulation is
the map of standard simplices that belongs to an injection of the vertices.
-/

open Set Topology Geometry Geometry.SimplicialComplex

namespace Published2.NormalPosition

variable {m n : ℕ}

/-- The vertices of the standard simplex. -/
def corner (n : ℕ) : Fin (n + 1) ↪ (Fin (n + 1) → ℝ) :=
  ⟨fun i => Pi.single i 1, fun i j h => by
    by_contra hij
    simpa [hij] using congrFun h i⟩

/-- The vertices of the standard simplex. -/
theorem map_corner (n : ℕ) : Finset.univ.map (corner n) = StandardSimplex.verts n :=
  Finset.map_eq_image _ _

/-- The vertices of the standard simplex span a simplex. -/
theorem map_corner_mem (n : ℕ) : Finset.univ.map (corner n) ∈ (StandardSimplex.complex n).faces :=
  (StandardSimplex.mem_faces n _).2 ⟨(map_corner n).subset, Finset.univ_nonempty.map.ne_empty⟩

/-- A point of the standard simplex is the combination of the vertices with its coordinates. -/
theorem sum_smul_corner (x : Fin (n + 1) → ℝ) : ∑ i, x i • corner n i = x := by
  ext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · change x j * (Pi.single j 1 : Fin (n + 1) → ℝ) j = x j
    rw [Pi.single_eq_same, mul_one]
  · intro i _ hij
    change x i * (Pi.single i 1 : Fin (n + 1) → ℝ) j = 0
    rw [Pi.single_eq_of_ne hij.symm, mul_zero]
  · exact fun h => (h (Finset.mem_univ j)).elim

/-- The standard simplex, triangulated by its faces. -/
noncomputable def standard (n : ℕ) :
    SpaceTriangulation (stdSimplex ℝ (Fin (n + 1))) (Fin (n + 1) → ℝ) where
  complex := StandardSimplex.complex n
  homeo := ((isEmbedding_simplexMap (T := ⟨StandardSimplex.complex n, Homeomorph.refl _⟩)
    (map_corner_mem n)).toHomeomorphOfSurjective fun p => by
      obtain ⟨s, hs, hp⟩ := mem_space_iff.1 p.2
      exact (mem_range_simplexMap (map_corner_mem n)).2 (convexHull_mono (Finset.coe_subset.2
        (((StandardSimplex.mem_faces n s).1 hs).1.trans (map_corner n).ge)) hp)).symm

/-- The point of the complex under a point of the standard simplex. -/
theorem symm_standard (x : stdSimplex ℝ (Fin (n + 1))) : ((standard n).homeo.symm x).1 = x.1 :=
  sum_smul_corner x.1

/-- The standard simplex is mapped by the identity onto itself. -/
theorem simplexMap_standard (x : stdSimplex ℝ (Fin (n + 1))) :
    simplexMap (standard n) (map_corner_mem n) x = x :=
  (standard n).homeo.symm.injective (Subtype.ext
    ((symm_simplexMap (T := standard n) (map_corner_mem n) x).trans rfl))

/-- The simplices of the standard simplex are its faces. -/
theorem exists_simplexMap_standard_eq {v : Fin (m + 1) ↪ (Fin (n + 1) → ℝ)}
    (hv : Finset.univ.map v ∈ (standard n).complex.faces) :
    ∃ f : Fin (m + 1) ↪ Fin (n + 1), simplexMap (standard n) hv = stdSimplex.map f := by
  obtain ⟨f, rfl⟩ := exists_simplexMap_eq_comp (T := standard n) (map_corner_mem n) hv
    (x := stdSimplex.barycenter) (fun _ => inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
    ⟨_, simplexMap_standard _⟩
  exact ⟨f, by
    rw [← simplexMap_comp_map (T := standard n) (map_corner_mem n) f]
    exact funext fun x => simplexMap_standard _⟩

/-- The vertices at which a point has nonzero coordinates belong to each face with this point. -/
theorem corner_mem {s : Finset (Fin (n + 1) → ℝ)} (hs : s ∈ (standard n).complex.faces)
    {x : stdSimplex ℝ (Fin (n + 1))} (hx : ((standard n).homeo.symm x).1 ∈ convexHull ℝ (s : Set _))
    {i : Fin (n + 1)} (hi : x i ≠ 0) : corner n i ∈ s := by
  rw [symm_standard] at hx
  by_contra his
  refine hi (convexHull_min (t := {y : Fin (n + 1) → ℝ | y i = 0}) (fun u hu => ?_) ?_ hx)
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (((StandardSimplex.mem_faces n s).1 hs).1 hu)
    refine Pi.single_eq_of_ne (fun hij => his ?_) 1
    subst hij
    exact hu
  · exact convex_hyperplane (LinearMap.proj (R := ℝ) i).isLinear 0

/-- A point of the standard simplex lies on a face of dimension `k` exactly if at most `k + 1` of
its coordinates are not zero. -/
theorem mem_skeleton_standard (x : stdSimplex ℝ (Fin (n + 1))) (k : ℕ) :
    ((standard n).homeo.symm x).1 ∈ SimplicialSkeleton.skeleton (standard n).complex k ↔
      (Finset.univ.filter fun i => x i ≠ 0).card ≤ k + 1 := by
  constructor
  · rintro ⟨s, hs, hk, hx⟩
    exact (Finset.card_le_card_of_injOn (corner n) (fun i hi => corner_mem hs hx
      (Finset.mem_filter.1 hi).2) (corner n).injective.injOn).trans hk
  · intro h
    let I := Finset.univ.filter fun i => x i ≠ 0
    have hI : ∀ i ∉ I, x i = 0 := fun i hi => by
      by_contra h0
      exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h0⟩)
    have hsum : ∑ i ∈ I, x i = 1 := by
      rw [← stdSimplex.sum_eq_one x]
      exact Finset.sum_subset (Finset.subset_univ I) fun i _ => hI i
    refine ⟨I.map (corner n), (StandardSimplex.mem_faces n _).2
      ⟨(Finset.map_subset_map.2 (Finset.subset_univ I)).trans (map_corner n).subset, ?_⟩,
      by rwa [Finset.card_map], ?_⟩
    · refine fun h0 => zero_ne_one (α := ℝ) ?_
      rw [← hsum, Finset.map_eq_empty.1 h0, Finset.sum_empty]
    · have hx : ∑ i ∈ I, x i • corner n i = ∑ i, x i • corner n i :=
        Finset.sum_subset (Finset.subset_univ I) fun i _ hi => by rw [hI i hi, zero_smul]
      rw [symm_standard, show x.1 = ∑ i ∈ I, x i • corner n i from
        (hx.trans (sum_smul_corner x.1)).symm]
      exact (convex_convexHull ℝ _).sum_mem (fun i _ => stdSimplex.zero_le x i) hsum fun i hi =>
        subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_map_of_mem _ hi))

end Published2.NormalPosition
