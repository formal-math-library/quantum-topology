/-
Sets of faces of triangles in space.
-/
import Canon.Lemmas.FloerLinks.TraceCones
import Canon.Lemmas.HandleCalculus.Euler.Gluing
import Canon.Lemmas.SimplicialComplex.EulerCharacteristicSpace
import Mathlib.Analysis.Convex.Combination

/-!
# Sets of faces of triangles in space

Faces of triangles in space that meet in common faces meet in common faces.  So a finite set of
them closed under taking faces is a complex, whose Euler characteristic is the alternating count,
and the points of two such sets have in common the points of the common faces.

## Main definitions

* `FloerLinks.Trace.trianglesFaces`: the faces of some of the triangles.

## Main results

* `FloerLinks.Trace.IsSpatial.face_inter`: two faces meet in their common face.
* `FloerLinks.Trace.IsSpatial.hasFiniteEuler_faces`: the alternating count.
-/

open GlFoam Set AlgebraicTopology HandleCalculus

noncomputable section

namespace FloerLinks.Trace

variable {T : ℕ} (V : Fin T → Fin 3 → Space)

open Classical in
/-- The faces of the triangles in `A`. -/
def trianglesFaces (A : Finset (Fin T)) : Finset (Finset Space) :=
  A.biUnion fun t => (Finset.univ.image (V t)).powerset.filter Finset.Nonempty

variable {V}

/-- The faces of the triangles in `A` are their nonempty sets of vertices. -/
theorem mem_trianglesFaces {A : Finset (Fin T)} {s : Finset Space} :
    s ∈ trianglesFaces V A ↔ s.Nonempty ∧ ∃ t ∈ A, (s : Set Space) ⊆ range (V t) := by
  classical
  simp only [trianglesFaces, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset,
    ← Finset.coe_subset, Finset.coe_image, Finset.coe_univ, image_univ]
  exact ⟨fun ⟨t, ht, h, hne⟩ => ⟨hne, t, ht, h⟩, fun ⟨hne, t, ht, h⟩ => ⟨t, ht, h, hne⟩⟩

/-- The points of the faces of some triangles are those of these triangles. -/
theorem iUnion_trianglesFaces (A : Finset (Fin T)) :
    ⋃ s ∈ trianglesFaces V A, convexHull ℝ (s : Set Space) =
      ⋃ t ∈ A, convexHull ℝ (range (V t)) := by
  classical
  refine Subset.antisymm (iUnion₂_subset fun s hs => ?_) (iUnion₂_subset fun t ht => ?_)
  · obtain ⟨-, t, ht, h⟩ := mem_trianglesFaces.1 hs
    exact subset_iUnion₂_of_subset t ht (convexHull_mono h)
  · refine subset_iUnion₂_of_subset (Finset.univ.image (V t))
      (mem_trianglesFaces.2 ⟨⟨V t 0, Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩⟩, t, ht,
        by simp⟩) ?_
    simp

namespace IsSpatial

variable (h : IsSpatial V)
include h

/-- The vertices of a face are affinely independent. -/
theorem face_indep {s : Set Space} {t : Fin T} (hs : s ⊆ range (V t)) :
    AffineIndependent ℝ ((↑) : s → Space) :=
  (h.indep t).range.mono hs

/-- Two faces meet in their common face. -/
theorem face_inter {s u : Finset Space} {t t' : Fin T} (hs : (s : Set Space) ⊆ range (V t))
    (hu : (u : Set Space) ⊆ range (V t')) :
    convexHull ℝ (s : Set Space) ∩ convexHull ℝ (u : Set Space) ⊆
      convexHull ℝ ((s : Set Space) ∩ u) := by
  classical
  rintro x ⟨hxs, hxu⟩
  have hx : x ∈ convexHull ℝ (range (V t) ∩ range (V t')) :=
    h.inter t t' ⟨convexHull_mono hs hxs, convexHull_mono hu hxu⟩
  let R := Finset.univ.image (V t)
  let R' := Finset.univ.image (V t')
  have hR : (R : Set Space) = range (V t) := by simp [R]
  have hR' : (R' : Set Space) = range (V t') := by simp [R']
  have h1 : x ∈ convexHull ℝ ((s ∩ (R ∩ R') : Finset Space) : Set Space) := by
    have key := (h.face_indep (s := (R : Set Space)) hR.subset).convexHull_inter (t₁ := s)
      (t₂ := R ∩ R') (by rw [← Finset.coe_subset, hR]; exact hs) Finset.inter_subset_left
    rw [Finset.coe_inter, key]
    exact ⟨hxs, by rwa [Finset.coe_inter, hR, hR']⟩
  have key := (h.face_indep (s := (R' : Set Space)) hR'.subset).convexHull_inter
    (t₁ := s ∩ (R ∩ R')) (t₂ := u) (Finset.inter_subset_right.trans Finset.inter_subset_right)
    (by rw [← Finset.coe_subset, hR']; exact hu)
  refine convexHull_mono ?_ (key.symm.subset ⟨h1, hxu⟩)
  simp only [Finset.coe_inter]
  exact inter_subset_inter_left _ inter_subset_left

/-- The points common to two sets of faces closed under faces are those of the common faces. -/
theorem iUnion_faces_inter {A B : Finset (Fin T)} :
    (⋃ s ∈ trianglesFaces V A, convexHull ℝ (s : Set Space)) ∩
        (⋃ s ∈ trianglesFaces V B, convexHull ℝ (s : Set Space)) =
      ⋃ s ∈ trianglesFaces V A ∩ trianglesFaces V B, convexHull ℝ (s : Set Space) := by
  classical
  refine Subset.antisymm ?_ (iUnion₂_subset fun s hs => subset_inter
    (subset_iUnion₂_of_subset s (Finset.mem_inter.1 hs).1 subset_rfl)
    (subset_iUnion₂_of_subset s (Finset.mem_inter.1 hs).2 subset_rfl))
  rintro x ⟨hA, hB⟩
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hA
  obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 hB
  obtain ⟨-, t, ht, hst⟩ := mem_trianglesFaces.1 hs
  obtain ⟨-, t', ht', hut⟩ := mem_trianglesFaces.1 hu
  have hx := h.face_inter hst hut ⟨hxs, hxu⟩
  have hne : (s ∩ u).Nonempty := by
    simpa [← Finset.coe_inter] using convexHull_nonempty_iff.1 ⟨x, hx⟩
  refine mem_iUnion₂.2 ⟨s ∩ u, Finset.mem_inter.2 ⟨?_, ?_⟩, by rwa [Finset.coe_inter]⟩
  · exact mem_trianglesFaces.2 ⟨hne, t, ht, by
      rw [Finset.coe_inter]; exact inter_subset_left.trans hst⟩
  · exact mem_trianglesFaces.2 ⟨hne, t', ht', by
      rw [Finset.coe_inter]; exact inter_subset_right.trans hut⟩

/-- **The Euler characteristic of a set of faces** closed under faces is the alternating count. -/
theorem hasFiniteEuler_faces {A : Finset (Finset Space)}
    (hA : ∀ s ∈ A, s.Nonempty ∧ (∀ u ⊆ s, u.Nonempty → u ∈ A) ∧
      ∃ t, (s : Set Space) ⊆ range (V t)) :
    HasFiniteEuler ↥(⋃ s ∈ A, convexHull ℝ (s : Set Space))
      (∑ s ∈ A, (-1 : ℤ) ^ (s.card + 1)) := by
  let K : Geometry.SimplicialComplex ℝ Space :=
    { faces := (A : Set (Finset Space))
      isRelLowerSet_faces := fun {_} hs =>
        ⟨(hA _ hs).1, fun u hu hne => (hA _ hs).2.1 u hu hne⟩
      indep := fun hs => by
        obtain ⟨t, ht⟩ := (hA _ hs).2.2
        exact h.face_indep ht
      inter_subset_convexHull := fun hs hu => by
        obtain ⟨t, ht⟩ := (hA _ hs).2.2
        obtain ⟨t', ht'⟩ := (hA _ hu).2.2
        exact h.face_inter ht ht' }
  obtain ⟨N, hN, he⟩ :=
    K.exists_isHomologyFinite_and_eulerCharacteristic_space A.finite_toSet
  have hsp : K.space = ⋃ s ∈ A, convexHull ℝ (s : Set Space) := rfl
  rw [← hsp]
  exact ⟨N, hN, he.trans (Finset.sum_congr (Finset.finite_toSet_toFinset _) fun _ _ => rfl)⟩

/-- The Euler characteristic of the faces of some of the triangles. -/
theorem hasFiniteEuler_trianglesFaces (A : Finset (Fin T)) :
    HasFiniteEuler ↥(⋃ t ∈ A, convexHull ℝ (range (V t)))
      (∑ s ∈ trianglesFaces V A, (-1 : ℤ) ^ (s.card + 1)) := by
  rw [← iUnion_trianglesFaces]
  refine h.hasFiniteEuler_faces fun s hs => ?_
  obtain ⟨hne, t, ht, hst⟩ := mem_trianglesFaces.1 hs
  exact ⟨hne, fun u hu hu' =>
    mem_trianglesFaces.2 ⟨hu', t, ht, (Finset.coe_subset.2 hu).trans hst⟩, t, hst⟩

end IsSpatial

end FloerLinks.Trace
