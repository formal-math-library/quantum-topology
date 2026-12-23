/-
The star of a vertex of a quasi-regular triangulation.
-/
import Canon.Lemmas.Links2.GluedTetrahedra.OpenStar
import Canon.Lemmas.SpineCalculus.QuasiRegular.VertexLink

/-!
# The star of a vertex

The proofs about moves of quasi-regular triangulations use the types `SpineCalculus.StarTet`,
`SpineCalculus.StarFace` and `SpineCalculus.StarEdge` of the tetrahedra, faces and edges at a point.
These are the tetrahedra, faces and edges whose interiors lie in the official star of this point.

## Main results

* `Published2.Links.GluedStar.range_starTet`, `Published2.Links.GluedStar.range_starFace`,
  `Published2.Links.GluedStar.range_starEdge`
-/

open TuraevViro SpineCalculus Set

namespace Published2.Links.GluedStar

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (hT : T.IsQuasiRegular) (p : M)

/-- The official corners at a point are those of the proofs. -/
theorem mem_corners_iff {t : T.Tet} {a : Fin 4} :
    (t, a) ∈ Published2.GluedStar.corners T p ↔ cornerPoint hT t a = p :=
  ⟨fun ⟨_, hx, h⟩ => (congrArg (T.tetrahedronMap t) (Subtype.ext hx.symm)).trans h,
    fun h => ⟨_, rfl, h⟩⟩

/-- **The tetrahedra at a point** in the proofs are those of the official star of the point, for
every quasi-regular triangulation. -/
theorem range_starTet : range (Subtype.val : StarTet hT p → T.Tet) =
    {t | ∀ y : TuraevViro.truncatedTetrahedron (T.ideal t), (∀ a, 0 < (y : Fin 4 → ℝ) a) →
      T.tetrahedronMap t y ∈ Published2.GluedStar.openStar T p} := by
  rw [Subtype.range_coe_subtype]
  ext t
  have h := Published2.GluedStar.interior_subset_openStar_iff T p (t := t) (s := Finset.univ)
    (Finset.univ_nontrivial)
  simp only [Finset.mem_univ, iff_true, true_and, mem_corners_iff hT] at h
  exact h.symm

/-- **The faces at a point** in the proofs are those of the official star of the point, for every
quasi-regular triangulation. -/
theorem range_starFace : range (Subtype.val : StarFace hT p → T.Face) =
    {f | ∀ y : TuraevViro.truncatedTetrahedron (T.ideal (T.side (f, false)).1),
      (∀ a, 0 < (y : Fin 4 → ℝ) a ↔ a ≠ (T.side (f, false)).2) →
        T.tetrahedronMap (T.side (f, false)).1 y ∈ Published2.GluedStar.openStar T p} := by
  rw [Subtype.range_coe_subtype]
  ext f
  have h := Published2.GluedStar.interior_subset_openStar_iff T p (t := (T.side (f, false)).1)
    (s := {(T.side (f, false)).2}ᶜ) (by generalize (T.side (f, false)).2 = i; revert i; decide)
  simp only [Finset.mem_compl, Finset.mem_singleton, mem_corners_iff hT] at h
  exact h.symm

/-- **The edges at a point** in the proofs are those of the official star of the point, for every
quasi-regular triangulation. -/
theorem range_starEdge : range (Subtype.val : StarEdge hT p → T.Edge) =
    {e | ∀ t s, T.edge t s = e → ∀ y : TuraevViro.truncatedTetrahedron (T.ideal t),
      (∀ a, 0 < (y : Fin 4 → ℝ) a ↔ a ∈ s.1) →
        T.tetrahedronMap t y ∈ Published2.GluedStar.openStar T p} := by
  rw [Subtype.range_coe_subtype]
  ext e
  have key (t : T.Tet) (s : TetEdge) : p ∈ edgeEnds hT (T.edge t s) ↔
      ∀ y : TuraevViro.truncatedTetrahedron (T.ideal t), (∀ a, 0 < (y : Fin 4 → ℝ) a ↔ a ∈ s.1) →
        T.tetrahedronMap t y ∈ Published2.GluedStar.openStar T p := by
    obtain ⟨s, hs⟩ := s
    rw [Published2.GluedStar.interior_subset_openStar_iff T p
      (Finset.one_lt_card_iff_nontrivial.1 (one_lt_two.trans_eq hs.symm))]
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hs
    rw [← edgeOf_eq hab, edgeEnds_edgeOf hT hab, Sym2.mem_iff]
    simp [mem_corners_iff hT, eq_comm]
  obtain ⟨⟨t, s⟩, rfl⟩ := Quot.exists_rep e
  refine ⟨fun h u r hu => (key u r).1 (hu ▸ h), fun h => (key t s).2 (h t s rfl)⟩

end Published2.Links.GluedStar
