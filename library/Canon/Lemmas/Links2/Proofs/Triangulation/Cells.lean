/-
Open simplices, barycentres and the cell structure of a triangulation.
-/
import Canon.Lemmas.Links2.Proofs.Triangulation.Simplex
import Canon.Other.Proofs.Manifold.Triangulation.Smooth
import Canon.Published2.TriangulationCells.Basic

/-!
# The cells of a triangulation

The triangulations of the proofs are the official ones, by the correspondence
`Published2.Links.Triangulation.equiv`.  Their open simplices and their barycentres are the official
ones as well, and so is the condition that a CW structure be that of the triangulation.

## Main results

* `Published2.Links.Triangulation.openSimplex_equiv`: the open simplices agree.
* `Published2.Links.Triangulation.barycentres_equiv`: the sets of barycentres agree.
* `Published2.Links.Triangulation.isCellStructure_equiv_iff`: the cell structures agree.
-/

open Set Topology
open scoped Manifold

namespace Published2.Links.Triangulation

open TriangulationCells (openSimplex barycentres IsCellStructure)

variable {X : Type*} [TopologicalSpace X]

/-- **Open simplices.**  In every triangulation and for every set `s` of vertices, the open subset
of the closed simplex in the sense of the proofs is the official open simplex. -/
theorem openSimplex_equiv (T : Canon.Triangulation X) (s : Finset (Fin T.numVertices)) :
    openSimplex (equiv T) s = T.openSimplexImage s := by
  ext x
  obtain ⟨y, rfl⟩ := T.homeo.surjective x
  have hy : (y : Fin T.numVertices → ℝ) ∈ stdSimplex ℝ (Fin T.numVertices) := by
    obtain ⟨t, -, hyt⟩ := mem_iUnion₂.1 y.2
    exact hyt.1
  have h : T.homeo y ∈ openSimplex (equiv T) s ↔ ∀ i, 0 < y.1 i ↔ i ∈ s :=
    iff_of_eq (congrArg (fun z : Canon.geometricRealization T.complex => ∀ i, 0 < z.1 i ↔ i ∈ s)
      (T.homeo.symm_apply_apply y))
  refine h.trans ⟨fun h => ⟨y, ⟨⟨hy, fun i hi => ?_⟩, fun i hi => (h i).2 hi⟩, rfl⟩, ?_⟩
  · exact le_antisymm (not_lt.1 fun h' => hi ((h i).1 h')) (hy.1 i)
  · rintro ⟨z, hz, hzy⟩ i
    obtain rfl := T.homeo.injective hzy
    exact ⟨fun hi => by_contra fun his => hi.ne' (hz.1.2 i his), hz.2 i⟩

/-- The centroid of the vertices of a face of the standard simplex. -/
theorem centroid_eq {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty) :
    (s.centroid ℝ fun i => (Pi.single i 1 : Fin n → ℝ)) = Canon.simplexBarycentre s := by
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (s.sum_centroidWeights_eq_one_of_nonempty ℝ hs)]
  ext v
  simp [Canon.simplexBarycentre, Finset.sum_apply, Pi.single_apply]

/-- **Barycentres.**  In every triangulation the barycentres of the simplices in the sense of the
proofs are the official ones. -/
theorem barycentres_equiv (T : Canon.Triangulation X) : barycentres (equiv T) = T.barycentres := by
  ext x
  obtain ⟨y, rfl⟩ := T.homeo.surjective x
  have h : T.homeo y ∈ barycentres (equiv T) ↔
      ∃ s ∈ T.complex.faces, y.1 = s.centroid ℝ fun i => (Pi.single i 1 : Fin _ → ℝ) :=
    iff_of_eq (congrArg (fun z : Canon.geometricRealization T.complex =>
      ∃ s ∈ T.complex.faces, z.1 = s.centroid ℝ fun i => (Pi.single i 1 : Fin _ → ℝ))
      (T.homeo.symm_apply_apply y))
  rw [h, Canon.Triangulation.barycentres, T.homeo.injective.mem_set_image]
  refine exists_congr fun s => and_congr_right fun hs => ?_
  rw [centroid_eq (T.complex.isRelLowerSet_faces hs).1]

/-- **Cell structures.**  For every smooth triangulation of a manifold, a CW structure on the
manifold is that of the triangulation in the sense of the proofs exactly when it is the official
cell structure of the triangulation. -/
theorem isCellStructure_equiv_iff {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [IsManifold (𝓡 n) 1 X] [CWComplex (univ : Set X)] (T : Canon.SmoothTriangulation n X) :
    IsCellStructure (equiv T.toTriangulation) ↔ T.IsCellStructure := by
  constructor
  · intro h
    choose e he using h
    refine ⟨Equiv.ofBijective (fun a => ⟨(e a.1 a.2).1, (e a.1 a.2).2.1⟩) ⟨?_, fun s => ?_⟩,
      fun a => ⟨(e a.1 a.2).2.2, (he a.1 a.2).trans (openSimplex_equiv _ _)⟩⟩
    · rintro ⟨k, c⟩ ⟨l, d⟩ h
      have h' : (e k c).1 = (e l d).1 := congrArg Subtype.val h
      obtain rfl : k = l := Nat.succ_injective
        ((e k c).2.2.symm.trans ((congrArg Finset.card h').trans (e l d).2.2))
      rw [(e k).injective (Subtype.ext h')]
    · have hs : s.1.card = s.1.card - 1 + 1 :=
        (Nat.sub_add_cancel (T.complex.isRelLowerSet_faces s.2).1.card_pos).symm
      obtain ⟨c, hc⟩ := (e (s.1.card - 1)).surjective ⟨s.1, s.2, hs⟩
      have hcs : (e _ c).1 = s.1 := congrArg Subtype.val hc
      exact ⟨⟨_, c⟩, Subtype.ext hcs⟩
  · rintro ⟨cell, h⟩ k
    refine ⟨Equiv.ofBijective (fun c => ⟨(cell ⟨k, c⟩).1, (cell ⟨k, c⟩).2, (h ⟨k, c⟩).1⟩)
      ⟨fun c d hcd => ?_, fun s => ?_⟩, fun c => (h ⟨k, c⟩).2.trans (openSimplex_equiv _ _).symm⟩
    · exact sigma_mk_injective (cell.injective (Subtype.ext (Subtype.mk.inj hcd)))
    · obtain ⟨⟨l, c⟩, hc⟩ := cell.surjective ⟨s.1, s.2.1⟩
      have hs : (cell ⟨l, c⟩).1 = s.1 := congrArg Subtype.val hc
      obtain rfl : l = k := Nat.succ_injective
        ((h ⟨l, c⟩).1.symm.trans ((congrArg Finset.card hs).trans s.2.2))
      exact ⟨c, Subtype.ext hs⟩

end Published2.Links.Triangulation
