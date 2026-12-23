import Canon.Lemmas.Links2.SpanningDisc.Realisation
import Canon.Lemmas.SimplicialComplex.FacetUnion

/-!
# A disc of two triangles

Two faces of a tetrahedron form a disc.  Its boundary is the closed polygon through the four
vertices, which does not lie in a plane.
-/

open Geometry SimplicialComplex

namespace Published2.SpanningDisc

/-- The two triangles `{1, 2, 3}` and `{0, 1, 3}` and their faces. -/
def twoTriangles : PreAbstractSimplicialComplex (Fin 4) :=
  omittingFaces Finset.univ {0, 2}

/-- An edge lies in the boundary exactly when it is an edge of one triangle only. -/
private theorem mem_boundary_iff {V : Type*} {K : PreAbstractSimplicialComplex V} {e : Finset V} :
    e ∈ Pseudomanifold.boundary K 2 ∧ e.card = 2 ↔
      (e ∈ K ∧ e.card = 2) ∧ ∃! u, u ∈ K ∧ e ⊆ u ∧ u.card = 3 := by
  constructor
  · rintro ⟨⟨-, t, ht, het, ht2, hu⟩, he⟩
    obtain rfl := Finset.eq_of_subset_of_card_le het (by omega)
    exact ⟨⟨ht, he⟩, hu⟩
  · rintro ⟨⟨he, he2⟩, hu⟩
    exact ⟨⟨Finset.card_pos.1 (by omega), e, he, subset_rfl, he2, hu⟩, he2⟩

/-- The boundary of the two triangles is the closed polygon `0, 1, 2, 3`. -/
theorem isBoundaryCycle_twoTriangles :
    Pseudomanifold.IsBoundaryCycle twoTriangles (fun i : ZMod 4 => (i : Fin 4)) := by
  refine ⟨by norm_num, fun _ _ h => h, fun e => mem_boundary_iff.trans ?_⟩
  change _ ↔ ∃ i : Fin 4, (e : Set (Fin 4)) = {i, i + 1}
  have h : ∀ u : Finset (Fin 4), u ∈ twoTriangles ↔ u.Nonempty ∧ (0 ∉ u ∨ 2 ∉ u) := fun u => by
    change u.Nonempty ∧ u ⊆ Finset.univ ∧ (∃ k ∈ ({0, 2} : Finset (Fin 4)), k ∉ u) ↔ _
    simp
  simp only [h, ExistsUnique, ← Finset.coe_pair, Finset.coe_inj]
  revert e
  decide

/-- The triangle `{0, 1, 2}` with its faces, and the isolated vertex `3`. -/
def triangleAndPoint : PreAbstractSimplicialComplex (Fin 4) where
  faces := {s | s.Nonempty ∧ (s ⊆ {0, 1, 2} ∨ s ⊆ {3})}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, hs.2.imp hts.trans hts.trans⟩⟩

/-- The boundary of the triangle with an isolated vertex is that of the triangle. -/
theorem isBoundaryCycle_triangleAndPoint :
    Pseudomanifold.IsBoundaryCycle triangleAndPoint
      (fun i : ZMod 3 => (![0, 1, 2] : Fin 3 → Fin 4) i) := by
  refine ⟨le_rfl, ?_, fun e => mem_boundary_iff.trans ?_⟩
  · change Function.Injective (![0, 1, 2] : Fin 3 → Fin 4)
    decide
  change _ ↔ ∃ i : Fin 3, (e : Set (Fin 4)) = {![0, 1, 2] i, ![0, 1, 2] (i + 1)}
  have h : ∀ u : Finset (Fin 4), u ∈ triangleAndPoint ↔ u.Nonempty ∧ (u ⊆ {0, 1, 2} ∨ u ⊆ {3}) :=
    fun u => Iff.rfl
  simp only [h, ExistsUnique, ← Finset.coe_pair, Finset.coe_inj]
  revert e
  decide

end Published2.SpanningDisc
