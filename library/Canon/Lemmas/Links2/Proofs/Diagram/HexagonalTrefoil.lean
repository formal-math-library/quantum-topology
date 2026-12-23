/-
Two hexagons in space that are left-handed trefoils.
-/
import Canon.Lemmas.Diagram.PolygonFamilies
import Canon.Lemmas.Diagram.PolygonRoundingIsotopy
import Canon.Lemmas.Knot.PolygonChain.BoolCheck
import Canon.Lemmas.Knot.PolygonChain.Isotopy
import Canon.Published2.HexagonalTrefoil

/-!
# The hexagonal trefoil

The proofs use a hexagon in space that is a left-handed trefoil, with other vertices than the
official one.  The official hexagon is turned into that of the proofs by moving one vertex at a
time over triangles that meet the rest of the polygon nowhere.  The moves are checked on integers,
with all coordinates multiplied by seven.

## Main results

* `Published2.Links.Diagram.ambientIsotopic_of_isRoundedBy`: a simple closed polygon is ambient
  isotopic to the smooth knots near it.
* `Published2.Links.Diagram.ambientIsotopic_trefoilHexagon`: the two hexagons are the same knot.
-/

open Set Diagram Knot Knot.PolygonChain

open scoped Manifold

namespace Published2.Links.Diagram

variable {n : ℕ}

/-- A closed polygon does not depend on the direction in which its vertices are listed. -/
theorem image_polygonPath_rev (v : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) :
    polygonPath (v ∘ Fin.rev) '' (univ ×ˢ Ico (0 : ℝ) 1) =
      polygonPath v '' (univ ×ˢ Ico (0 : ℝ) 1) := by
  rw [image_polygonPath, image_polygonPath]
  refine (Fin.revPerm.trans (Equiv.subRight 1)).iSup_congr fun i => ?_
  simp [Fin.rev_add, segment_symm]

/-- A simple closed polygon is ambient isotopic to the smooth knots in its class. -/
theorem ambientIsotopic_of_isRoundedBy {v : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)}
    (hP : PolyLink.Embedded fun _ : Fin 1 => List.ofFn v)
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : IsRoundedBy (fun _ => List.ofFn v) L) :
    AmbientIsotopic (polygonPath v '' (univ ×ˢ Ico (0 : ℝ) 1)) L.carrier := by
  have hv : ∀ _ : Fin 1, Function.Injective v := fun i => List.nodup_ofFn.1 (hP.nodup i)
  have hi := injOn_polygonPoint (v := fun _ : Fin 1 => v) hv hP
  obtain ⟨ρ, hρ, ε, hε, H⟩ := PD.exists_forall_isotopic_of_isNear_polygonLoop hi
  obtain ⟨M, hM, hiso⟩ := exists_isNear_ambientIsotopic_polygonCarrier hi hρ hε
  rw [polygonCarrier_single] at hiso
  have hM' : IsRoundedBy (fun _ => List.ofFn v) M :=
    isRoundedBy_ofFn (v := fun _ : Fin 1 => v) hv ⟨ρ, hρ, ε, hε, fun L' h => H L' M h hM⟩
  exact hiso.trans (hM'.isotopic hL hP).ambientIsotopic_carrier

/-- The vertices of the official hexagon. -/
def officialVertices : List Point :=
  [(0, 7, -14), (0, -7, 7), (-14, 0, 7), (7, 0, -7), (7, -14, 0), (-7, 7, 0)]

/-- The vertices of the hexagon of the proofs, listed backwards. -/
def proofVertices : List Point :=
  [(7, -7, -14), (-14, -7, 7), (-7, 7, 0), (7, -21, 0), (-21, -21, -21), (7, 7, 14)]

/-- Moves of single vertices that lead from the official hexagon to that of the proofs. -/
def vertexMoves : List Step :=
  [.insert 0 1 (1, -9, 6), .delete 0 6, .insert 0 2 (-15, -3, 3), .delete 0 6,
    .insert 0 4 (-11, -1, 4), .delete 0 6, .insert 0 5 (7, 4, 5), .delete 0 6,
    .insert 0 0 (-21, -21, -21), .delete 0 6, .insert 0 3 (7, -10, -8), .delete 0 6,
    .insert 0 2 (-14, -7, 7), .delete 0 6, .insert 0 3 (7, -21, 0), .delete 0 6,
    .insert 0 3 (7, 7, 14), .delete 0 6, .insert 0 4 (-7, 7, 0), .delete 0 6,
    .insert 0 4 (7, -7, -14), .delete 0 1]

/-- The moves of single vertices lead from the one hexagon to the other. -/
theorem vertexMoves_spec : run vertexMoves [officialVertices] = some [proofVertices] :=
  eq_some_of_runsToB (K := 1000) (by decide +kernel)

/-- The vertices of the official hexagon, in the unit of length one seventh. -/
theorem polyLink_officialVertices :
    polyLink 1 (1 / 7) [officialVertices] = fun _ => List.ofFn hexagonalTrefoil := by
  funext i
  obtain rfl := Subsingleton.elim i 0
  norm_num [polyLink, officialVertices, hexagonalTrefoil, point]

/-- The vertices of the hexagon of the proofs, in the unit of length one seventh. -/
theorem polyLink_proofVertices : polyLink 1 (1 / 7) [proofVertices] =
    fun _ => List.ofFn (PolygonWitness.trefoilHexagon ∘ Fin.rev) := by
  funext i
  obtain rfl := Subsingleton.elim i 0
  norm_num [polyLink, proofVertices, PolygonWitness.trefoilHexagon, point]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The hexagonal trefoil.**  The official hexagon and the hexagon of the proofs are the same
knot: some ambient isotopy of space carries the one polygon to the other. -/
theorem ambientIsotopic_trefoilHexagon :
    AmbientIsotopic (polygonPath hexagonalTrefoil '' (univ ×ˢ Ico (0 : ℝ) 1))
      (polygonPath PolygonWitness.trefoilHexagon '' (univ ×ˢ Ico (0 : ℝ) 1)) := by
  have hs : (0 : ℝ) < 1 / 7 := by norm_num
  have hS : (polyLink 1 (1 / 7) [officialVertices]).Embedded :=
    IsValid.embedded hs (by decide +kernel) rfl
  obtain ⟨-, hT, hST⟩ := spec_of_run (n := 1) hs rfl hS vertexMoves_spec
  obtain ⟨L, hL⟩ := exists_isRoundedBy hS
  have hL' := hST L hL
  rw [polyLink_officialVertices] at hS hL
  rw [polyLink_proofVertices] at hT hL'
  rw [← image_polygonPath_rev PolygonWitness.trefoilHexagon]
  exact (ambientIsotopic_of_isRoundedBy hS hL).trans (ambientIsotopic_of_isRoundedBy hT hL').symm

end Published2.Links.Diagram
