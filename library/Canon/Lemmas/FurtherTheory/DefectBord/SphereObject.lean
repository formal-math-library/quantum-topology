/-
A decorated two-sphere as an object of dimension three.
-/
import Canon.DefectTQFT.Bord.Bordism
import Canon.Lemmas.DefectTQFT.Bord.TransverseSpheres
import Canon.Lemmas.DefectTQFT.Bord.SmallSpheres
import Canon.Lemmas.DefectTQFT.TrivialRT.TetrahedronSphere

/-!
# A two-sphere with four points and six arcs

* `DefectTQFT.FurtherTheory.sheetData`: data of dimension three with one kind of region, of
  surface and of line, where one positive and two negative sheets meet at a line.
* `DefectTQFT.FurtherTheory.sphereObj`: the sphere dual to the boundary of a tetrahedron as an
  object: four signed points on lines, six arcs on surfaces and four faces in regions.
* `DefectTQFT.FurtherTheory.sphereObj_points`: two of the points are positive and two negative.
-/

noncomputable section

open Finset

namespace DefectTQFT.FurtherTheory

open StratifiedComplex TetrahedronModel DatumSphere

/-- One region, one surface and one line with one positive and two negative sheets; no points. -/
def sheetData : DefectData.{1} 3 where
  Label := TetrahedronLabel.{0}
  adjacency := TetrahedronModel.adjacency.{0}
  adjacency_neg
    | 0, x => x.elim
    | 1, _ => by
      simp only [TetrahedronModel.adjacency]
      rw [if_neg (by decide), if_pos trivial]
      rfl
    | 2, _ => by
      simp only [TetrahedronModel.adjacency]
      rw [if_neg (by decide), if_pos trivial]
      rfl
  exists_isDefectSphere
    | 0, x, _ => x.elim
    | 1, _, ε => by
      have h : IsDefectSphere TetrahedronModel.adjacency.{0} (i := 1)
          TetrahedronModel.circle.{0} :=
        isDefectSphere_circleSphere TetrahedronModel.adjacency.{0} (fun _ => PUnit.unit)
          (fun _ => PUnit.unit) (fun _ => rfl) fun _ => ⟨rfl, rfl⟩
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨TetrahedronModel.circle.{0}, by simp [TetrahedronModel.adjacency], h⟩
      · exact ⟨TetrahedronModel.circle.{0}.reverse, by simp [TetrahedronModel.adjacency],
          h.reverse⟩
    | 2, _, ε => by
      have h : IsDefectSphere TetrahedronModel.adjacency.{0} (i := 2)
          TetrahedronModel.sides.{0} :=
        isDefectSphere_twoPointSphere _ _ _
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨TetrahedronModel.sides.{0}, by simp [TetrahedronModel.adjacency], h⟩
      · exact ⟨TetrahedronModel.sides.{0}.reverse, by simp [TetrahedronModel.adjacency],
          h.reverse⟩

/-- The decorated sphere as an object. -/
def sphereObj : DefectObj sheetData where
  complex := TetrahedronModel.sphere.{0}
  isModelled v hv := isDefectSphere_sphere.1 v hv

/-- The labels of the strata: points on lines at the barycentres of the faces, arcs on surfaces
at those of the edges and regions at the corners. -/
theorem sphereObj_labels :
    (∀ v ∈ ({7, 11, 13, 14} : Finset ℕ), sphereObj.complex.label {v} = some ⟨1, PUnit.unit⟩) ∧
    (∀ v ∈ ({3, 5, 6, 9, 10, 12} : Finset ℕ),
      sphereObj.complex.label {v} = some ⟨2, PUnit.unit⟩) ∧
    ∀ v ∈ ({1, 2, 4, 8} : Finset ℕ), sphereObj.complex.label {v} = some ⟨3, PUnit.unit⟩ := by
  have key : (∀ v ∈ ({7, 11, 13, 14} : Finset ℕ), tetrahedronLabel
        (L := TetrahedronLabel.{0}) PUnit.unit PUnit.unit PUnit.unit {v} =
          some ⟨1, PUnit.unit⟩) ∧
      (∀ v ∈ ({3, 5, 6, 9, 10, 12} : Finset ℕ), tetrahedronLabel
        (L := TetrahedronLabel.{0}) PUnit.unit PUnit.unit PUnit.unit {v} =
          some ⟨2, PUnit.unit⟩) ∧
      ∀ v ∈ ({1, 2, 4, 8} : Finset ℕ), tetrahedronLabel
        (L := TetrahedronLabel.{0}) PUnit.unit PUnit.unit PUnit.unit {v} =
          some ⟨3, PUnit.unit⟩ := by
    decide +kernel
  exact key

/-- The points on lines are four, two of each sign. -/
theorem sphereObj_points :
    (∀ v, sphereObj.complex.label {v} = some ⟨1, PUnit.unit⟩ ↔
      v = 7 ∨ v = 11 ∨ v = 13 ∨ v = 14) ∧
    sphereObj.complex.orient {11} = sphereObj.complex.orient {14} ∧
    sphereObj.complex.orient {7} = sphereObj.complex.orient {13} ∧
    sphereObj.complex.orient {7} = -sphereObj.complex.orient {14} := by
  have hl : ∀ v, sphereObj.complex.label {v} = some ⟨1, PUnit.unit⟩ ↔
      v = 7 ∨ v = 11 ∨ v = 13 ∨ v = 14 := fun v => by
    refine ⟨fun h => ?_, fun h => sphereObj_labels.1 v (by simpa using h)⟩
    have hv := mem_Ico.1 (isTabulated_sphere.1
      (show v ∈ TetrahedronModel.sphere.{0}.vertices from show (_ : Option _).isSome by
        rw [show TetrahedronModel.sphere.{0}.label {v} = _ from h]; rfl))
    have key : ∀ w ∈ Ico 1 15, tetrahedronLabel
        (L := TetrahedronLabel.{0}) PUnit.unit PUnit.unit PUnit.unit {w} = some ⟨1, PUnit.unit⟩ →
        w = 7 ∨ w = 11 ∨ w = 13 ∨ w = 14 := by
      decide +kernel
    exact key v (mem_Ico.2 hv) h
  have ho : ∀ v, v = 7 ∨ v = 11 ∨ v = 13 ∨ v = 14 →
      sphereObj.complex.orient {v} = topValue {v} := fun v hv =>
    isTabulated_sphere.2 _ ⟨_, (hl v).2 hv, rfl⟩
  refine ⟨hl, ?_⟩
  rw [ho 7 (by decide), ho 11 (by decide), ho 13 (by decide), ho 14 (by decide)]
  decide +kernel

end DefectTQFT.FurtherTheory

end
