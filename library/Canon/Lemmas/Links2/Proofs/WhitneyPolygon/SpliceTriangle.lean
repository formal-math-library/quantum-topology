/-
Whitney disks spliced with Whitney triangles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSplice
import Canon.Lemmas.Links2.Proofs.WhitneyPolygon.SplicePinch

/-!
# A disk spliced with a triangle

The proofs splice a class of Whitney disks with a class of Whitney triangles at the first vertex of
the triangle (`FloerAnalysis.spliceFirst`). Disks and triangles are the official Whitney polygons
with two and three sides, and the operation is the official splice of polygons.

## Main definitions

* `Published2.Links.PolygonSplice.diskClassEquiv`, `triangleClassEquiv`: the classes of disks and of
  triangles as classes of polygons.

## Main result

* `Published2.Links.PolygonSplice.triangleClassEquiv_spliceFirst`: the two splices agree.
-/

open Metric Set Published2 Published2.WhitneyPolygon HeegaardFloer FloerAnalysis

noncomputable section

namespace Published2.Links.PolygonSplice

/-- The sides and the points of a triangle that arises from a disk and a triangle. -/
theorem isSplice_first {X : Type*} (Ta Tb Tc : Set X) (x x' y : X) :
    IsSplice (n := 0) 0 ![Ta, Tb, Tc] ![x', y] ![Ta, Tb] ![x] ![Ta, Tb, Tc] ![x, y] where
  side_outer j := by fin_cases j <;> rfl
  side_inner j := by fin_cases j <;> rfl
  point_outer j hj := by
    fin_cases j
    · exact absurd rfl hj
    · rfl
  point_inner j := by fin_cases j; rfl

variable {X : Type*} [TopologicalSpace X] {Ta Tb Tc : Set X} {x x' y v : X}

/-- The homotopy classes of Whitney disks are those of the Whitney polygons with two sides. -/
def diskClassEquiv (Ta Tb : Set X) (x y : X) :
    WhitneyClass Ta Tb x y ≃ PolygonClass diskVertices ![Ta, Tb] ![x] y :=
  Quot.congr (Equiv.subtypeEquivRight fun _ => isWhitneyPolygon_disk_iff.symm) fun u v =>
    iff_of_eq (congrArg (ContinuousMap.HomotopicWith u.1 v.1)
      (funext fun _ => propext isWhitneyPolygon_disk_iff.symm))

/-- The homotopy classes of Whitney triangles are those of the Whitney polygons with three sides. -/
def triangleClassEquiv (Ta Tb Tc : Set X) (x y v : X) :
    TriangleClass Ta Tb Tc x y v ≃ PolygonClass triangleVertices ![Ta, Tb, Tc] ![x, y] v :=
  Quot.congr (Equiv.subtypeEquivRight fun _ => isWhitneyPolygon_triangle_iff.symm) fun u v =>
    iff_of_eq (congrArg (ContinuousMap.HomotopicWith u.1 v.1)
      (funext fun _ => propext isWhitneyPolygon_triangle_iff.symm))

/-- The standard neck splices disks and triangles to triangles, in terms of polygons. -/
theorem splicesPolygons_first :
    SplicesPolygons (isIncomingNeck_standard.pinch 1 1) triangleVertices 0 diskVertices
      triangleVertices := by
  intro Y _ T x y S w U z h u v hn hu hv
  have eT : T = ![U 0, U 1, U 2] := by
    ext1 j
    rw [h.side_outer]
    fin_cases j <;> rfl
  have eS : S = ![U 0, U 1] := by
    ext1 j
    rw [h.side_inner]
    fin_cases j <;> rfl
  have ex : x = ![x 0, z 1] := by
    ext1 j
    fin_cases j
    · rfl
    · exact h.point_outer 1 (by decide)
  have ew : w = ![z 0] := by
    ext1 j
    rw [h.point_inner]
    fin_cases j; rfl
  have eU : U = ![U 0, U 1, U 2] := by
    ext1 j
    fin_cases j <;> rfl
  have ez : z = ![z 0, z 1] := by
    ext1 j
    fin_cases j <;> rfl
  rw [eT, ex, isWhitneyPolygon_triangle_iff] at hu
  rw [eS, ew, isWhitneyPolygon_disk_iff] at hv
  rw [eU, ez, isWhitneyPolygon_triangle_iff]
  exact isIncomingNeck_standard.isWhitneyTriangle_first hv hu hn

/-- The splice of a class of disks with a class of triangles at the first vertex of the triangle is
the official splice of polygons, with the vertices moved back to those of the triangle. -/
theorem triangleClassEquiv_spliceFirst (φ : WhitneyClass Ta Tb x x')
    (ψ : TriangleClass Ta Tb Tc x' y v) :
    triangleClassEquiv Ta Tb Tc x y v (spliceFirst φ ψ) =
      pull triangleVertices (spliceVertices triangleVertices 0 diskVertices) ![Ta, Tb, Tc] ![x, y] v
        (splice (isSplice_first Ta Tb Tc x x' y) (triangleClassEquiv Ta Tb Tc x' y v ψ)
          (diskClassEquiv Ta Tb x x' φ)) := by
  obtain ⟨⟨u₁, h₁⟩, rfl⟩ := Quot.exists_rep φ
  obtain ⟨⟨u₂, h₂⟩, rfl⟩ := Quot.exists_rep ψ
  have e₁ : (isIncomingNeck_standard.pinch 1 1).node₁ =
      ModelDisk.circlePt (diskVertices.angle 0) := by
    refine Subtype.ext (Eq.trans ?_ ModelDisk.coe_circlePt_pi_div_two.symm)
    exact one_mul _
  have e₂ : (isIncomingNeck_standard.pinch 1 1).node₂ =
      ModelDisk.circlePt (triangleVertices.angle (Fin.succ 0).castSucc) := by
    refine Subtype.ext (Eq.trans ?_ ModelDisk.coe_circlePt_neg_pi_div_two.symm)
    exact one_mul _
  have hn := isIncomingNeck_standard.fits_first.eq_node (boundaryIn_discBoundary.2 h₁)
    (boundaryIn_triangleBoundary.2 h₂)
  exact mk_splice splicesPolygons_first e₁ e₂ (isSplice_first Ta Tb Tc x x' y)
    (isWhitneyPolygon_triangle_iff.2 h₂) (isWhitneyPolygon_disk_iff.2 h₁) hn
    (isWhitneyPolygon_triangle_iff.2 (isIncomingNeck_standard.isWhitneyTriangle_first h₁ h₂ hn))

end Published2.Links.PolygonSplice
