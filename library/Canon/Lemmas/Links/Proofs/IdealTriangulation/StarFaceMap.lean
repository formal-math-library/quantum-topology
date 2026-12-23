/-
The faces of the star subdivision of an ideal triangulation: two descriptions.
-/
import Canon.Lemmas.FareySet.SurfaceUnique
import Canon.Lemmas.Links.IdealTriangulation.StarFaceMap
import Canon.Lemmas.Surface.IdealTriangulation.StarSubdivision

/-!
# The faces of the star subdivision

Joining a point `x` of a face `f` to the corners of `f` cuts the face into triangles.
`Surface.IdealTriangulation.starFaceMap` gives their characteristic maps for every point of the face
that is not a corner; the triangle in which `x` replaces the corner `j` is named after `j`.
`Published.IdealTriangulation.starFaceMap` is defined for the points inside the face; the triangles
are named after the sides of `f`, and the new vertex is the last one of each triangle.

For a point inside the face these are the same maps: the triangle of a side is the triangle of the
opposite corner, with its vertices rotated.

## Main definitions and results

* `Published.Links.StarFaceMap.faceEquiv`, `Published.Links.StarFaceMap.turn`: the bijection of the
  faces and the rotation of the vertices of each face.
* `Published.Links.StarFaceMap.starFaceMap_eq`: the characteristic maps agree.
* `Published.Links.StarFaceMap.starLabel_eq`: the edges on which the sides of the faces lie agree.
-/

noncomputable section

namespace Published.Links.StarFaceMap

open Surface Published.IdealTriangulation

variable {F E S : Type*} [TopologicalSpace S]

/-- The coordinate of a rotated point at a rotated vertex. -/
theorem rotateTriangle_apply_add (k i : Fin 3) (y : idealTriangle) :
    (rotateTriangle k y).1 (i + k) = y.1 i :=
  congrArg y.1 (add_sub_cancel_right i k)

/-- The faces of the star subdivision at a point inside the face `f`: the face of the side `k` of
`f` is the face of the opposite corner `k + 2`. -/
def faceEquiv (f : F) (x : InteriorPoint) : {g // g ≠ f} ⊕ Fin 3 ≃ StarFace f x.1 :=
  Equiv.sumCongr (Equiv.refl _) ((Equiv.addRight 2).trans (Equiv.subtypeUnivEquiv x.2).symm)

/-- The rotation of the vertices of each face: the face of the side `k` is rotated by `k`, the old
faces are not. -/
def turn {f : F} : {g // g ≠ f} ⊕ Fin 3 → Fin 3
  | .inl _ => 0
  | .inr k => k

/-- The characteristic maps `Published.IdealTriangulation.starFaceMap` of the star subdivision at a
point inside a face are the maps `Surface.IdealTriangulation.starFaceMap`, up to the bijection
`faceEquiv` of the faces and the rotation `turn` of the vertices of each face. -/
theorem starFaceMap_eq (T : Surface.IdealTriangulation S F E) (f : F) (x : InteriorPoint)
    (g : {g // g ≠ f} ⊕ Fin 3) (y : idealTriangle) :
    IdealTriangulation.starFaceMap T f x g y =
      T.starFaceMap f x.1 ⟨faceEquiv f x g, rotateTriangle (turn g) y⟩ := by
  obtain g | k := g
  · exact congrArg (T.faceMap g) (Subtype.ext (funext fun i => congrArg y.1 (by simp [turn])))
  · have h0 := rotateTriangle_apply_add k 0 y
    have h1 := rotateTriangle_apply_add k 1 y
    have h2 := rotateTriangle_apply_add k 2 y
    rw [zero_add] at h0
    rw [add_comm] at h1 h2
    have e1 : ∀ k : Fin 3, k + 2 + 1 = k := by decide
    have e2 : ∀ k : Fin 3, k + 2 + 2 = k + 1 := by decide
    refine congrArg (T.faceMap f) (idealTriangle_ext_cyclic k ?_ ?_ ?_)
    · rw [coneMap_apply_self, ← h0, ← h2]
      have := coneVec_add_one x.1.1 (k + 2) (rotateTriangle k y).1
      rw [e1] at this
      exact this.symm
    · rw [coneMap_apply_add_one, ← h1, ← h2]
      have := coneVec_add_two x.1.1 (k + 2) (rotateTriangle k y).1
      rw [e2] at this
      exact this.symm
    · rw [coneMap_apply_add_two, ← h2]
      exact (coneVec_self x.1.1 (k + 2) (rotateTriangle k y).1).symm

/-- The sides of a face of the star subdivision at a point inside the face `f` lie on the same edges
in `Published.IdealTriangulation.starSide` and in `Surface.starLabel`. The new edges are named after
the sides of `f` in the first one and after the opposite corners in the second one. -/
theorem starLabel_eq (side : F → Fin 3 → E) (f : F) (x : InteriorPoint)
    (g : {g // g ≠ f} ⊕ Fin 3) (i : Fin 3) :
    starLabel side f x.1 (faceEquiv f x g) (i + turn g) =
      Sum.map id (· + 2) (IdealTriangulation.starSide side f g i) := by
  obtain g | k := g
  · exact congrArg (fun i => Sum.inl (side g i)) (add_zero i)
  · let j : {j : Fin 3 // 0 < (x.1 : Fin 3 → ℝ) j} := ⟨k + 2, x.2 _⟩
    have e0 : ∀ k : Fin 3, 0 + k = k + 2 + 1 ∧ k + 2 + 1 = k := by decide
    have e1 : ∀ k : Fin 3, 1 + k = k + 2 + 2 ∧ k + 2 + 2 = k - 1 + 2 := by decide
    have e2 : ∀ k : Fin 3, 2 + k = k + 2 ∧ k + 2 + 1 = k - 2 + 2 := by decide
    change starLabel side f x.1 (.inr j) (i + k) = _
    fin_cases i
    · exact (congrArg _ (e0 k).1).trans ((starLabel_inr_add_one side j).trans
        (congrArg (fun i => Sum.inl (side f i)) (e0 k).2))
    · exact (congrArg _ (e1 k).1).trans ((starLabel_inr_add_two side j).trans
        (congrArg Sum.inr (e1 k).2))
    · exact (congrArg _ (e2 k).1).trans ((starLabel_inr_self side j).trans
        (congrArg Sum.inr (e2 k).2))

end Published.Links.StarFaceMap
