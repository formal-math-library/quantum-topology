/-
Seifert matrices of knots of the 3-sphere of the least size.
-/
import Canon.Knot.SphereSeifertMatrix
import Canon.Lemmas.Knot.SeifertMatrixExistence
import Canon.Lemmas.Knot.SeifertMatrixSurface
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.Seifert
import Canon.Lemmas.Knot.SpanType
import Canon.Lemmas.Knot.TrefoilTorusKnot
import Canon.Lemmas.Knot.TrefoilFibration

/-!
# Seifert matrices of knots of the 3-sphere of the least size

## Main results

* `Knot.exists_isSphereSeifertMatrix_toSphere_genus`: the image in the 3-sphere of a knot of
  `ℝ³` of genus `g` has a Seifert matrix of size `2 g`.
* `Knot.exists_isSphereSeifertMatrix_leftTrefoil_two`: the left trefoil has one of size two.
-/

open scoped Manifold

namespace Knot

/-- The image in the 3-sphere of a knot of `ℝ³` has a Seifert matrix of size twice the genus of
the knot. -/
theorem exists_isSphereSeifertMatrix_toSphere_genus
    (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ S : Matrix (Fin (2 * genus k)) (Fin (2 * genus k)) ℤ,
      IsSphereSeifertMatrix k.toSphere S := by
  obtain ⟨F₀, hF₀⟩ := exists_isSeifertSurface k
  obtain ⟨F₁, hF₁, hg₁⟩ := exists_isSeifertSurface_genus hF₀
  obtain ⟨ν₁, S, hor, hon⟩ := hF₁.exists_isSeifertMatrixOn hg₁
  obtain ⟨F, ν, a, hF, hν, hunit, ho, hsm, hb, hS⟩ :=
    IsSeifertMatrix.exists_curves one_pos (S := S) ⟨F₁, ν₁, hor, hon⟩
  exact ⟨S, k, F, ν, Link.IsotopicB.refl _, ⟨hF, hν, hunit, ho⟩, a, S, 1, hsm, hb, hS,
    by rw [Matrix.det_one]; exact isUnit_one, by simp⟩

/-- The left trefoil of the 3-sphere has a Seifert matrix of size two. -/
theorem exists_isSphereSeifertMatrix_leftTrefoil_two :
    ∃ S : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℤ,
      IsSphereSeifertMatrix leftTrefoil.toSphere S := by
  have hR : genus rightTrefoil = 1 := by
    rw [← genus_toSphere, genus_eq_of_isotopic_sphere
      (TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot (by decide)),
      TrefoilFibre.genus_torusKnot_three_two]
  have hL : genus leftTrefoil = 1 := (genus_mirror leftTrefoil).symm.trans hR
  have h := exists_isSphereSeifertMatrix_toSphere_genus leftTrefoil
  rwa [hL] at h

end Knot
