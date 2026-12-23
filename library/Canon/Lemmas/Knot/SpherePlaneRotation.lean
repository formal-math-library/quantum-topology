/-
Links in a unit sphere are isotopic to their images under rotations in a plane.
-/
import Canon.Lemmas.Knot.SphereRotation

/-!
# Rotating links of a sphere in a plane

A linear isometry of a real inner product space that can be joined to the identity by a smooth
path of linear isometries carries every link of the unit sphere to an isotopic link.  This file
records the statement for a path and for the rotations in a plane, and the formula for the
rotation in a coordinate plane of a Euclidean space.

* `Knot.Link.isotopic_rotate_of_path`: a link is isotopic to its image under the end of a smooth
  path of linear isometries starting at the identity.
* `Knot.Link.isotopic_rotate_planeRotationEquiv`: a link is isotopic to its image under a rotation
  in a plane.
* `InnerProductGeometry.coordRotation`: the rotation by `φ` in the plane of the coordinates `i`
  and `j` of a Euclidean space; it sends `(xᵢ, xⱼ)` to
  `(cos φ xᵢ - sin φ xⱼ, sin φ xᵢ + cos φ xⱼ)`.
* `Knot.Link.isotopic_rotate_coordRotation`: a link of the unit sphere of a Euclidean space is
  isotopic to its image under a rotation in a coordinate plane.
-/

open scoped Manifold ContDiff
open Metric Module

namespace InnerProductGeometry

/-- The rotation by `φ` in the plane of two distinct coordinates `i` and `j` of a Euclidean space:
the coordinates `(xᵢ, xⱼ)` become `(cos φ xᵢ - sin φ xⱼ, sin φ xᵢ + cos φ xⱼ)` and the other
coordinates are kept. -/
theorem planeRotation_single_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    (φ : ℝ) (x : EuclideanSpace ℝ ι) (k : ι) :
    planeRotation (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) φ x k =
      if k = i then Real.cos φ * x i - Real.sin φ * x j
      else if k = j then Real.sin φ * x i + Real.cos φ * x j else x k := by
  rw [planeRotation_apply]
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul, PiLp.single_apply]
  by_cases hki : k = i
  · subst hki
    simp only [if_true, if_neg hij, mul_one, mul_zero, add_zero, zero_sub]
    ring
  · by_cases hkj : k = j
    · subst hkj
      simp only [if_true, if_neg hki, mul_one, mul_zero, zero_add, sub_zero]
      ring
    · simp only [if_neg hki, if_neg hkj, mul_zero, add_zero, sub_zero]

/-- The rotation by `φ` in the plane of two distinct coordinates `i` and `j` of a Euclidean space,
as a linear isometric equivalence. -/
noncomputable def coordRotation {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) (hij : i ≠ j)
    (φ : ℝ) : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
  planeRotationEquiv (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
    (by simp) (by simp) (by simp [EuclideanSpace.inner_single_left, hij.symm]) φ

/-- The rotation `coordRotation i j hij φ` in coordinates: `(xᵢ, xⱼ)` becomes
`(cos φ xᵢ - sin φ xⱼ, sin φ xᵢ + cos φ xⱼ)` and the other coordinates are kept. -/
theorem coordRotation_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    (φ : ℝ) (x : EuclideanSpace ℝ ι) (k : ι) :
    coordRotation i j hij φ x k =
      if k = i then Real.cos φ * x i - Real.sin φ * x j
      else if k = j then Real.sin φ * x i + Real.cos φ * x j else x k :=
  planeRotation_single_apply hij φ x k

end InnerProductGeometry

namespace Knot

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {m : ℕ}

/-- A link of the unit sphere is isotopic to its image under the end `R 1` of a smooth path of
linear isometries that starts at the identity. -/
theorem isotopic_rotate_of_path (L : Link (𝓡 n) (sphere (0 : E) 1) m) {R : ℝ → E ≃ₗᵢ[ℝ] E}
    (hR0 : R 0 = LinearIsometryEquiv.refl ℝ E)
    (hRs : ContDiff ℝ ∞ fun q : ℝ × E => R q.1 q.2) : L.IsotopicB (L.rotate (R 1)) := by
  have hfam : IsSmoothFamily fun u => L.rotate (R u) := (isSmoothFamily_const L).rotate hRs
  have h := isotopic_of_isSmoothFamily hfam 0 1
  simp only [hR0, rotate_refl] at h
  exact h

/-- A link of the unit sphere is isotopic to its image under the rotation by any angle in the
plane of an orthonormal pair. -/
theorem isotopic_rotate_planeRotationEquiv (L : Link (𝓡 n) (sphere (0 : E) 1) m) {a b : E}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0) (φ : ℝ) :
    L.IsotopicB (L.rotate (InnerProductGeometry.planeRotationEquiv a b ha hb hab φ)) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × E => (q.1 * φ, q.2) :=
    (contDiff_fst.mul contDiff_const).prodMk contDiff_snd
  have h2 := (InnerProductGeometry.contDiff_planeRotation a b (n := ∞)).comp h1
  have h3 : ContDiff ℝ ∞ fun q : ℝ × E =>
      InnerProductGeometry.planeRotationEquiv a b ha hb hab (q.1 * φ) q.2 := by
    simp only [InnerProductGeometry.planeRotationEquiv_apply]
    exact h2
  have h0 : InnerProductGeometry.planeRotationEquiv a b ha hb hab (0 * φ)
      = LinearIsometryEquiv.refl ℝ E := by
    ext x
    simp
  have key : L.IsotopicB
      (L.rotate (InnerProductGeometry.planeRotationEquiv a b ha hb hab (1 * φ))) :=
    isotopic_rotate_of_path L
      (R := fun s => InnerProductGeometry.planeRotationEquiv a b ha hb hab (s * φ)) h0 h3
  rwa [one_mul] at key

/-- A link of the unit sphere of a Euclidean space is isotopic to its image under the rotation by
any angle in a coordinate plane. -/
theorem isotopic_rotate_coordRotation {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Fact (finrank ℝ (EuclideanSpace ℝ ι) = n + 1)]
    (L : Link (𝓡 n) (sphere (0 : EuclideanSpace ℝ ι) 1) m) {i j : ι} (hij : i ≠ j) (φ : ℝ) :
    L.IsotopicB (L.rotate (InnerProductGeometry.coordRotation i j hij φ)) :=
  isotopic_rotate_planeRotationEquiv L _ _ _ φ

end Link

end Knot
