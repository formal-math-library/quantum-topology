/-
The ideal vertices of the lifted faces of the sphere with three punctures, developed in the upper
half-space, and their cross-ratios.
-/
import Canon.Lemmas.Hyperbolic.ShearBendIndependence
import Canon.Lemmas.Teichmuller.SphereVertex

/-!
# The ideal vertices of the sphere with three punctures

The sphere with three punctures, glued from two ideal triangles and covered by the upper
half-plane, carries a pleated surface without bending (`isPleatedSurface_verticalPlane`): the
inclusion of the upper half-plane as the vertical half-plane over the real axis.  Its two tiles
have the ideal vertices `0`, `1`, `∞` and `-1`, `0`, `∞`
(`hasIdealVertex_verticalPlane_tileChart_zero`, `hasIdealVertex_verticalPlane_tileChart_one`), and
the translates of the second tile across the two other sides of the first one have the ideal
vertices `1`, `2`, `∞` and `1`, `0`, `1 / 2`.  Along each of the three edges the cross-ratio of the
four ideal vertices of two adjacent lifted faces is `1` (`exists_sphere_crossRatio`).
-/

open Topology Filter Matrix

open scoped OnePoint MatrixGroups UpperHalfPlane

namespace Hyperbolic

namespace Pleated

open Surface Teichmuller UpperHalfSpace
open FareySet.Modular (translation translation_mem)

/-- The chart of the tile `0`, seen in the upper half-space, is the chart of the ideal triangle
with vertices `0`, `1`, `∞`. -/
theorem verticalPlane_tileChart_zero (a : idealTriangle) :
    verticalPlane (tileChart 0 a) = triangleChart a := by
  apply UpperHalfSpace.ext
  · show (((tileChart 0 a).re : ℝ) : ℂ) = (triangleChart a).z
    rw [tileChart_re_eq]
    simp [triangleChart]
  · rfl

/-- The chart of the tile `1` is the chart of the tile `0` moved by `z ↦ z - 1`. -/
theorem tileChart_one_eq (a : idealTriangle) :
    tileChart 1 a = (ModularGroup.T⁻¹ : SL(2, ℤ)) • tileChart 0 a := by
  refine UpperHalfPlane.ext (Complex.ext ?_ ?_)
  · show (tileChart 1 a).re = ((ModularGroup.T⁻¹ : SL(2, ℤ)) • tileChart 0 a).re
    rw [ModularGroup.re_T_inv_smul, tileChart_re_eq, tileChart_re_eq]
    simp
  · show (tileChart 1 a).im = ((ModularGroup.T⁻¹ : SL(2, ℤ)) • tileChart 0 a).im
    rw [ModularGroup.im_T_inv_smul, tileChart_im_eq, tileChart_im_eq]

/-- A translate of the chart of the tile `1`, seen in the upper half-space, is the chart of the
ideal triangle with vertices `0`, `1`, `∞` moved by an integer matrix. -/
theorem verticalPlane_smul_tileChart_one (γ : SL(2, ℤ)) (a : idealTriangle) :
    verticalPlane (γ • tileChart 1 a) =
      SpecialLinearGroup.map (Int.castRingHom ℂ) (γ * ModularGroup.T⁻¹) • triangleChart a := by
  rw [tileChart_one_eq, ← mul_smul, verticalPlane_smul, verticalPlane_tileChart_zero]

/-- The images of the points `0`, `1`, `∞` under the Möbius transformation of an integer matrix
with rows `(a, b)` and `(c, d)`, when `d` and `c + d` do not vanish: they are `b / d`,
`(a + b) / (c + d)` and `a / c`, the last one being `∞` when `c = 0`. -/
theorem toGL_map_smul_vertices (M : SL(2, ℤ)) {a b c d : ℤ} (h00 : M 0 0 = a) (h01 : M 0 1 = b)
    (h10 : M 1 0 = c) (h11 : M 1 1 = d) (hd : d ≠ 0) (hcd : c + d ≠ 0) (i : Fin 3) :
    SpecialLinearGroup.toGL (SpecialLinearGroup.map (Int.castRingHom ℂ) M) •
        ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞] i =
      ![(((b : ℂ) / d : ℂ) : OnePoint ℂ), ((((a : ℂ) + b) / (c + d) : ℂ) : OnePoint ℂ),
        if c = 0 then ∞ else (((a : ℂ) / c : ℂ) : OnePoint ℂ)] i := by
  have e00 : (SpecialLinearGroup.toGL (SpecialLinearGroup.map (Int.castRingHom ℂ) M) :
      Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (a : ℂ) := by rw [← h00]; rfl
  have e01 : (SpecialLinearGroup.toGL (SpecialLinearGroup.map (Int.castRingHom ℂ) M) :
      Matrix (Fin 2) (Fin 2) ℂ) 0 1 = (b : ℂ) := by rw [← h01]; rfl
  have e10 : (SpecialLinearGroup.toGL (SpecialLinearGroup.map (Int.castRingHom ℂ) M) :
      Matrix (Fin 2) (Fin 2) ℂ) 1 0 = (c : ℂ) := by rw [← h10]; rfl
  have e11 : (SpecialLinearGroup.toGL (SpecialLinearGroup.map (Int.castRingHom ℂ) M) :
      Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (d : ℂ) := by rw [← h11]; rfl
  have hd' : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hcd' : (c : ℂ) + d ≠ 0 := by exact_mod_cast hcd
  fin_cases i
  · show SpecialLinearGroup.toGL _ • ((0 : ℂ) : OnePoint ℂ) = (((b : ℂ) / d : ℂ) : OnePoint ℂ)
    rw [OnePoint.smul_some_eq_ite, e00, e01, e10, e11, mul_zero, mul_zero, zero_add, zero_add,
      if_neg hd']
  · show SpecialLinearGroup.toGL _ • ((1 : ℂ) : OnePoint ℂ) =
      ((((a : ℂ) + b) / (c + d) : ℂ) : OnePoint ℂ)
    rw [OnePoint.smul_some_eq_ite, e00, e01, e10, e11, mul_one, mul_one, if_neg hcd']
  · show SpecialLinearGroup.toGL _ • (∞ : OnePoint ℂ) =
      if c = 0 then ∞ else (((a : ℂ) / c : ℂ) : OnePoint ℂ)
    rw [OnePoint.smul_infty_eq_ite, e00, e10]
    simp only [Int.cast_eq_zero]

/-- The ideal vertices of the tile `0` in the upper half-space are `0`, `1`, `∞`. -/
theorem hasIdealVertex_verticalPlane_tileChart_zero (i : Fin 3) :
    HasIdealVertex (fun a => verticalPlane (tileChart 0 a)) i
      (![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞] i) :=
  (hasIdealVertex_triangleChart i).congr fun a => (verticalPlane_tileChart_zero a)

/-- The ideal vertices of a translate of the tile `1` in the upper half-space are the images of
`0`, `1`, `∞` under an integer matrix. -/
theorem hasIdealVertex_verticalPlane_smul_tileChart_one (γ : SL(2, ℤ)) (i : Fin 3) :
    HasIdealVertex (fun a => verticalPlane (γ • tileChart 1 a)) i
      (SpecialLinearGroup.toGL (SpecialLinearGroup.map (Int.castRingHom ℂ)
        (γ * ModularGroup.T⁻¹)) • ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞] i) :=
  ((hasIdealVertex_triangleChart i).smul _).congr fun a =>
    (verticalPlane_smul_tileChart_one γ a)

/-- The ideal vertices of the tile `1` in the upper half-space are `-1`, `0`, `∞`. -/
theorem hasIdealVertex_verticalPlane_tileChart_one (i : Fin 3) :
    HasIdealVertex (fun a => verticalPlane (tileChart 1 a)) i
      (![((-1 : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ), ∞] i) := by
  have h := hasIdealVertex_verticalPlane_smul_tileChart_one 1 i
  rw [toGL_map_smul_vertices (a := 1) (b := -1) (c := 0) (d := 1) _ rfl rfl rfl rfl (by decide)
    (by decide) i] at h
  simp only [one_smul] at h
  convert h using 1
  fin_cases i <;> simp

/-- The ideal vertices of the tile `1` moved by `z ↦ z + 2` are `1`, `2`, `∞`. -/
theorem hasIdealVertex_verticalPlane_translation_smul_tileChart_one (i : Fin 3) :
    HasIdealVertex (fun a => verticalPlane (translation • tileChart 1 a)) i
      (![((1 : ℂ) : OnePoint ℂ), ((2 : ℂ) : OnePoint ℂ), ∞] i) := by
  have h := hasIdealVertex_verticalPlane_smul_tileChart_one translation i
  rw [toGL_map_smul_vertices (a := 1) (b := 1) (c := 0) (d := 1) _ rfl rfl rfl rfl (by decide)
    (by decide) i] at h
  convert h using 1
  fin_cases i
  · simp
  · simp
    norm_num
  · simp

/-- The ideal vertices of the tile `1` moved by `z ↦ z / (2 z + 1)` are `1`, `0`, `1 / 2`. -/
theorem hasIdealVertex_verticalPlane_parabolicZero_smul_tileChart_one (i : Fin 3) :
    HasIdealVertex (fun a => verticalPlane (parabolicZero • tileChart 1 a)) i
      (![((1 : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ), ((1 / 2 : ℂ) : OnePoint ℂ)] i) := by
  have h := hasIdealVertex_verticalPlane_smul_tileChart_one parabolicZero i
  rw [toGL_map_smul_vertices (a := 1) (b := -1) (c := 2) (d := -1) _ rfl rfl rfl rfl (by decide)
    (by decide) i] at h
  convert h using 1
  fin_cases i <;> simp

/-- The sphere with three punctures, covered by the upper half-plane, carries a pleated surface
without bending: the inclusion of the upper half-plane as the vertical half-plane over the real
axis, with the inclusion of the level two group in `SL(2, ℂ)`. -/
theorem isPleatedSurface_verticalPlane :
    IsPleatedSurface sphereTriangulation sphereProj UpperHalfPlane.I sphereHolonomy verticalPlane :=
  ⟨isCoveringMap_sphereProj, isQuotientMap_sphereProjFun.surjective, inferInstance,
    verticalPlane_edge, verticalPlane_face, rfl, fun _ _ a b h => verticalPlane_equivariant a b h⟩

/-- **The cross-ratios of the sphere with three punctures.**  For the pleated surface without
bending on the sphere with three punctures, any two lifted faces that meet along a lift of an
edge have ideal vertices whose cross-ratio is `1`: the two tiles along the imaginary axis have
the vertices `0`, `1`, `∞` and `-1`, `0`, `∞`, and the tiles across the two other sides of the
first one have the vertices `1`, `2`, `∞` and `1`, `0`, `1 / 2`. -/
theorem exists_sphere_crossRatio {e : Fin 3} {φ φ' : Fin 2} {k k' : Fin 3}
    (hne : (φ, k) ≠ (φ', k')) (hk : sphereTriangulation.side φ k = e)
    (hk' : sphereTriangulation.side φ' k' = e) {J J' : idealTriangle → ℍ}
    (hJ : IsFaceLift sphereTriangulation sphereProj φ J)
    (hJ' : IsFaceLift sphereTriangulation sphereProj φ' J')
    (hadj : ∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (y' : Fin 3 → ℝ) (k' + 2) = 0 →
      sphereTriangulation.faceMap φ y = sphereTriangulation.faceMap φ' y' → J y = J' y') :
    ∃ zm zp zl zr : OnePoint ℂ,
      HasIdealVertex (fun y => verticalPlane (J y)) k zm ∧
      HasIdealVertex (fun y => verticalPlane (J y)) (k + 1) zp ∧
      HasIdealVertex (fun y => verticalPlane (J y)) (k + 2) zl ∧
      HasIdealVertex (fun y => verticalPlane (J' y)) (k' + 2) zr ∧
      zl ≠ zp ∧ zl ≠ zm ∧ zr ≠ zp ∧ zr ≠ zm ∧
      (1 : ℂ) =
        -(idealBracket zl zp * idealBracket zr zm) / (idealBracket zl zm * idealBracket zr zp) := by
  fin_cases e
  · -- the edge `0`, along the half-circles
    obtain ⟨zm, zp, zl, zr, hm, hp, hl, hr, d1, d2, d3, d4, hx⟩ :=
      exists_crossRatio_eq_of_pair isPleatedSurface_verticalPlane (e := (0 : Fin 3))
        (φ := 0) (φ' := 1) (k := 0) (k' := 0) (by decide) rfl rfl (isFaceLift_tileChart 0)
        (isFaceLift_smul_tileChart parabolicZero parabolicZero_mem 1)
        (fun y y' hy hy' h => tileChart_eq_of_mk_eq_halfCircle hy hy' h)
        hasIdealVertex_verticalPlane_tileChart_zero
        hasIdealVertex_verticalPlane_parabolicZero_smul_tileChart_one
        (by simp) (by simp) (by simp) (by simp) hne hk hk' hJ hJ' hadj
    refine ⟨zm, zp, zl, zr, hm, hp, hl, hr, d1, d2, d3, d4, ?_⟩
    rw [← hx]
    simp [idealBracket_coe_coe, idealBracket_infty_coe]
    norm_num
  · -- the edge `1`, along the vertical sides
    obtain ⟨zm, zp, zl, zr, hm, hp, hl, hr, d1, d2, d3, d4, hx⟩ :=
      exists_crossRatio_eq_of_pair isPleatedSurface_verticalPlane (e := (1 : Fin 3))
        (φ := 0) (φ' := 1) (k := 1) (k' := 2) (by decide) rfl rfl (isFaceLift_tileChart 0)
        (isFaceLift_smul_tileChart translation translation_mem 1)
        (fun y y' hy hy' h => tileChart_eq_of_mk_eq_vertical hy hy' h)
        hasIdealVertex_verticalPlane_tileChart_zero
        hasIdealVertex_verticalPlane_translation_smul_tileChart_one
        (by simp) (by simp) (by simp) (by simp) hne hk hk' hJ hJ' hadj
    refine ⟨zm, zp, zl, zr, hm, hp, hl, hr, d1, d2, d3, d4, ?_⟩
    rw [← hx]
    simp [idealBracket_coe_coe, idealBracket_coe_infty]
    norm_num
  · -- the edge `2`, along the imaginary axis
    obtain ⟨zm, zp, zl, zr, hm, hp, hl, hr, d1, d2, d3, d4, hx⟩ :=
      exists_crossRatio_eq_of_pair isPleatedSurface_verticalPlane (e := (2 : Fin 3))
        (φ := 0) (φ' := 1) (k := 2) (k' := 1) (by decide) rfl rfl (isFaceLift_tileChart 0)
        (isFaceLift_tileChart 1)
        (fun y y' hy hy' h => tileChart_eq_of_mk_eq_axis hy hy' h)
        hasIdealVertex_verticalPlane_tileChart_zero
        hasIdealVertex_verticalPlane_tileChart_one
        (by simp) (by simp) (by simp) (by simp) hne hk hk' hJ hJ' hadj
    refine ⟨zm, zp, zl, zr, hm, hp, hl, hr, d1, d2, d3, d4, ?_⟩
    rw [← hx]
    simp [idealBracket_coe_coe, idealBracket_coe_infty]

end Pleated

end Hyperbolic
