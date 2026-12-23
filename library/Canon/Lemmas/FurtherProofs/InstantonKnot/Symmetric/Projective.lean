/-
The infinitesimal data of spheres and of complex projective spaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Symmetric.MovingFrame
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Spheres and complex projective spaces as symmetric spaces

Let `u` be a unit vector of a real or complex space.  The infinitesimal isometries which move `u`
towards orthogonal vectors and those which keep the line through `u` are the infinitesimal data of a
sphere or of a complex projective space.

## Main definitions

* `FurtherProofs.InstantonKnot.ProjectiveBasis`: a unit vector and a basis of its complement.
* `FurtherProofs.InstantonKnot.shear`: the infinitesimal rotations.
* `FurtherProofs.InstantonKnot.lineIsotropy`: the isotropies.
* `FurtherProofs.InstantonKnot.ProjectiveBasis.toSymmetricAlgebra`: the data of the symmetric
  space.

## Main result

* `FurtherProofs.InstantonKnot.ProjectiveBasis.coord_lie_lie`: the curvature.
-/

open scoped InnerProductSpace
open RCLike

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A unit vector `point` of a space over `𝕜` and an orthonormal real basis of its orthogonal
complement. -/
structure ProjectiveBasis (𝕜 : Type*) [RCLike 𝕜] (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace 𝕜 W] [NormedSpace ℝ W] (n : ℕ) where
  /-- The unit vector. -/
  point : W
  /-- The basis of the complement. -/
  vec : Fin n → W
  norm_point : ‖point‖ = 1
  inner_point_vec (i : Fin n) : ⟪point, vec i⟫_𝕜 = 0
  re_inner_vec (i j : Fin n) : re ⟪vec i, vec j⟫_𝕜 = if i = j then 1 else 0
  eq_sum {w : W} (hw : ⟪point, w⟫_𝕜 = 0) : w = ∑ m, re ⟪vec m, w⟫_𝕜 • vec m

variable {𝕜 : Type*} [RCLike 𝕜] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  [NormedSpace ℝ W] [IsScalarTower ℝ 𝕜 W]

/-- The infinitesimal rotation which moves `u` towards a vector. -/
def shear (𝕜 : Type*) [RCLike 𝕜] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
    [NormedSpace ℝ W] [IsScalarTower ℝ 𝕜 W] (u : W) : W →ₗ[ℝ] W →L[ℝ] W where
  toFun b := ((innerSL 𝕜 u).smulRight b - (innerSL 𝕜 b).smulRight u).restrictScalars ℝ
  map_add' b b' := by
    ext w
    show ⟪u, w⟫_𝕜 • (b + b') - ⟪b + b', w⟫_𝕜 • u =
      (⟪u, w⟫_𝕜 • b - ⟪b, w⟫_𝕜 • u) + (⟪u, w⟫_𝕜 • b' - ⟪b', w⟫_𝕜 • u)
    rw [inner_add_left]
    module
  map_smul' r b := by
    ext w
    show ⟪u, w⟫_𝕜 • (r • b) - ⟪r • b, w⟫_𝕜 • u = r • (⟪u, w⟫_𝕜 • b - ⟪b, w⟫_𝕜 • u)
    rw [real_smul_eq_coe_smul (K := 𝕜) r b, inner_smul_left, conj_ofReal,
      real_smul_eq_coe_smul (K := 𝕜) r (_ - _)]
    module

theorem shear_apply (u b w : W) : shear 𝕜 u b w = ⟪u, w⟫_𝕜 • b - ⟪b, w⟫_𝕜 • u := rfl

/-- The infinitesimal unitary maps which keep the line through `u`. -/
def lineIsotropy (𝕜 : Type*) [RCLike 𝕜] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
    [NormedSpace ℝ W] [IsScalarTower ℝ 𝕜 W] (u : W) : Submodule ℝ (W →L[ℝ] W) where
  carrier := {f | (∀ (c : 𝕜) w, f (c • w) = c • f w) ∧ (∀ v w, ⟪f v, w⟫_𝕜 + ⟪v, f w⟫_𝕜 = 0) ∧
    ∃ c : 𝕜, f u = c • u}
  add_mem' := by
    rintro f g ⟨h1, h2, c, hc⟩ ⟨h1', h2', c', hc'⟩
    refine ⟨fun c w => ?_, fun v w => ?_, c + c', ?_⟩
    · simp [h1, h1']
    · simp only [add_apply, inner_add_left, inner_add_right]
      linear_combination h2 v w + h2' v w
    · simp [hc, hc', add_smul]
  zero_mem' := ⟨by simp, by simp, 0, by simp⟩
  smul_mem' := by
    rintro r f ⟨h1, h2, c, hc⟩
    have hr (w : W) : (r • f) w = (r : 𝕜) • f w := real_smul_eq_coe_smul r (f w)
    refine ⟨fun c w => ?_, fun v w => ?_, (r : 𝕜) * c, ?_⟩
    · rw [hr, hr, h1, smul_comm]
    · rw [hr, hr, inner_smul_left, inner_smul_right, conj_ofReal, ← mul_add, h2, mul_zero]
    · rw [hr, hc, mul_smul]

omit [IsScalarTower ℝ 𝕜 W] in
/-- An infinitesimal unitary map multiplies the vector of an invariant line by an imaginary
number. -/
theorem conj_eq_neg_of_apply_eq_smul {u : W} (hu : ‖u‖ = 1) {f : W →L[ℝ] W}
    (hf : ∀ v w, ⟪f v, w⟫_𝕜 + ⟪v, f w⟫_𝕜 = 0) {c : 𝕜} (hc : f u = c • u) :
    (starRingEnd 𝕜) c = -c := by
  have h1 : ⟪u, u⟫_𝕜 = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu]
    simp
  have h := hf u u
  rw [hc, inner_smul_left, inner_smul_right, h1, mul_one, mul_one] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Isotropies rotate the infinitesimal rotations. -/
theorem lie_shear {u : W} (hu : ‖u‖ = 1) {f : W →L[ℝ] W} (h1 : ∀ (c : 𝕜) w, f (c • w) = c • f w)
    (hf : ∀ v w, ⟪f v, w⟫_𝕜 + ⟪v, f w⟫_𝕜 = 0) {c : 𝕜} (hc : f u = c • u) (b : W) :
    ⁅f, shear 𝕜 u b⁆ = shear 𝕜 u (f b - c • b) := by
  ext w
  have h2 : ⟪u, f w⟫_𝕜 = c * ⟪u, w⟫_𝕜 := by
    have h := hf u w
    rw [hc, inner_smul_left, conj_eq_neg_of_apply_eq_smul hu hf hc] at h
    linear_combination h
  have h3 : ⟪b, f w⟫_𝕜 = -⟪f b, w⟫_𝕜 := by linear_combination hf b w
  have h4 : ⟪f b - c • b, w⟫_𝕜 = ⟪f b, w⟫_𝕜 + c * ⟪b, w⟫_𝕜 := by
    rw [inner_sub_left, inner_smul_left, conj_eq_neg_of_apply_eq_smul hu hf hc]
    ring
  rw [Ring.lie_def]
  show f (shear 𝕜 u b w) - shear 𝕜 u b (f w) = _
  rw [shear_apply, shear_apply, shear_apply, h2, h3, h4, map_sub, h1, h1, hc]
  module

namespace ProjectiveBasis

variable {n : ℕ} (B : ProjectiveBasis 𝕜 W n)

omit [IsScalarTower ℝ 𝕜 W] in
theorem inner_vec_point (i : Fin n) : ⟪B.vec i, B.point⟫_𝕜 = 0 := by
  rw [← inner_conj_symm, B.inner_point_vec, map_zero]

omit [IsScalarTower ℝ 𝕜 W] in
theorem inner_point_point : ⟪B.point, B.point⟫_𝕜 = 1 := by
  rw [inner_self_eq_norm_sq_to_K, B.norm_point]
  simp

theorem shear_point (b : W) (hb : ⟪b, B.point⟫_𝕜 = 0) : shear 𝕜 B.point b B.point = b := by
  rw [shear_apply, B.inner_point_point, hb, one_smul, zero_smul, sub_zero]

/-- The commutators of infinitesimal rotations. -/
theorem lie_shear_shear_apply (i j : Fin n) (w : W) :
    ⁅shear 𝕜 B.point (B.vec i), shear 𝕜 B.point (B.vec j)⁆ w =
      ⟪B.vec i, w⟫_𝕜 • B.vec j - ⟪B.vec j, w⟫_𝕜 • B.vec i +
        ((⟪B.vec j, B.vec i⟫_𝕜 - ⟪B.vec i, B.vec j⟫_𝕜) * ⟪B.point, w⟫_𝕜) • B.point := by
  rw [Ring.lie_def]
  show shear 𝕜 B.point (B.vec i) (shear 𝕜 B.point (B.vec j) w) -
    shear 𝕜 B.point (B.vec j) (shear 𝕜 B.point (B.vec i) w) = _
  simp only [shear_apply, inner_sub_right, inner_smul_right, B.inner_point_vec, B.inner_vec_point,
    B.inner_point_point]
  module

/-- The coefficient of an infinitesimal rotation which moves the point towards a basis vector. -/
def coord (m : Fin n) : (W →L[ℝ] W) →L[ℝ] ℝ :=
  (reCLM.comp ((innerSL 𝕜 (B.vec m)).restrictScalars ℝ)).comp
    (ContinuousLinearMap.apply ℝ W B.point)

theorem coord_apply (m : Fin n) (f : W →L[ℝ] W) : B.coord m f = re ⟪B.vec m, f B.point⟫_𝕜 := rfl

/-- The commutator of an isotropy and of an infinitesimal rotation. -/
theorem lie_shear_vec {f : W →L[ℝ] W} (hf : f ∈ lineIsotropy 𝕜 B.point) {c : 𝕜}
    (hc : f B.point = c • B.point) (j : Fin n) :
    ⁅f, shear 𝕜 B.point (B.vec j)⁆ = shear 𝕜 B.point (f (B.vec j) - c • B.vec j) ∧
      ⟪B.point, f (B.vec j) - c • B.vec j⟫_𝕜 = 0 ∧
      ∀ m, B.coord m ⁅f, shear 𝕜 B.point (B.vec j)⁆ =
        re ⟪B.vec m, f (B.vec j) - c • B.vec j⟫_𝕜 := by
  obtain ⟨h1, h2, -⟩ := hf
  have h := h2 B.point (B.vec j)
  rw [hc, inner_smul_left, B.inner_point_vec, mul_zero, zero_add] at h
  have h3 : ⟪B.point, f (B.vec j) - c • B.vec j⟫_𝕜 = 0 := by
    rw [inner_sub_right, inner_smul_right, B.inner_point_vec, h, mul_zero, sub_zero]
  have h4 := lie_shear B.norm_point h1 h2 hc (B.vec j)
  refine ⟨h4, h3, fun m => ?_⟩
  rw [h4, coord_apply, B.shear_point _ (by rw [← inner_conj_symm, h3, map_zero])]

/-- **Spheres and complex projective spaces are symmetric.** -/
def toSymmetricAlgebra : SymmetricAlgebra (W →L[ℝ] W) n where
  vec i := shear 𝕜 B.point (B.vec i)
  isotropy := lineIsotropy 𝕜 B.point
  coord := B.coord
  coord_vec i m := by
    rw [coord_apply, B.shear_point _ (B.inner_vec_point i), B.re_inner_vec]
    simp only [eq_comm]
  coord_isotropy := by
    rintro f ⟨-, -, c, hc⟩ m
    rw [coord_apply, hc, inner_smul_right, B.inner_vec_point, mul_zero, map_zero]
  lie_vec i j := by
    refine ⟨fun c w => ?_, fun v w => ?_, ⟪B.vec j, B.vec i⟫_𝕜 - ⟪B.vec i, B.vec j⟫_𝕜, ?_⟩
    · simp only [lie_shear_shear_apply, inner_smul_right]
      module
    · simp only [lie_shear_shear_apply, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, map_sub, map_mul, inner_conj_symm]
      ring
    · rw [lie_shear_shear_apply, B.inner_vec_point, B.inner_vec_point, B.inner_point_point]
      module
  lie_isotropy := by
    rintro f g ⟨h1, h2, c, hc⟩ ⟨h1', h2', c', hc'⟩
    have h (w : W) : ⁅f, g⁆ w = f (g w) - g (f w) := rfl
    refine ⟨fun c w => ?_, fun v w => ?_, 0, ?_⟩
    · rw [h, h, h1', h1, h1, h1', smul_sub]
    · rw [h, h, inner_sub_left, inner_sub_right]
      linear_combination h2 (g v) w - h2' (f v) w + h2 v (g w) - h2' v (f w)
    · rw [h, hc, hc', h1, h1', hc, hc', smul_smul, smul_smul, mul_comm, sub_self, zero_smul]
  lie_isotropy_vec {f} hf j := by
    obtain ⟨c, hc⟩ := hf.2.2
    obtain ⟨h1, h2, h3⟩ := B.lie_shear_vec hf hc j
    simp only [h3]
    rw [h1]
    conv_lhs => rw [B.eq_sum h2, map_sum]
    exact Finset.sum_congr rfl fun m _ => map_smul _ _ _
  coord_lie_vec {f} hf j m := by
    obtain ⟨c, hc⟩ := hf.2.2
    have h1 := hf.2.1 (B.vec m) (B.vec j)
    have h2 := conj_eq_neg_of_apply_eq_smul B.norm_point hf.2.1 hc
    have h3 : ⟪f (B.vec m) - c • B.vec m, B.vec j⟫_𝕜 =
        -⟪B.vec m, f (B.vec j) - c • B.vec j⟫_𝕜 := by
      rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h2]
      linear_combination h1
    rw [(B.lie_shear_vec hf hc j).2.2, (B.lie_shear_vec hf hc m).2.2, ← inner_conj_symm (B.vec j),
      conj_re, h3, map_neg, neg_neg]

/-- The double commutators of infinitesimal rotations. -/
theorem coord_lie_lie (i j l m : Fin n) : B.coord m ⁅⁅shear 𝕜 B.point (B.vec i),
    shear 𝕜 B.point (B.vec j)⁆, shear 𝕜 B.point (B.vec l)⁆ =
      re ⟪B.vec m, ⟪B.vec i, B.vec l⟫_𝕜 • B.vec j - ⟪B.vec j, B.vec l⟫_𝕜 • B.vec i -
        (⟪B.vec j, B.vec i⟫_𝕜 - ⟪B.vec i, B.vec j⟫_𝕜) • B.vec l⟫_𝕜 := by
  have hc : ⁅shear 𝕜 B.point (B.vec i), shear 𝕜 B.point (B.vec j)⁆ B.point =
      (⟪B.vec j, B.vec i⟫_𝕜 - ⟪B.vec i, B.vec j⟫_𝕜) • B.point := by
    rw [lie_shear_shear_apply, B.inner_vec_point, B.inner_vec_point, B.inner_point_point]
    module
  have h : ⁅shear 𝕜 B.point (B.vec i), shear 𝕜 B.point (B.vec j)⁆ ∈ lineIsotropy 𝕜 B.point :=
    B.toSymmetricAlgebra.lie_vec i j
  rw [(B.lie_shear_vec h hc l).2.2 m, lie_shear_shear_apply, B.inner_point_vec, mul_zero, zero_smul,
    add_zero]

end ProjectiveBasis

end FurtherProofs.InstantonKnot
