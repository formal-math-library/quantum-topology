/-
The four-sphere as a Riemannian manifold in frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Symmetric.Cover
import Canon.Lemmas.FurtherProofs.InstantonKnot.Symmetric.TurnTo
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The four-sphere

The rotation which carries a pole to a given point of the unit sphere of `ℝ⁵` is smooth off the
other pole.  So the two poles give the sphere as a symmetric space.

## Main definition

* `FurtherProofs.InstantonKnot.sphereCover`: the rotations.
-/

open scoped InnerProductSpace Manifold ContDiff
open RCLike Set Manifold Module Metric

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The space which contains the sphere. -/
private abbrev Five : Type := EuclideanSpace ℝ (Fin 5)

/-- The north pole and the basis of its orthogonal complement. -/
def sphereBasis : ProjectiveBasis ℝ (EuclideanSpace ℝ (Fin 5)) 4 where
  point := EuclideanSpace.single 0 1
  vec i := EuclideanSpace.single i.succ 1
  norm_point := by simp
  inner_point_vec i := by simp [EuclideanSpace.inner_single_left]
  re_inner_vec i j := by
    simp [EuclideanSpace.inner_single_left]
  eq_sum {w} hw := by
    have h0 : w 0 = 0 := by simpa [EuclideanSpace.inner_single_left] using hw
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [h0]
    · simp [EuclideanSpace.inner_single_left, Pi.single_apply]

private theorem det_reflection {w : Five} (hw : w ≠ 0) :
    LinearMap.det (ℝ ∙ w).reflection.toLinearEquiv.toLinearMap = 1 := by
  have : Fact (finrank ℝ Five = 4 + 1) := ⟨by simp⟩
  have h1 := (ℝ ∙ w).det_reflection
  rw [Submodule.finrank_orthogonal_span_singleton (n := 4) hw] at h1
  exact h1.trans (by norm_num)

/-- The rotation of a pole to a point of the sphere has determinant one. -/
private theorem det_turnTo {a b : Five} (ha : a ≠ 0) (hb : a + b ≠ 0) :
    LinearMap.det (turnTo ℝ a b).toLinearEquiv.toLinearMap = 1 := by
  have h1 : (turnTo ℝ a b).toLinearEquiv.toLinearMap =
      (ℝ ∙ (a + b)).reflection.toLinearEquiv.toLinearMap ∘ₗ
        (ℝ ∙ a).reflection.toLinearEquiv.toLinearMap := rfl
  rw [h1, LinearMap.det_comp, det_reflection ha, det_reflection hb, one_mul]

/-- A rotation which fixes the pole rotates its complement. -/
private theorem det_eq (f : Five ≃ₗᵢ[ℝ] Five) (hf : f sphereBasis.point = sphereBasis.point) :
    Matrix.det (Matrix.of fun i j => re ⟪sphereBasis.vec j, f (sphereBasis.vec i)⟫_ℝ) =
      LinearMap.det f.toLinearEquiv.toLinearMap := by
  set b := (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis with hb
  have h1 (i j : Fin 5) : LinearMap.toMatrix b b f.toLinearEquiv.toLinearMap i j =
      f (EuclideanSpace.single j 1) i := by
    simp [LinearMap.toMatrix_apply, hb]
  have h2 (i : Fin 4) : LinearMap.toMatrix b b f.toLinearEquiv.toLinearMap i.succ 0 = 0 := by
    rw [h1]
    have h3 : f (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := hf
    rw [h3]
    simp
  have h3 : LinearMap.toMatrix b b f.toLinearEquiv.toLinearMap 0 0 = 1 := by
    rw [h1]
    have h3 : f (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := hf
    rw [h3]
    simp
  have h4 : (LinearMap.toMatrix b b f.toLinearEquiv.toLinearMap).det =
      ((LinearMap.toMatrix b b f.toLinearEquiv.toLinearMap).submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp [h2, h3]
  rw [← LinearMap.det_toMatrix b, h4, ← Matrix.det_transpose]
  congr 1
  ext i j
  simp [h1, sphereBasis, EuclideanSpace.inner_single_left]

/-- A rotation of the north pole to one of the two poles. -/
private def toPole : Bool → Five ≃ₗᵢ[ℝ] Five
  | true => .refl ℝ Five
  | false => (ℝ ∙ sphereBasis.vec 0).reflection

private theorem norm_toPole (k : Bool) : ‖toPole k sphereBasis.point‖ = 1 :=
  ((toPole k).norm_map _).trans sphereBasis.norm_point

private theorem toPole_false : toPole false sphereBasis.point = -sphereBasis.point := by
  refine Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg ?_
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  exact sphereBasis.inner_vec_point 0

private theorem det_toPole (k : Bool) :
    LinearMap.det (toPole k).toLinearEquiv.toLinearMap = 1 := by
  cases k
  · exact det_reflection fun h => by simpa [h] using sphereBasis.re_inner_vec 0 0
  · exact LinearMap.det_id

/-- The points which are not opposite to a pole. -/
private def sphereSource (k : Bool) : Set (sphere (0 : Five) 1) :=
  {x | toPole k sphereBasis.point + x ≠ 0}

/-- The rotation of the north pole to a point of the sphere, through one of the poles. -/
private def sphereLift (k : Bool) (x : sphere (0 : Five) 1) : Five ≃ₗᵢ[ℝ] Five :=
  (toPole k).trans (turnTo ℝ (toPole k sphereBasis.point) x)

private theorem sphereLift_point {k : Bool} {x : sphere (0 : Five) 1} (hx : x ∈ sphereSource k) :
    sphereLift k x sphereBasis.point = x := by
  rw [sphereLift, LinearIsometryEquiv.trans_apply]
  exact turnTo_apply_self (norm_toPole k) (norm_eq_of_mem_sphere x) (by simp) hx

private theorem det_sphereLift {k : Bool} {x : sphere (0 : Five) 1} (hx : x ∈ sphereSource k) :
    LinearMap.det (sphereLift k x).toLinearEquiv.toLinearMap = 1 := by
  have h1 : (sphereLift k x).toLinearEquiv.toLinearMap =
      (turnTo ℝ (toPole k sphereBasis.point) (x : Five)).toLinearEquiv.toLinearMap ∘ₗ
        (toPole k).toLinearEquiv.toLinearMap := rfl
  rw [h1, LinearMap.det_comp, det_toPole, mul_one]
  exact det_turnTo (norm_ne_zero_iff.1 (by rw [norm_toPole]; exact one_ne_zero)) hx

private theorem contMDiff_coe (n : ℕ) : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
    ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) :=
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  contMDiff_coe_sphere (n := n)

/-- The derivative of the inclusion of the sphere is never a multiple of the point. -/
private theorem eq_zero_of_mfderiv {n : ℕ} {x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    {v : TangentSpace (𝓡 n) x} {c : ℝ} (h : mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) x v =
        c • (x : EuclideanSpace ℝ (Fin (n + 1)))) : v = 0 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have h1 := range_mvfderiv_subtypeVal (n := n) x
  have h2 : c • (x : EuclideanSpace ℝ (Fin (n + 1))) ∈
      (ℝ ∙ (x : EuclideanSpace ℝ (Fin (n + 1))))ᗮ := h1 ▸ ⟨v, h⟩
  have h3 : c = 0 := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_smul_right,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere] at h2
    simpa using h2
  rw [h3, zero_smul] at h
  exact injective_mvfderiv_subtypeVal_sphere (n := n) x (h.trans (map_zero _).symm)

private theorem exists_mem_sphereSource (x : sphere (0 : Five) 1) : ∃ k, x ∈ sphereSource k := by
  by_contra! h
  have h1 : sphereBasis.point + (x : Five) = 0 := not_not.1 (h true)
  have h2 : toPole false sphereBasis.point + (x : Five) = 0 := not_not.1 (h false)
  rw [toPole_false, neg_add_eq_zero] at h2
  have h3 : (2 : ℝ) • (x : Five) = 0 := by
    rw [h2] at h1
    rwa [two_smul]
  exact ne_zero_of_mem_unit_sphere x ((smul_eq_zero_iff_right two_ne_zero).1 h3)

private theorem isOpen_sphereSource (k : Bool) : IsOpen (sphereSource k) :=
  isOpen_ne_fun (by fun_prop) continuous_const

private theorem eq_zero_of_sphereLift {k : Bool} {x : sphere (0 : Five) 1} (hx : x ∈ sphereSource k)
    {v : TangentSpace (𝓡 4) x} {c : ℝ}
    (h : mfderiv (𝓡 4) 𝓘(ℝ, Five) (fun y => sphereLift k y sphereBasis.point) x v =
      c • sphereLift k x sphereBasis.point) : v = 0 := by
  have h1 : (fun y => sphereLift k y sphereBasis.point) =ᶠ[nhds x] fun y => (y : Five) := by
    filter_upwards [(isOpen_sphereSource k).mem_nhds hx] with y hy using sphereLift_point hy
  rw [h1.mfderiv_eq, sphereLift_point hx] at h
  exact eq_zero_of_mfderiv (n := 4) h

private theorem det_sphereLift_nonneg {k l : Bool} {x : sphere (0 : Five) 1}
    (hk : x ∈ sphereSource k) (hl : x ∈ sphereSource l) {c : ℝ}
    (h : sphereLift k x sphereBasis.point = c • sphereLift l x sphereBasis.point) :
    0 ≤ Matrix.det (Matrix.of fun i j => re ⟪sphereBasis.vec j,
      (starRingEnd ℝ) c • (sphereLift l x).symm (sphereLift k x (sphereBasis.vec i))⟫_ℝ) := by
  rw [sphereLift_point hk, sphereLift_point hl] at h
  have hc : c = 1 := (smul_left_injective ℝ (ne_zero_of_mem_unit_sphere x)
    (show (1 : ℝ) • (x : Five) = c • (x : Five) by rw [one_smul, ← h])).symm
  have h1 : ((sphereLift k x).trans (sphereLift l x).symm) sphereBasis.point =
      sphereBasis.point := by
    rw [LinearIsometryEquiv.trans_apply, sphereLift_point hk, ← sphereLift_point hl,
      LinearIsometryEquiv.symm_apply_apply]
  have h2 := det_eq _ h1
  have h3 : LinearMap.det ((sphereLift k x).trans (sphereLift l x).symm).toLinearEquiv.toLinearMap *
      LinearMap.det (sphereLift l x).toLinearEquiv.toLinearMap =
        LinearMap.det (sphereLift k x).toLinearEquiv.toLinearMap := by
    rw [mul_comm, ← LinearMap.det_comp]
    congr 1
    ext v
    simp
  rw [det_sphereLift hk, det_sphereLift hl, mul_one] at h3
  rw [h3] at h2
  simp only [hc, map_one, one_smul]
  exact zero_le_one.trans_eq h2.symm

/-- **The four-sphere** as a symmetric space. -/
def sphereCover : ProjectiveCover sphereBasis (𝓡 4) (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) where
  Index := Bool
  countable_index := inferInstance
  source := sphereSource
  isOpen_source := isOpen_sphereSource
  exists_mem_source := exists_mem_sphereSource
  lift := sphereLift
  contMDiffOn_lift k w x hx := by
    have h1 := contMDiffAt_turnTo (𝕜 := ℝ) (a := toPole k sphereBasis.point) (contMDiff_coe 4 x) hx
    exact (h1 (toPole k w)).contMDiffWithinAt
  eq_zero := eq_zero_of_sphereLift
  exists_smul {k l x} hk hl := ⟨1, by rw [sphereLift_point hk, sphereLift_point hl, one_smul]⟩
  det_nonneg := det_sphereLift_nonneg

end FurtherProofs.InstantonKnot
