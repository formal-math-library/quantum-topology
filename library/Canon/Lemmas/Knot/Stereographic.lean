/-
Properties of the inverse stereographic projection `Knot.stereoInv : ℝ³ → S³`.
-/
import Canon.Knot.Stereographic
import Canon.Lemmas.Manifold.SphereCurve

/-!
# The inverse stereographic projection `ℝ³ → S³`

## Main results

* `Knot.stereoInv_apply`: the closed formula `x ↦ (2x, ‖x‖² - 1) / (‖x‖² + 1)`.
* `Knot.stereoProj`: the stereographic projection `y ↦ (y₀, y₁, y₂) / (1 - y₃)`, with
  `Knot.stereoProj_stereoInv` and `Knot.stereoInv_stereoProj`: the two maps are inverse to each
  other between `ℝ³` and the sphere minus the pole `(0, 0, 0, 1)`.
* `Knot.contMDiff_stereoInv`, `Knot.stereoInv_injective`, `Knot.mfderiv_stereoInv_injective`:
  `stereoInv` is a smooth injective immersion.
* `Knot.range_stereoInv`: its range is the complement of the pole; `Knot.isOpenEmbedding_stereoInv`:
  it is an open embedding.
* `Knot.stereoInv_eq_stereographic_symm`: it is the inverse of Mathlib's `stereographic` chart
  with pole `(0, 0, 0, 1)`, evaluated at the point `2 • (x₀, x₁, x₂, 0)` of the hyperplane
  orthogonal to the pole.
-/

open scoped Manifold ContDiff
open Metric

namespace Knot

/-- The square of the norm of a vector of `ℝ³` in coordinates. -/
theorem norm_sq_eq_sum_three (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- The square of the norm of a vector of `ℝ⁴` in coordinates. -/
theorem norm_sq_eq_sum_four (y : EuclideanSpace ℝ (Fin 4)) :
    ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]

/-- The vector `(2x, ‖x‖² - 1)` has norm `‖x‖² + 1`. -/
theorem norm_stereoVec (x : EuclideanSpace ℝ (Fin 3)) : ‖stereoVec x‖ = ‖x‖ ^ 2 + 1 := by
  have h : ‖stereoVec x‖ ^ 2 = (‖x‖ ^ 2 + 1) ^ 2 := by
    rw [norm_sq_eq_sum_four]
    simp only [stereoVec]
    have := norm_sq_eq_sum_three x
    simp
    nlinarith [this]
  have h1 : (0 : ℝ) ≤ ‖x‖ ^ 2 + 1 := by positivity
  exact (sq_eq_sq₀ (norm_nonneg _) h1).1 h

/-- The inverse stereographic projection of `x` is `(2x, ‖x‖² - 1) / (‖x‖² + 1)`. -/
theorem stereoInv_coe (x : EuclideanSpace ℝ (Fin 3)) :
    (stereoInv x : EuclideanSpace ℝ (Fin 4)) = (‖x‖ ^ 2 + 1)⁻¹ • stereoVec x := by
  simp [stereoInv, norm_stereoVec]

/-- The inverse stereographic projection in coordinates. -/
theorem stereoInv_apply (x : EuclideanSpace ℝ (Fin 3)) :
    (stereoInv x : EuclideanSpace ℝ (Fin 4)) =
      !₂[2 * x 0 / (‖x‖ ^ 2 + 1), 2 * x 1 / (‖x‖ ^ 2 + 1), 2 * x 2 / (‖x‖ ^ 2 + 1),
        (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1)] := by
  rw [stereoInv_coe]
  ext i
  fin_cases i <;> simp [stereoVec, div_eq_inv_mul]

/-- The origin of `ℝ³` goes to the point `(0, 0, 0, -1)` opposite to the pole. -/
theorem stereoInv_zero :
    (stereoInv 0 : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, 0, -1] := by
  rw [stereoInv_apply]
  ext i
  fin_cases i <;> simp

/-- The unit sphere of `ℝ³` is fixed: a unit vector `x` goes to `(x₀, x₁, x₂, 0)`. -/
theorem stereoInv_of_norm_eq_one {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1) :
    (stereoInv x : EuclideanSpace ℝ (Fin 4)) = !₂[x 0, x 1, x 2, 0] := by
  rw [stereoInv_apply, hx]
  ext i
  fin_cases i <;> simp <;> ring

/-- The last coordinate of a point in the image of `stereoInv` is not `1`: the image misses the
pole `(0, 0, 0, 1)`. -/
theorem stereoInv_apply_three_ne_one (x : EuclideanSpace ℝ (Fin 3)) :
    (stereoInv x : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1 := by
  have hpos : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  rw [stereoInv_apply]
  simp only [Matrix.cons_val]
  intro h
  rw [div_eq_one_iff_eq hpos.ne'] at h
  linarith

/-- The image of `stereoInv` misses the pole `(0, 0, 0, 1)`. -/
theorem stereoInv_ne_pole (x : EuclideanSpace ℝ (Fin 3)) :
    (stereoInv x : EuclideanSpace ℝ (Fin 4)) ≠ EuclideanSpace.single 3 1 := by
  intro h
  apply stereoInv_apply_three_ne_one x
  rw [h]
  simp

/-- The stereographic projection from the pole `(0, 0, 0, 1)`, as a map `ℝ⁴ → ℝ³`:
`y ↦ (y₀, y₁, y₂) / (1 - y₃)`.  It is meaningful on the points with `y₃ ≠ 1`. -/
noncomputable def stereoProj (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  (1 - y 3)⁻¹ • !₂[y 0, y 1, y 2]

/-- The stereographic projection is a left inverse of `stereoInv`. -/
theorem stereoProj_stereoInv (x : EuclideanSpace ℝ (Fin 3)) :
    stereoProj (stereoInv x : EuclideanSpace ℝ (Fin 4)) = x := by
  have hpos : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  rw [stereoInv_apply]
  ext i
  fin_cases i <;> simp [stereoProj] <;> field_simp <;> ring

/-- On the unit sphere minus the pole, `stereoInv` is a left inverse of the stereographic
projection. -/
theorem stereoInv_stereoProj {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ = 1) (h3 : y 3 ≠ 1) :
    (stereoInv (stereoProj y) : EuclideanSpace ℝ (Fin 4)) = y := by
  have hy2 : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 = 1 := by
    rw [← norm_sq_eq_sum_four, hy, one_pow]
  have h1 : (1 : ℝ) - y 3 ≠ 0 := sub_ne_zero.2 (Ne.symm h3)
  have hn : ‖stereoProj y‖ ^ 2 = (1 + y 3) / (1 - y 3) := by
    rw [norm_sq_eq_sum_three]
    simp only [stereoProj, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    field_simp
    linear_combination hy2
  have hs : (1 + y 3) / (1 - y 3) + 1 = 2 / (1 - y 3) := by
    field_simp
    ring
  rw [stereoInv_apply, hn, hs]
  ext i
  fin_cases i
  · simp [stereoProj]
    field_simp
  · simp [stereoProj]
    field_simp
  · simp [stereoProj]
    field_simp
  · simp
    field_simp
    ring

/-- The inverse stereographic projection is injective. -/
theorem stereoInv_injective : Function.Injective stereoInv := by
  intro x y h
  rw [← stereoProj_stereoInv x, ← stereoProj_stereoInv y, h]

/-- The range of the inverse stereographic projection is the sphere minus the pole
`(0, 0, 0, 1)`. -/
theorem range_stereoInv :
    Set.range stereoInv =
      {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (y : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact stereoInv_apply_three_ne_one x
  · intro h
    exact ⟨stereoProj y, Subtype.ext (stereoInv_stereoProj (by simp) h)⟩

/-- The map `x ↦ (2x, ‖x‖² - 1)` is smooth. -/
theorem contDiff_stereoVec : ContDiff ℝ ∞ stereoVec := by
  rw [contDiff_euclidean]
  intro i
  have hc : ∀ j : Fin 3, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x j :=
    fun j => contDiff_euclidean.1 contDiff_id j
  fin_cases i
  · exact contDiff_const.mul (hc 0)
  · exact contDiff_const.mul (hc 1)
  · exact contDiff_const.mul (hc 2)
  · exact (contDiff_norm_sq ℝ).sub contDiff_const

/-- The inverse stereographic projection is smooth as a map into `ℝ⁴`. -/
theorem contDiff_coe_stereoInv :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => (stereoInv x : EuclideanSpace ℝ (Fin 4)) := by
  have h : (fun x : EuclideanSpace ℝ (Fin 3) => (stereoInv x : EuclideanSpace ℝ (Fin 4))) =
      fun x => (‖x‖ ^ 2 + 1)⁻¹ • stereoVec x := funext stereoInv_coe
  rw [h]
  have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => (‖x‖ ^ 2 + 1)⁻¹ := by
    refine ((contDiff_norm_sq ℝ).add contDiff_const).inv fun x => ?_
    positivity
  exact h1.smul contDiff_stereoVec

/-- The inverse stereographic projection is a smooth map from `ℝ³` to the manifold `S³`. -/
theorem contMDiff_stereoInv : ContMDiff (𝓡 3) (𝓡 3) ∞ stereoInv := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact ContMDiff.codRestrict_sphere (contMDiff_iff_contDiff.2 contDiff_coe_stereoInv)
    (fun x => (stereoInv x).2)

/-- The inverse stereographic projection is continuous. -/
theorem continuous_stereoInv : Continuous stereoInv := contMDiff_stereoInv.continuous

/-- The stereographic projection `y ↦ (y₀, y₁, y₂) / (1 - y₃)` is differentiable at every point
of `ℝ⁴` with `y₃ ≠ 1`. -/
theorem differentiableAt_stereoProj {y : EuclideanSpace ℝ (Fin 4)} (hy : y 3 ≠ 1) :
    DifferentiableAt ℝ stereoProj y := by
  have hc : ∀ j : Fin 4, DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 4) => z j) y :=
    fun j => differentiableAt_euclidean.1 differentiableAt_id j
  have h1 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 4) => (1 - z 3)⁻¹) y :=
    ((differentiableAt_const _).sub (hc 3)).inv (sub_ne_zero.2 (Ne.symm hy))
  have h2 : DifferentiableAt ℝ
      (fun z : EuclideanSpace ℝ (Fin 4) => (!₂[z 0, z 1, z 2] : EuclideanSpace ℝ (Fin 3))) y := by
    rw [differentiableAt_euclidean]
    intro i
    fin_cases i
    · exact hc 0
    · exact hc 1
    · exact hc 2
  exact h1.smul h2

/-- The derivative of the inverse stereographic projection, as a map into `ℝ⁴`, is injective. -/
theorem fderiv_coe_stereoInv_injective (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (fderiv ℝ
      (fun x : EuclideanSpace ℝ (Fin 3) => (stereoInv x : EuclideanSpace ℝ (Fin 4))) x) := by
  have hg : DifferentiableAt ℝ
      (fun x : EuclideanSpace ℝ (Fin 3) => (stereoInv x : EuclideanSpace ℝ (Fin 4))) x :=
    contDiff_coe_stereoInv.differentiable (by simp) x
  have hp : DifferentiableAt ℝ stereoProj (stereoInv x : EuclideanSpace ℝ (Fin 4)) :=
    differentiableAt_stereoProj (stereoInv_apply_three_ne_one x)
  have hid : stereoProj ∘
      (fun x : EuclideanSpace ℝ (Fin 3) => (stereoInv x : EuclideanSpace ℝ (Fin 4))) = id :=
    funext stereoProj_stereoInv
  have hchain : (fderiv ℝ stereoProj (stereoInv x : EuclideanSpace ℝ (Fin 4))).comp
      (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) => (stereoInv x : EuclideanSpace ℝ (Fin 4))) x)
        = ContinuousLinearMap.id ℝ _ := by
    rw [← fderiv_comp x hp hg, hid]
    exact fderiv_id
  intro v w hvw
  have h2 := congrArg (fderiv ℝ stereoProj (stereoInv x : EuclideanSpace ℝ (Fin 4))) hvw
  have h3 : ∀ u, (fderiv ℝ stereoProj (stereoInv x : EuclideanSpace ℝ (Fin 4)))
      (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) => (stereoInv x : EuclideanSpace ℝ (Fin 4))) x u)
        = u := fun u => DFunLike.congr_fun hchain u
  exact (h3 v).symm.trans (h2.trans (h3 w))

/-- The inverse stereographic projection is an immersion: its differential is injective at every
point. -/
theorem mfderiv_stereoInv_injective (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) stereoInv x) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hσ : MDifferentiableAt (𝓡 3) (𝓡 3) stereoInv x :=
    contMDiff_stereoInv.mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
      (stereoInv x) :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp)
  have hcomp : mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (Subtype.val ∘ stereoInv) x =
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Subtype.val (stereoInv x)).comp
        (mfderiv (𝓡 3) (𝓡 3) stereoInv x) :=
    mfderiv_comp x hval hσ
  intro v w hvw
  apply fderiv_coe_stereoInv_injective x
  have h1 : fderiv ℝ (Subtype.val ∘ stereoInv) x v = fderiv ℝ (Subtype.val ∘ stereoInv) x w := by
    rw [← mfderiv_eq_fderiv, hcomp]
    exact congrArg (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Subtype.val (stereoInv x)) hvw
  exact h1

/-- The inverse stereographic projection is an open map. -/
theorem isOpenMap_stereoInv : IsOpenMap stereoInv := by
  intro U hU
  have hset : stereoInv '' U =
      {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (y : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1} ∩
        (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          stereoProj (y : EuclideanSpace ℝ (Fin 4))) ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨stereoInv_apply_three_ne_one x, ?_⟩
      simp only [Set.mem_preimage, stereoProj_stereoInv]
      exact hx
    · rintro ⟨h3, hy⟩
      exact ⟨stereoProj y, hy, Subtype.ext (stereoInv_stereoProj (by simp) h3)⟩
  rw [hset]
  have hc : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (y : EuclideanSpace ℝ (Fin 4)) 3 :=
    (EuclideanSpace.proj (3 : Fin 4)).continuous.comp continuous_subtype_val
  refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_ne_fun hc continuous_const) hU
  intro y hy
  exact ((differentiableAt_stereoProj hy).continuousAt.comp
    continuous_subtype_val.continuousAt).continuousWithinAt

/-- The inverse stereographic projection is an open embedding of `ℝ³` into `S³`. -/
theorem isOpenEmbedding_stereoInv : Topology.IsOpenEmbedding stereoInv :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_stereoInv
    stereoInv_injective isOpenMap_stereoInv

/-- The point `2 • (x₀, x₁, x₂, 0)` lies in the hyperplane orthogonal to the pole. -/
theorem two_smul_mem_orthogonal_pole (x : EuclideanSpace ℝ (Fin 3)) :
    (2 : ℝ) • (!₂[x 0, x 1, x 2, 0] : EuclideanSpace ℝ (Fin 4)) ∈
      (Submodule.span ℝ {(EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4))})ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, EuclideanSpace.inner_single_left]
  simp

/-- The map `stereoInv` is the inverse of Mathlib's stereographic projection from the pole
`(0, 0, 0, 1)`, evaluated at the point `2 • (x₀, x₁, x₂, 0)` of the hyperplane orthogonal to the
pole (Mathlib projects onto the hyperplane through the antipode of the pole, scaled by `2`). -/
theorem stereoInv_eq_stereographic_symm (x : EuclideanSpace ℝ (Fin 3))
    (hv : ‖(EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4))‖ = 1) :
    stereoInv x =
      (stereographic hv).symm ⟨(2 : ℝ) • !₂[x 0, x 1, x 2, 0], two_smul_mem_orthogonal_pole x⟩ := by
  apply Subtype.ext
  have hpos : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  have hn : ‖(2 : ℝ) • (!₂[x 0, x 1, x 2, 0] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
    rw [norm_sq_eq_sum_four, norm_sq_eq_sum_three]
    simp
    ring
  change _ = (stereoInvFun hv _ : EuclideanSpace ℝ (Fin 4))
  rw [stereoInvFun_apply, stereoInv_apply]
  simp only [Submodule.coe_norm, hn]
  ext i
  fin_cases i
  · simp
    field_simp
  · simp
    field_simp
  · simp
    field_simp
  · simp
    field_simp

end Knot
