/-
Tangent vectors of round spheres and derivatives of diffeomorphisms of a normed space: the
calculus behind the tests of wirings of a 3-ball into a 3-ball.
-/
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Tangent vectors of spheres and diffeomorphisms

* `Knot.BallCurve.mem_tangentConeAt_sphere_iff`: the tangent cone of a round sphere at one of its
  points consists of the vectors orthogonal to the radius.
* `Knot.BallCurve.fderiv_mem_tangentConeAt_image_iff`: the derivative of a diffeomorphism carries
  the tangent cone of a set onto the tangent cone of its image.
* `Knot.BallCurve.image_interior_diffeomorph`, `Knot.BallCurve.image_frontier_diffeomorph`: a
  diffeomorphism carries interiors to interiors and frontiers to frontiers.
* `Knot.BallCurve.homothety c hr`: the map `x ↦ c + r • x` as a diffeomorphism, which carries
  the closed unit ball onto the closed ball of centre `c` and radius `r`.
-/

open Set Metric
open scoped ContDiff Manifold

namespace Knot.BallCurve

section TangentCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The velocity of a curve that lies in a set is tangent to the set. -/
theorem hasDerivAt_mem_tangentConeAt {σ : ℝ → E} {σ' : E} {S : Set E} {t : ℝ}
    (hd : HasDerivAt σ σ' t) (hS : ∀ s, σ s ∈ S) : σ' ∈ tangentConeAt ℝ S (σ t) := by
  have h1 : (1 : ℝ) ∈ tangentConeAt ℝ (univ : Set ℝ) t := by
    rw [tangentConeAt_univ]
    exact mem_univ _
  have h2 := hd.hasFDerivAt.hasFDerivWithinAt (s := univ) |>.mapsTo_tangent_cone h1
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h2
  exact tangentConeAt_mono (image_subset_iff.2 fun s _ => hS s) h2

/-- The derivative of a function that is constant on a set vanishes on the tangent cones of the
set. -/
theorem hasFDerivAt_apply_eq_zero_of_mem_tangentConeAt {f : E → ℝ} {f' : E →L[ℝ] ℝ} {S : Set E}
    {p v : E} (hf : HasFDerivAt f f' p) (hc : ∀ q ∈ S, f q = f p)
    (hv : v ∈ tangentConeAt ℝ S p) : f' v = 0 := by
  have h1 := hf.hasFDerivWithinAt (s := S) |>.mapsTo_tangent_cone hv
  have h2 : f '' S ⊆ {f p} := image_subset_iff.2 fun q hq => hc q hq
  have h4 : ¬ AccPt (f p) (Filter.principal {f p}) := by
    rw [accPt_iff_nhds]
    push Not
    exact ⟨univ, Filter.univ_mem, fun y hy => hy.2⟩
  exact tangentConeAt_subset_zero h4 (tangentConeAt_mono h2 h1)

/-- A set has no tangent vectors at a point outside its closure. -/
theorem notMem_tangentConeAt_of_notMem_closure {S : Set E} {p v : E} (hp : p ∉ closure S) :
    v ∉ tangentConeAt ℝ S p := fun h =>
  hp (mem_closure_of_nonempty_tangentConeAt ⟨v, h⟩)

end TangentCone

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c p v : E} {r : ℝ}

/-- A vector that is tangent to a round sphere at a point is orthogonal to the radius at this
point. -/
theorem inner_eq_zero_of_mem_tangentConeAt_sphere (hv : v ∈ tangentConeAt ℝ (sphere c r) p) :
    inner ℝ v (p - c) = 0 := by
  have hp : p ∈ sphere c r := by
    have h := mem_closure_of_nonempty_tangentConeAt ⟨v, hv⟩
    rwa [isClosed_sphere.closure_eq] at h
  have hf := ((hasFDerivAt_id p).sub_const c).norm_sq
  have h := hasFDerivAt_apply_eq_zero_of_mem_tangentConeAt hf (S := sphere c r) (v := v)
    (fun q hq => by
      show ‖q - c‖ ^ 2 = ‖p - c‖ ^ 2
      rw [← dist_eq_norm, ← dist_eq_norm, mem_sphere.1 hq, mem_sphere.1 hp]) hv
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.id_apply, id] at h
  rw [two_nsmul] at h
  rw [real_inner_comm]
  linarith

/-- A vector that is orthogonal to the radius at a point of a round sphere is tangent to the
sphere at this point: it is the velocity of a great circle. -/
theorem mem_tangentConeAt_sphere (hr : 0 < r) (hp : p ∈ sphere c r)
    (h : inner ℝ v (p - c) = 0) : v ∈ tangentConeAt ℝ (sphere c r) p := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact zero_mem_tangentConeAt (subset_closure hp)
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hpc : ‖p - c‖ = r := by rw [← dist_eq_norm]; exact hp
  set k : ℝ := ‖v‖ / r with hk
  set w : E := (r / ‖v‖) • v with hw
  have hwn : ‖w‖ = r := by
    rw [hw, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hv'.le), div_mul_cancel₀ _ hv'.ne']
  have hwp : inner ℝ (p - c) w = 0 := by
    rw [hw, inner_smul_right, real_inner_comm, h, mul_zero]
  let σ : ℝ → E := fun s => c + (Real.cos (k * s) • (p - c) + Real.sin (k * s) • w)
  have hσ : ∀ s, σ s ∈ sphere c r := by
    intro s
    have h1 : ‖Real.cos (k * s) • (p - c) + Real.sin (k * s) • w‖ ^ 2 = r ^ 2 := by
      rw [@norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hwp, hpc,
        hwn, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
      simp only [mul_zero, add_zero]
      nlinarith [Real.sin_sq_add_cos_sq (k * s)]
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left]
    exact (sq_eq_sq₀ (norm_nonneg _) hr.le).1 h1
  have hd : HasDerivAt σ v 0 := by
    have h1 : HasDerivAt (fun s : ℝ => k * s) k 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul k
    have h2 := ((Real.hasDerivAt_cos (k * 0)).comp 0 h1).smul_const (p - c)
    have h3 := ((Real.hasDerivAt_sin (k * 0)).comp 0 h1).smul_const w
    have h4 : HasDerivAt σ ((-Real.sin (k * 0) * k) • (p - c) + (Real.cos (k * 0) * k) • w) 0 :=
      (h2.add h3).const_add c
    have h5 : (-Real.sin (k * 0) * k) • (p - c) + (Real.cos (k * 0) * k) • w = v := by
      rw [mul_zero, Real.sin_zero, Real.cos_zero, neg_zero, zero_mul, zero_smul, zero_add,
        one_mul, hw, hk, smul_smul, div_mul_div_cancel₀ hr.ne', div_self hv'.ne', one_smul]
    rwa [h5] at h4
  have h0 : σ 0 = p := by
    show c + (Real.cos (k * 0) • (p - c) + Real.sin (k * 0) • w) = p
    rw [mul_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, add_sub_cancel]
  rw [← h0]
  exact hasDerivAt_mem_tangentConeAt hd hσ

/-- The tangent vectors of a round sphere at one of its points are the vectors that are orthogonal
to the radius. -/
theorem mem_tangentConeAt_sphere_iff (hr : 0 < r) (hp : p ∈ sphere c r) :
    v ∈ tangentConeAt ℝ (sphere c r) p ↔ inner ℝ v (p - c) = 0 :=
  ⟨inner_eq_zero_of_mem_tangentConeAt_sphere, mem_tangentConeAt_sphere hr hp⟩

/-- A vector at a point of a round closed ball is not tangent to the boundary sphere of the ball
when it is not orthogonal to the radius in case the point lies on the sphere. -/
theorem notMem_tangentConeAt_frontier_closedBall
    (h : p ∈ sphere c r → inner ℝ v (p - c) ≠ 0) :
    v ∉ tangentConeAt ℝ (frontier (closedBall c r)) p := fun hv => by
  have hv' := tangentConeAt_mono (𝕜 := ℝ) (x := p) (frontier_closedBall_subset_sphere (x := c)
    (ε := r)) hv
  have hp := mem_closure_of_nonempty_tangentConeAt ⟨v, hv'⟩
  rw [isClosed_sphere.closure_eq] at hp
  exact h hp (inner_eq_zero_of_mem_tangentConeAt_sphere hv')

end Sphere

section Diffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of the inverse of a diffeomorphism is inverse to its derivative. -/
theorem fderiv_symm_fderiv (g : E ≃ₘ[ℝ] E) (p v : E) :
    fderiv ℝ g.symm (g p) (fderiv ℝ g p v) = v := by
  have h1 : DifferentiableAt ℝ g p := (g.contDiff.differentiable (by simp)).differentiableAt
  have h2 : DifferentiableAt ℝ g.symm (g p) :=
    (g.symm.contDiff.differentiable (by simp)).differentiableAt
  have h3 := (h2.hasFDerivAt.comp p h1.hasFDerivAt).fderiv
  have h4 : (g.symm : E → E) ∘ g = id := funext fun x => g.symm_apply_apply x
  rw [h4, fderiv_id] at h3
  exact (congrArg (fun L : E →L[ℝ] E => L v) h3).symm

/-- The derivative of a diffeomorphism is injective at every point. -/
theorem fderiv_diffeomorph_injective (g : E ≃ₘ[ℝ] E) (p : E) :
    Function.Injective (fderiv ℝ g p) := fun v w h => by
  rw [← fderiv_symm_fderiv g p v, h, fderiv_symm_fderiv]

/-- The derivative of a diffeomorphism carries the tangent vectors of a set at a point onto the
tangent vectors of the image of the set at the image of the point. -/
theorem fderiv_mem_tangentConeAt_image_iff (g : E ≃ₘ[ℝ] E) {S : Set E} {p v : E} :
    fderiv ℝ g p v ∈ tangentConeAt ℝ (g '' S) (g p) ↔ v ∈ tangentConeAt ℝ S p := by
  have h1 : DifferentiableAt ℝ g p := (g.contDiff.differentiable (by simp)).differentiableAt
  have h2 : DifferentiableAt ℝ g.symm (g p) :=
    (g.symm.contDiff.differentiable (by simp)).differentiableAt
  constructor
  · intro h
    have h3 := h2.hasFDerivAt.hasFDerivWithinAt (s := g '' S) |>.mapsTo_tangent_cone h
    rw [fderiv_symm_fderiv, g.symm_apply_apply, ← image_comp] at h3
    have h4 : (g.symm : E → E) ∘ g = id := funext fun x => g.symm_apply_apply x
    rwa [h4, image_id] at h3
  · exact fun h => h1.hasFDerivAt.hasFDerivWithinAt (s := S) |>.mapsTo_tangent_cone h

/-- A diffeomorphism carries the interior of a set onto the interior of its image. -/
theorem image_interior_diffeomorph (g : E ≃ₘ[ℝ] E) (S : Set E) :
    g '' interior S = interior (g '' S) :=
  g.toHomeomorph.image_interior S

/-- A diffeomorphism carries the frontier of a set onto the frontier of its image. -/
theorem image_frontier_diffeomorph (g : E ≃ₘ[ℝ] E) (S : Set E) :
    g '' frontier S = frontier (g '' S) :=
  g.toHomeomorph.image_frontier S

/-- A diffeomorphism carries the closure of a set onto the closure of its image. -/
theorem image_closure_diffeomorph (g : E ≃ₘ[ℝ] E) (S : Set E) :
    g '' closure S = closure (g '' S) :=
  g.toHomeomorph.image_closure S

/-- The velocity of the image of a curve under a diffeomorphism is the image of the velocity
under the derivative of the diffeomorphism. -/
theorem deriv_diffeomorph_comp (g : E ≃ₘ[ℝ] E) {γ : ℝ → E} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) : deriv (g ∘ γ) t = fderiv ℝ g (γ t) (deriv γ t) :=
  fderiv_comp_deriv t (g.contDiff.differentiable (by simp)).differentiableAt hγ

/-- The map `x ↦ c + r • x` with `r ≠ 0`, as a diffeomorphism. -/
noncomputable def homothety (c : E) {r : ℝ} (hr : r ≠ 0) : E ≃ₘ[ℝ] E where
  toFun x := c + r • x
  invFun y := r⁻¹ • (y - c)
  left_inv x := by
    show r⁻¹ • (c + r • x - c) = x
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr, one_smul]
  right_inv y := by
    show c + r • r⁻¹ • (y - c) = y
    rw [smul_smul, mul_inv_cancel₀ hr, one_smul, add_sub_cancel]
  contMDiff_toFun := (contDiff_const.add (contDiff_const.smul contDiff_id)).contMDiff
  contMDiff_invFun := (contDiff_const.smul (contDiff_id.sub contDiff_const)).contMDiff

/-- The value of the homothety. -/
theorem homothety_apply (c : E) {r : ℝ} (hr : r ≠ 0) (x : E) : homothety c hr x = c + r • x :=
  rfl

/-- The homothety of centre `c` and ratio `r > 0` carries the closed unit ball onto the closed
ball of centre `c` and radius `r`. -/
theorem image_homothety_closedBall (c : E) {r : ℝ} (hr : 0 < r) :
    homothety c hr.ne' '' closedBall 0 1 = closedBall c r := by
  ext y
  simp only [mem_image, mem_closedBall, dist_zero_right, homothety_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hx
  · intro hy
    refine ⟨r⁻¹ • (y - c), ?_, ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, ← dist_eq_norm]
      exact (inv_mul_le_one₀ hr).2 hy
    · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

/-- The homothety of centre `c` and ratio `r > 0` carries the open unit ball onto the open ball of
centre `c` and radius `r`. -/
theorem image_homothety_ball (c : E) {r : ℝ} (hr : 0 < r) :
    homothety c hr.ne' '' ball 0 1 = ball c r := by
  ext y
  simp only [mem_image, mem_ball, dist_zero_right, homothety_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hx
  · intro hy
    refine ⟨r⁻¹ • (y - c), ?_, ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, ← dist_eq_norm]
      exact (inv_mul_lt_one₀ hr).2 hy
    · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

end Diffeomorph

end Knot.BallCurve
