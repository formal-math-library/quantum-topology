/-
An oriented surface of the 3-sphere off the pole gives an oriented surface of Euclidean 3-space.
-/
import Canon.Knot.FibredLink
import Canon.Knot.SeifertMatrix
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.StereographicOrientation
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# From oriented surfaces of the 3-sphere to oriented surfaces of `ℝ³`

The inverse stereographic projection `x ↦ stereoInv x` is conformal, of factor `2 / (‖x‖² + 1)`,
and preserves orientation.  So it pulls a positive unit normal field of a surface back to one:
a surface of the 3-sphere that misses the pole and is bounded by `L.toSphere` is the image of a
surface of `ℝ³` bounded by `L`, with the same orientation.

## Main results

* `Knot.inner_fderiv_stereoInv`: conformality.
* `Knot.det_stereoInv_frame`: the determinant of an image frame.
* `Knot.exists_isOrientedSurface_preimage_stereoInv`: the surface of `ℝ³`.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter

noncomputable section

namespace Knot

/-- The chordal distance of the inverse stereographic projections of two points. -/
theorem norm_stereoInv_sub_sq (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖(stereoInv x : EuclideanSpace ℝ (Fin 4)) - stereoInv y‖ ^ 2 =
      4 * ‖x - y‖ ^ 2 / ((‖x‖ ^ 2 + 1) * (‖y‖ ^ 2 + 1)) := by
  have hx : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  have hy : (0 : ℝ) < ‖y‖ ^ 2 + 1 := by positivity
  rw [norm_sq_eq_sum_four, stereoInv_apply, stereoInv_apply]
  simp
  field_simp
  rw [norm_sq_eq_sum_three, norm_sq_eq_sum_three, norm_sq_eq_sum_three]
  simp
  ring

/-- The inverse stereographic projection has a derivative along every line. -/
theorem tendsto_slope_stereoInv (x a : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun t : ℝ => t⁻¹ • ((stereoInv (x + t • a) : EuclideanSpace ℝ (Fin 4)) - stereoInv x))
      (𝓝[≠] 0) (𝓝 (fderiv ℝ
          (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x a)) :=
  ((contDiff_coe_stereoInv.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt a).tendsto_slope_zero

/-- The length of the image of a tangent vector. -/
theorem norm_fderiv_stereoInv_sq (x a : EuclideanSpace ℝ (Fin 3)) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4)))
        x a‖ ^ 2 = 4 * ‖a‖ ^ 2 / (‖x‖ ^ 2 + 1) ^ 2 := by
  have h1 := ((tendsto_slope_stereoInv x a).norm).pow 2
  have h2 : Tendsto (fun t : ℝ => 4 * ‖a‖ ^ 2 / ((‖x + t • a‖ ^ 2 + 1) * (‖x‖ ^ 2 + 1)))
      (𝓝[≠] 0) (𝓝 (4 * ‖a‖ ^ 2 / (‖x‖ ^ 2 + 1) ^ 2)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have hc : ContinuousAt (fun t : ℝ => 4 * ‖a‖ ^ 2 / ((‖x + t • a‖ ^ 2 + 1) * (‖x‖ ^ 2 + 1))) 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      positivity
    simpa [sq] using hc.tendsto
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  rw [norm_smul, mul_pow, norm_stereoInv_sub_sq, Real.norm_eq_abs, sq_abs,
    add_sub_cancel_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp

/-- **Conformality.**  The inverse stereographic projection multiplies inner products of tangent
vectors at `x` by `4 / (‖x‖² + 1)²`. -/
theorem inner_fderiv_stereoInv (x a b : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (fderiv ℝ
        (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4)))
        x a) (fderiv ℝ
        (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4)))
        x b) = 4 / (‖x‖ ^ 2 + 1) ^ 2 * inner ℝ a b := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add]
  simp only [← sq, norm_fderiv_stereoInv_sq]
  ring

/-- Tangent vectors of the sphere are orthogonal to their foot point. -/
theorem inner_stereoInv_fderiv (x a : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (stereoInv x : EuclideanSpace ℝ (Fin 4)) (fderiv ℝ
        (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4)))
        x a) = 0 := by
  have h : HasFDerivAt (fun y => inner ℝ (
      (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4))) y) (
      (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4)))
      y)) (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x := by
    have e : (fun y => inner ℝ (
        (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4))) y) (
        (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4)))
        y)) = fun _ => (1 : ℝ) := funext fun y => by simp
    rw [e]
    exact hasFDerivAt_const _ _
  have hd := (contDiff_coe_stereoInv.differentiable (by simp) x).hasFDerivAt
  have h2 := congrArg (fun T => T a) ((hd.inner ℝ hd).unique h)
  simp [fderivInnerCLM_apply, real_inner_comm] at h2
  linarith

/-- **The determinant of an image frame.**  The foot point followed by the images of three
vectors has the determinant of the three vectors times a positive number. -/
theorem det_stereoInv_frame (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ J : ℝ, 0 < J ∧ ∀ a b c : EuclideanSpace ℝ (Fin 3),
      (Matrix.of ![(stereoInv x : EuclideanSpace ℝ (Fin 4)).ofLp, (fderiv ℝ
          (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x a).ofLp,
        (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4)))
            x b).ofLp, (fderiv ℝ
            (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4)))
            x c).ofLp]).det =
        J * (Matrix.of ![a.ofLp, b.ofLp, c.ofLp]).det := by
  set e₃ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  set e₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hJ := (Manifold.preservesAt_euclidean_sphereOrientation_iff 3
    (contMDiff_stereoInv.mdifferentiableAt (by simp))).1 (preserves_stereoInv x)
  let f := (e₄.det.curryLeft (stereoInv x : EuclideanSpace ℝ (Fin 4))).compLinearMap
    (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4)))
        x).toLinearMap
  refine ⟨_, hJ, fun a b c => ?_⟩
  have h4 : ∀ v : Fin 4 → EuclideanSpace ℝ (Fin 4),
      e₄.det v = (Matrix.of fun i => (v i).ofLp).det := fun v => by
    rw [Module.Basis.det_apply, ← Matrix.det_transpose]
    congr 1
  have h3 : ∀ v : Fin 3 → EuclideanSpace ℝ (Fin 3),
      e₃.det v = (Matrix.of fun i => (v i).ofLp).det := fun v => by
    rw [Module.Basis.det_apply, ← Matrix.det_transpose]
    congr 1
  have h := congrArg (fun g : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→ₗ[ℝ] ℝ => g ![a, b, c])
    (f.eq_smul_basis_det e₃)
  simp only [f, AlternatingMap.compLinearMap_apply, AlternatingMap.curryLeft_apply_apply,
    AlternatingMap.smul_apply, smul_eq_mul, h3, h4] at h
  have e1 : ∀ p q r : EuclideanSpace ℝ (Fin 4), (fun i : Fin 4 =>
      (Matrix.vecCons (stereoInv x : EuclideanSpace ℝ (Fin 4)) ![p, q, r] i).ofLp) =
      ![(stereoInv x : EuclideanSpace ℝ (Fin 4)).ofLp, p.ofLp, q.ofLp, r.ofLp] := fun p q r => by
    funext i
    fin_cases i <;> rfl
  have e2 : (fun i => (fderiv ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4)))
      x).toLinearMap (![a, b, c] i)) =
      ![fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4)))
          x a, fderiv ℝ
          (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4)))
          x b, fderiv ℝ
          (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x c] := by
    funext i
    fin_cases i <;> rfl
  have e3 : (fun i => (![a, b, c] i).ofLp) = ![a.ofLp, b.ofLp, c.ofLp] := by
    funext i
    fin_cases i <;> rfl
  have e5 : (fun i => (fderiv ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4)))
      x).toLinearMap (e₃ i)) =
      fun j => fderiv ℝ
          (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4)))
          x (EuclideanSpace.single j 1) := by
    funext j
    simp [e₃]
  rw [e2, e1, e3, e5] at h
  rw [show (EuclideanSpace.basisFun (Fin (3 + 1)) ℝ).toBasis.det = e₄.det from rfl, h4]
  exact h

/-- The foot point and the images of the coordinate vectors span `ℝ⁴`. -/
theorem exists_fderiv_stereoInv_eq (x : EuclideanSpace ℝ (Fin 3)) {v : EuclideanSpace ℝ (Fin 4)}
    (hv : inner ℝ (stereoInv x : EuclideanSpace ℝ (Fin 4)) v = 0) :
    ∃ u, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4)))
        x u = v := by
  set D := fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x
  set P := (ℝ ∙ (stereoInv x : EuclideanSpace ℝ (Fin 4)))ᗮ
  have hle : LinearMap.range D.toLinearMap ≤ P := by
    rintro _ ⟨a, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (inner_stereoInv_fderiv x a)
  have hP : Module.finrank ℝ P = 3 := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    exact Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere _)
  have heq : LinearMap.range D.toLinearMap = P := Submodule.eq_of_le_of_finrank_le hle (by
    rw [hP, LinearMap.finrank_range_of_inj (fderiv_coe_stereoInv_injective x),
      finrank_euclideanSpace_fin])
  have hv' : v ∈ LinearMap.range D.toLinearMap := by
    rw [heq]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 hv
  exact hv'

variable {n : ℕ}

/-- **From the 3-sphere to `ℝ³`.**  A compact connected oriented surface of the 3-sphere with
oriented boundary `L.toSphere` that misses the pole is the image of an oriented surface of `ℝ³`
with oriented boundary `L`. -/
theorem exists_isOrientedSurface_preimage_stereoInv
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {G : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hG : Link.IsFibred.IsOrientedSurface L.toSphere G) (hpole : spherePole ∉ G) :
    ∃ ν, IsSeifertMatrix.IsOrientedSurface L (stereoInv ⁻¹' G) ν := by
  obtain ⟨⟨g, hg⟩, hint, hedge, ν, hν, hunit, ho⟩ := hG
  have hcar : stereoInv ⁻¹' L.toSphere.carrier = L.carrier := by
    rw [Link.carrier_toSphere, preimage_image_eq _ stereoInv_injective]
  set D := fun x => fderiv ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x with hD
  let ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
    ((‖x‖ ^ 2 + 1) / 2) • ∑ j, inner ℝ (D x (EuclideanSpace.single j 1)) (ν (
        (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x)) •
      EuclideanSpace.single j (1 : ℝ)
  have hinner : ∀ x w, inner ℝ (ν' x) w =
      (‖x‖ ^ 2 + 1) / 2 * inner ℝ (D x w) (ν (
          (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x)) := by
    intro x w
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w]
    simp [ν', inner_smul_left, sum_inner, map_sum, EuclideanSpace.inner_single_left,
      EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, mul_comm]
  -- at a point of the surface the normal comes from a tangent vector
  have hu : ∀ x ∈ stereoInv ⁻¹' G, ∃ u, D x u = ν (
      (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x) ∧
      ν' x = (2 / (‖x‖ ^ 2 + 1)) • u ∧ ‖ν' x‖ = 1 := by
    intro x hx
    obtain ⟨h1, h0⟩ := hunit _ hx
    obtain ⟨u, hu⟩ := exists_fderiv_stereoInv_eq x (v := ν (
        (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4)))
        x)) (by rwa [real_inner_comm])
    have hq : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
    have hν' : ν' x = (2 / (‖x‖ ^ 2 + 1)) • u := by
      refine ext_inner_right ℝ fun w => ?_
      rw [hinner, ← hu, hD, inner_fderiv_stereoInv, inner_smul_left, real_inner_comm u w]
      simp
      field_simp
      ring
    refine ⟨u, hu, hν', ?_⟩
    have h2 : ‖D x u‖ ^ 2 = 1 := by rw [hu, h1, one_pow]
    rw [hD, norm_fderiv_stereoInv_sq] at h2
    rw [hν', norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← sq_eq_sq₀ (by positivity)
      zero_le_one, mul_pow, one_pow]
    refine Eq.trans ?_ h2
    field_simp
    ring
  refine ⟨ν', ⟨g, isOfType_preimage_stereoInv hpole hg⟩, fun x hx => ?_, fun x hx => ?_, ?_,
    fun x hx => (hu x hx).elim fun _ h => h.2.2, fun γ w hγ hw => ?_⟩
  · refine (hint _ ⟨hx.1, fun h => hx.2 ?_⟩).preimage_stereoInv
    rw [← hcar]
    exact h
  · have hx' : stereoInv x ∈ L.toSphere.carrier := by rwa [← mem_preimage, hcar]
    have h := (hedge _ hx').preimage_stereoInv
    rwa [hcar] at h
  · have hDs : ∀ v, ContDiff ℝ ∞ fun x => D x v := fun v =>
      (contDiff_coe_stereoInv.fderiv_right (by simp)).clm_apply contDiff_const
    exact ((((contDiff_norm_sq ℝ).add contDiff_const).div_const _)).smul
      (ContDiff.sum fun j _ =>
        ((hDs _).inner ℝ (hν.comp contDiff_coe_stereoInv)).smul contDiff_const)
  · have hγ0 : γ 0 ∈ stereoInv ⁻¹' G := hγ 0 le_rfl
    have hw' : HasDerivWithinAt (fun s =>
        (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4)))
        (γ s)) (D (γ 0) w) (Ici 0) 0 :=
      (contDiff_coe_stereoInv.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivWithinAt
        (0 : ℝ) hw
    obtain ⟨h0, hdet⟩ := ho _ _ (fun s hs => ⟨_, hγ s hs, rfl⟩) hw'
    refine ⟨?_, fun i t hit => ?_⟩
    · rw [hinner, real_inner_comm, h0, mul_zero]
    obtain ⟨u, hu1, hu2, -⟩ := hu _ hγ0
    have hd := hdet i t (by rw [hit]; rfl)
    have hvel : deriv (fun s => (L.toSphere i s : EuclideanSpace ℝ (Fin 4))) t =
        D (γ 0) (deriv (L i) t) := by
      rw [hit]
      exact (contDiff_coe_stereoInv.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (((L.contDiff i).differentiable (by simp) t).hasDerivAt) |>.deriv
    obtain ⟨J, hJ, hfr⟩ := det_stereoInv_frame (γ 0)
    rw [hvel, ← hu1, hfr] at hd
    have hd' : 0 ≤ (Matrix.of ![w.ofLp, u.ofLp, (deriv (L i) t).ofLp]).det :=
      nonneg_of_mul_nonneg_right hd hJ
    have key : (Matrix.of ![w.ofLp, (ν' (γ 0)).ofLp, (deriv (L i) t).ofLp]).det =
        2 / (‖γ 0‖ ^ 2 + 1) * (Matrix.of ![w.ofLp, u.ofLp, (deriv (L i) t).ofLp]).det := by
      rw [hu2]
      simp [Matrix.det_fin_three]
      ring
    rw [key]
    positivity

end Knot
