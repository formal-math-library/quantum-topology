/-
The sphere in polar coordinates at a pole, the colatitude for radius.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.StandardSpheres.Fold
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Data
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Polar charts of the sphere

The map of the plane to the sphere which takes the point of radius `r` and direction `θ` to the
point of colatitude `π r` and longitude `θ` is smooth: it is the exponential of pure quaternions.
It takes the unit disc diffeomorphically onto the sphere without the south pole.  The reflection in
the plane of the equator makes of it a chart at the south pole.

## Main definitions and results

* `LevelVacua.polarChart`: the chart; `LevelVacua.polarChart_polar`: in polar coordinates.
* `LevelVacua.isLocalDiffeomorphAt_polarChart`, `LevelVacua.injOn_polarChart`,
  `LevelVacua.image_polarChart`: it is a diffeomorphism of the disc onto its image.
* `LevelVacua.equatorFlip`: the reflection; `LevelVacua.southPolarChart`: the chart at the south
  pole, with the same properties.
-/

open scoped Manifold ContDiff Topology Quaternion
open Manifold Filter BordismB BordismB.SphereTorus BordismB.MarkedSurface Set Metric
open FarTopology.ConformalBlocks.StandardSpheres FarTopology.ConformalBlocks.CurveGlueing

noncomputable section

namespace LevelVacua

private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- The pure quaternion of a point of the plane. -/
def planeQuaternion (v : E₂) : ℍ[ℝ] :=
  ⟨0, Real.pi * v 0, Real.pi * v 1, 0⟩

theorem contDiff_planeQuaternion : ContDiff ℝ ∞ planeQuaternion := by
  have e : planeQuaternion = fun v => (Real.pi * v 0) • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) +
      (Real.pi * v 1) • (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) := by
    funext v
    ext <;> simp [planeQuaternion]
  rw [e]
  have h : ∀ i : Fin 2, ContDiff ℝ ∞ fun v : E₂ => Real.pi * v i := fun i =>
    contDiff_const.mul (contDiff_euclidean.1 contDiff_id i)
  exact ((h 0).smul contDiff_const).add ((h 1).smul contDiff_const)

/-- The exponential of a pure quaternion in polar coordinates. -/
theorem exp_planeQuaternion_polar (r θ : ℝ) :
    NormedSpace.exp (planeQuaternion (polar r θ)) =
      ⟨Real.cos (Real.pi * r), Real.sin (Real.pi * r) * Real.cos θ,
        Real.sin (Real.pi * r) * Real.sin θ, 0⟩ := by
  have hn : ‖planeQuaternion (polar r θ)‖ = |Real.pi * r| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs, sq,
      ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp only [planeQuaternion, polar, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (Real.pi * r) ^ 2 * Real.sin_sq_add_cos_sq θ
  have hs : Real.sin |Real.pi * r| / |Real.pi * r| * (Real.pi * r) = Real.sin (Real.pi * r) := by
    rcases eq_or_ne (Real.pi * r) 0 with h | h
    · simp [h]
    · rcases abs_cases (Real.pi * r) with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h']
      · exact div_mul_cancel₀ _ h
      · rw [Real.sin_neg, neg_div_neg_eq, div_mul_cancel₀ _ h]
  rw [Quaternion.exp_of_re_eq_zero _ rfl, hn, Real.cos_abs]
  ext
  · change Real.cos (Real.pi * r) + _ * (0 : ℝ) = Real.cos (Real.pi * r)
    ring
  · change (0 : ℝ) + Real.sin |Real.pi * r| / |Real.pi * r| * (Real.pi * (r * Real.cos θ)) =
      Real.sin (Real.pi * r) * Real.cos θ
    linear_combination Real.cos θ * hs
  · change (0 : ℝ) + Real.sin |Real.pi * r| / |Real.pi * r| * (Real.pi * (r * Real.sin θ)) =
      Real.sin (Real.pi * r) * Real.sin θ
    linear_combination Real.sin θ * hs
  · change (0 : ℝ) + _ * (0 : ℝ) = 0
    ring

/-- The vector of the polar chart. -/
private def chartVec (v : E₂) : E3 :=
  !₂[(NormedSpace.exp (planeQuaternion v)).imI, (NormedSpace.exp (planeQuaternion v)).imJ,
    (NormedSpace.exp (planeQuaternion v)).re]

private theorem chartVec_polar (r θ : ℝ) :
    chartVec (polar r θ) = (sphPt !₂[r, θ / (2 * Real.pi)] : E3) := by
  have hθ : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by field_simp
  rw [chartVec, exp_planeQuaternion_polar, coe_sphPt]
  simp [hθ]

private theorem chartVec_mem (v : E₂) : chartVec v ∈ sphere (0 : E3) 1 := by
  obtain ⟨θ, hθ⟩ := exists_polar_eq v
  rw [hθ, chartVec_polar]
  exact (sphPt _).2

/-- **The polar chart** of the sphere at the north pole. -/
def polarChart (v : E₂) : Sphere2 :=
  ⟨chartVec v, chartVec_mem v⟩

/-- The polar chart in polar coordinates. -/
theorem polarChart_polar (r θ : ℝ) : polarChart (polar r θ) = sphPt !₂[r, θ / (2 * Real.pi)] :=
  Subtype.ext (chartVec_polar r θ)

private theorem contDiff_chartVec : ContDiff ℝ ∞ chartVec := by
  have hq : ContDiff ℝ ∞ fun v : E₂ => NormedSpace.exp (planeQuaternion v) :=
    (contDiff_iff_contDiffAt.2 fun x =>
      (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt).comp contDiff_planeQuaternion
  have hL : ∀ L : ℍ[ℝ] →ₗ[ℝ] ℝ, ContDiff ℝ ∞ fun v => L (NormedSpace.exp (planeQuaternion v)) :=
    fun L => (LinearMap.toContinuousLinearMap L).contDiff.comp hq
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [hL (QuaternionAlgebra.imIₗ _ _ _), hL (QuaternionAlgebra.imJₗ _ _ _),
    hL (QuaternionAlgebra.reₗ _ _ _)]

/-- The polar chart is smooth. -/
theorem contMDiff_polarChart : ContMDiff (𝓡 2) (𝓡 2) ∞ polarChart := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact ContMDiff.codRestrict_sphere contDiff_chartVec.contMDiff chartVec_mem

/-- Polar coordinates of the plane with spherical coordinates for arguments. -/
theorem polarChart_polar_two_pi (z : E₂) :
    polarChart (polar (z 0) (2 * Real.pi * z 1)) = sphPt z := by
  rw [polarChart_polar]
  congr 1
  ext i
  fin_cases i
  · rfl
  · simp [Real.pi_ne_zero]

/-- The origin goes to the north pole. -/
theorem polarChart_zero : polarChart 0 = north := by
  rw [show (0 : E₂) = polar 0 0 by ext i; fin_cases i <;> simp [polar], polarChart_polar]
  exact sphPt_of_fst_eq_zero rfl

private theorem fderiv_chartVec_zero (v : E₂) :
    fderiv ℝ chartVec 0 v = !₂[Real.pi * v 0, Real.pi * v 1, 0] := by
  obtain ⟨θ, hθ⟩ := exists_polar_eq v
  have hd := (contDiff_chartVec.differentiable (by simp) 0).hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => chartVec (t • v)) (fderiv ℝ chartVec 0 v) 0 := by
    have h := hd.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const v)
      (by simp : (0 : E₂) = id (0 : ℝ) • v)
    rw [one_smul] at h
    exact h
  have hc : ∀ t : ℝ, chartVec (t • v) = !₂[Real.sin (Real.pi * (t * ‖v‖)) * Real.cos θ,
      Real.sin (Real.pi * (t * ‖v‖)) * Real.sin θ, Real.cos (Real.pi * (t * ‖v‖))] := fun t => by
    have hθ' : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by field_simp
    rw [show t • v = polar (t * ‖v‖) θ by rw [← smul_polar, ← hθ], chartVec_polar, coe_sphPt]
    simp [hθ']
  have hm : HasDerivAt (fun t : ℝ => Real.pi * (t * ‖v‖)) (Real.pi * ‖v‖) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ‖v‖).const_mul Real.pi
  have hs : HasDerivAt (fun t : ℝ => Real.sin (Real.pi * (t * ‖v‖))) (Real.pi * ‖v‖) 0 := by
    simpa using hm.sin
  have hi : ∀ i, HasDerivAt (fun t : ℝ => chartVec (t • v) i) (fderiv ℝ chartVec 0 v i) 0 :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have hv : v 0 = ‖v‖ * Real.cos θ ∧ v 1 = ‖v‖ * Real.sin θ :=
    ⟨congrArg (fun w : E₂ => w 0) hθ, congrArg (fun w : E₂ => w 1) hθ⟩
  ext i
  refine (hi i).unique ?_
  simp only [hc]
  fin_cases i
  · refine (hs.mul_const (Real.cos θ)).congr_deriv ?_
    simp [hv.1, mul_assoc]
  · refine (hs.mul_const (Real.sin θ)).congr_deriv ?_
    simp [hv.2, mul_assoc]
  · refine hm.cos.congr_deriv ?_
    simp

/-- The polar chart preserves the orientation at the origin. -/
private theorem preservesAt_polarChart_zero :
    (Orientation.euclidean 2).PreservesAt (sphereOrientation 2) polarChart 0 := by
  rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 2
    (contMDiff_polarChart.mdifferentiableAt (by simp))]
  have hfam : (Fin.cons (polarChart 0 : EuclideanSpace ℝ (Fin 3)) fun j : Fin 2 =>
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) => (polarChart y : EuclideanSpace ℝ (Fin 3))) 0
        (EuclideanSpace.single j (1 : ℝ)) : Fin 3 → EuclideanSpace ℝ (Fin 3)) =
      ![!₂[0, 0, 1], !₂[Real.pi, 0, 0], !₂[0, Real.pi, 0]] := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · rw [Fin.cons_zero, polarChart_zero]
      ext i
      fin_cases i <;> simp [north]
    · rw [Fin.cons_succ]
      refine (fderiv_chartVec_zero _).trans ?_
      ext i
      fin_cases j <;> fin_cases i <;> simp
  rw [hfam, Module.Basis.det_apply, Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply, Real.pi_pos]

/-- Polar coordinates of the plane are smooth. -/
private theorem contDiff_polar_two_pi :
    ContDiff ℝ ∞ fun z : E₂ => polar (z 0) (2 * Real.pi * z 1) := by
  have h0 : ContDiff ℝ ∞ fun z : E₂ => z 0 := contDiff_euclidean.1 contDiff_id 0
  have h1 : ContDiff ℝ ∞ fun z : E₂ => 2 * Real.pi * z 1 :=
    contDiff_const.mul (contDiff_euclidean.1 contDiff_id 1)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [h0.mul h1.cos, h0.mul h1.sin]

private theorem surjective_mfderiv {z : E₂} (h0 : 0 < z 0) (h1 : z 0 < 1) :
    Function.Surjective (mfderiv (𝓡 2) (𝓡 2) polarChart (polar (z 0) (2 * Real.pi * z 1))) := by
  obtain ⟨A, hA, -⟩ := preservesAt_sphPt h0 h1
  intro w
  obtain ⟨u, hu⟩ := A.surjective w
  have h := mfderiv_comp_apply (I' := 𝓡 2) (I'' := 𝓡 2) z
    ((contMDiff_polarChart _).mdifferentiableAt (by simp))
    ((contDiff_polar_two_pi.contMDiff z).mdifferentiableAt (by simp)) u
  refine ⟨_, h.symm.trans (Eq.trans ?_ hu)⟩
  rw [hA u, show polarChart ∘ (fun z : E₂ => polar (z 0) (2 * Real.pi * z 1)) = sphPt from
    funext polarChart_polar_two_pi]

/-- The polar chart is a local diffeomorphism on the unit disc. -/
theorem isLocalDiffeomorphAt_polarChart {v : E₂} (hv : ‖v‖ < 1) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ polarChart v := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall contMDiff_polarChart) ?_
  rcases eq_or_ne v 0 with rfl | h0
  · obtain ⟨A, hA, -⟩ := preservesAt_polarChart_zero
    rw [← show ⇑A = ⇑(mfderiv (𝓡 2) (𝓡 2) polarChart 0) from funext hA]
    exact A.bijective
  let D : E₂ →ₗ[ℝ] E₂ := (mfderiv (𝓡 2) (𝓡 2) polarChart v).toLinearMap
  obtain ⟨θ, hθ⟩ := exists_polar_eq v
  have hz : polar ‖v‖ (2 * Real.pi * (θ / (2 * Real.pi))) = v := by
    conv_rhs => rw [hθ]
    rw [mul_div_cancel₀ θ (by positivity)]
  have hsurj : Function.Surjective D := by
    have h := surjective_mfderiv (z := !₂[‖v‖, θ / (2 * Real.pi)]) (norm_pos_iff.2 h0) hv
    have key : ∀ w : E₂, w = v → Function.Surjective (mfderiv (𝓡 2) (𝓡 2) polarChart w) →
        Function.Surjective D := by
      rintro _ rfl h
      exact h
    exact key _ hz h
  exact ⟨(LinearMap.injective_iff_surjective (f := D)).2 hsurj, hsurj⟩

/-- The polar chart preserves the orientation on the unit disc. -/
theorem preservesAt_polarChart {v : E₂} (hv : ‖v‖ < 1) :
    (Orientation.euclidean 2).PreservesAt (sphereOrientation 2) polarChart v :=
  preservesAt_polarChart_zero.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    (convex_ball (0 : E₂) 1).isPreconnected
    (fun _ hx => isLocalDiffeomorphAt_polarChart (mem_ball_zero_iff.1 hx))
    (mem_ball_self one_pos) (mem_ball_zero_iff.2 hv)

/-- The height of a point of the polar chart. -/
theorem height_polarChart (v : E₂) : height (polarChart v) = Real.cos (Real.pi * ‖v‖) := by
  obtain ⟨θ, hθ⟩ := exists_polar_eq v
  conv_lhs => rw [hθ, polarChart_polar, height_sphPt]
  rfl

/-- The polar chart is injective on the unit disc. -/
theorem injOn_polarChart : InjOn polarChart (ball 0 1) := by
  intro v hv w hw h
  rw [mem_ball_zero_iff] at hv hw
  have hn : ‖v‖ = ‖w‖ := mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos
    ⟨by positivity, mul_le_of_le_one_right Real.pi_pos.le hv.le⟩
    ⟨by positivity, mul_le_of_le_one_right Real.pi_pos.le hw.le⟩
    (by rw [← height_polarChart, ← height_polarChart, h]))
  rcases eq_or_ne v 0 with rfl | h0
  · rw [norm_zero] at hn
    exact (norm_eq_zero.1 hn.symm).symm
  obtain ⟨θ, hθ⟩ := exists_polar_eq v
  obtain ⟨θ', hθ'⟩ := exists_polar_eq w
  have hp : 0 < ‖v‖ := norm_pos_iff.2 h0
  rw [hθ, hθ', polarChart_polar, polarChart_polar] at h
  obtain ⟨-, n, hn'⟩ := eq_of_sphPt_eq (z := !₂[‖v‖, θ / (2 * Real.pi)])
    (w := !₂[‖w‖, θ' / (2 * Real.pi)]) hp hv (hn ▸ hp) hw h
  have e : θ' = θ + n * (2 * Real.pi) := by
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hn'
    field_simp at hn'
    linarith
  rw [hθ, hθ', hn, e, polar, polar, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- The polar chart takes the unit disc onto the sphere without the south pole. -/
theorem image_polarChart : polarChart '' ball 0 1 = {south}ᶜ := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩ h
    rw [mem_ball_zero_iff] at hv
    have h1 := (height_polarChart v).symm.trans ((congrArg height h).trans
      (by simp [height, south] : height south = Real.cos Real.pi))
    have h2 := Real.injOn_cos ⟨by positivity, mul_le_of_le_one_right Real.pi_pos.le hv.le⟩
      ⟨Real.pi_pos.le, le_rfl⟩ h1
    exact hv.ne (mul_left_cancel₀ Real.pi_ne_zero (h2.trans (mul_one _).symm))
  · intro hx
    by_cases hN : x = north
    · exact ⟨0, by simp, polarChart_zero.trans hN.symm⟩
    obtain ⟨z, h0, h1, rfl⟩ := exists_sphPt_eq x hN hx
    exact ⟨_, mem_ball_zero_iff.2 (by rwa [norm_polar h0.le]), polarChart_polar_two_pi z⟩

/-- The reflection in the plane of the equator, in space. -/
private def flipVec (x : E3) : E3 := !₂[x 0, x 1, -x 2]

private theorem flipVec_mem (x : Sphere2) : flipVec x ∈ sphere (0 : E3) 1 :=
  mem_sphere_of_sum_sq (by simpa [flipVec] using sum_sq_eq_one x)

private theorem contMDiff_flip :
    ContMDiff (𝓡 2) (𝓡 2) ∞ fun x : Sphere2 => (⟨flipVec x, flipVec_mem x⟩ : Sphere2) := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h : ContDiff ℝ ∞ flipVec := by
    have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : E3 => v i := contDiff_euclidean.1 contDiff_id
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    exacts [hp 0, hp 1, (hp 2).neg]
  exact ContMDiff.codRestrict_sphere (h.contMDiff.comp contMDiff_coe_sphere) flipVec_mem

/-- The reflection of the sphere in the plane of the equator. -/
def equatorFlip : Sphere2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Sphere2 where
  toFun x := ⟨flipVec x, flipVec_mem x⟩
  invFun x := ⟨flipVec x, flipVec_mem x⟩
  left_inv x := Subtype.ext (by ext i; fin_cases i <;> simp [flipVec])
  right_inv x := Subtype.ext (by ext i; fin_cases i <;> simp [flipVec])
  contMDiff_toFun := contMDiff_flip
  contMDiff_invFun := contMDiff_flip

/-- In spherical coordinates the reflection turns the colatitude round. -/
theorem equatorFlip_sphPt (z : E₂) : equatorFlip (sphPt z) = sphPt !₂[1 - z 0, z 1] := by
  apply Subtype.ext
  change flipVec (sphPt z) = _
  rw [coe_sphPt, coe_sphPt]
  ext i
  fin_cases i <;> simp [flipVec, mul_sub]

/-- The reflection exchanges the poles. -/
theorem equatorFlip_north : equatorFlip north = south :=
  Subtype.ext (by change flipVec _ = _; ext i; fin_cases i <;> simp [flipVec, north, south])

/-- The reflection reverses the orientation. -/
theorem preservesAt_equatorFlip (x : Sphere2) :
    (sphereOrientation 2).PreservesAt (-sphereOrientation 2) equatorFlip x := by
  have hconn : IsPreconnected (univ : Set Sphere2) := by
    have := isConnected_iff_connectedSpace.1
      (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (R := ℝ) (M := E3) (by simp)) 0
        zero_le_one)
    exact isPreconnected_univ
  refine ((sphereOrientation 2).forall_preservesAt_or_forall_neg (sphereOrientation 2) (n := ∞)
    (by simp) hconn fun y _ => equatorFlip.isLocalDiffeomorph y).resolve_left (fun h => ?_) x
      trivial
  let F : E₂ → E₂ := fun w => !₂[1 - w 0, w 1]
  have hF : ContDiff ℝ ∞ F := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact contDiff_const.sub (contDiff_euclidean.1 contDiff_id 0)
    · exact contDiff_euclidean.1 contDiff_id 1
  set z : E₂ := !₂[1 / 2, 0]
  have hz : 0 < z 0 ∧ z 0 < 1 := by norm_num [z]
  have hFz : 0 < F z 0 ∧ F z 0 < 1 := by norm_num [z, F]
  have h1 : (Orientation.euclidean 2).PreservesAt (sphereOrientation 2) (sphPt ∘ F) z := by
    rw [show sphPt ∘ F = equatorFlip ∘ sphPt from funext fun w => (equatorFlip_sphPt w).symm]
    exact (h _ trivial).comp (preservesAt_sphPt hz.1 hz.2)
      (equatorFlip.contMDiff.mdifferentiableAt (by simp))
      (contMDiff_sphPt.mdifferentiableAt (by simp))
  let L : E₂ ≃ₗ[ℝ] E₂ := LinearEquiv.ofPlaneMatrix (-1) 0 0 1 (by norm_num)
  have hd : fderiv ℝ F z = LinearMap.toContinuousLinearMap L.toLinearMap := by
    have hFL : F = fun w => LinearMap.toContinuousLinearMap L.toLinearMap w + !₂[1, 0] := by
      funext w
      ext i
      fin_cases i <;> simp [F, L, LinearEquiv.ofPlaneMatrix_apply]
      ring
    rw [hFL]
    exact ((LinearMap.toContinuousLinearMap L.toLinearMap).hasFDerivAt.add_const _).fderiv
  have hneg : (Orientation.euclidean 2).PreservesAt (-Orientation.euclidean 2) F z := by
    refine (Orientation.preservesAt_or_neg _ _ ?_).resolve_left fun h2 => ?_
    · rw [mfderiv_eq_fderiv, hd]
      exact L.bijective
    · rw [Orientation.euclidean_preservesAt_iff_det_pos, hd, Module.Basis.det_apply,
        Matrix.det_fin_two] at h2
      simp [L, Module.Basis.toMatrix_apply, LinearEquiv.ofPlaneMatrix_apply] at h2
      linarith
  exact h1.not_neg ((preservesAt_sphPt hFz.1 hFz.2).neg.comp hneg
    (contMDiff_sphPt.mdifferentiableAt (by simp)) (hF.contMDiff.mdifferentiableAt (by simp)))

/-- **The polar chart** of the sphere at the south pole, which reverses the orientation. -/
def southPolarChart (v : E₂) : Sphere2 :=
  equatorFlip (polarChart v)

/-- The polar chart at the south pole is smooth. -/
theorem contMDiff_southPolarChart : ContMDiff (𝓡 2) (𝓡 2) ∞ southPolarChart :=
  equatorFlip.contMDiff.comp contMDiff_polarChart

/-- The polar chart at the south pole in polar coordinates. -/
theorem southPolarChart_polar (r θ : ℝ) :
    southPolarChart (polar r θ) = sphPt !₂[1 - r, θ / (2 * Real.pi)] := by
  rw [southPolarChart, polarChart_polar, equatorFlip_sphPt]
  rfl

/-- The origin goes to the south pole. -/
theorem southPolarChart_zero : southPolarChart 0 = south := by
  rw [southPolarChart, polarChart_zero, equatorFlip_north]

/-- The polar chart at the south pole is a local diffeomorphism on the unit disc. -/
theorem isLocalDiffeomorphAt_southPolarChart {v : E₂} (hv : ‖v‖ < 1) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ southPolarChart v :=
  (isLocalDiffeomorphAt_polarChart hv).comp (𝓡 2) _ (equatorFlip.isLocalDiffeomorph _)

/-- The polar chart at the south pole reverses the orientation on the unit disc. -/
theorem preservesAt_southPolarChart {v : E₂} (hv : ‖v‖ < 1) :
    (Orientation.euclidean 2).PreservesAt (-sphereOrientation 2) southPolarChart v :=
  (preservesAt_equatorFlip _).comp (preservesAt_polarChart hv)
    (equatorFlip.contMDiff.mdifferentiableAt (by simp))
    (contMDiff_polarChart.mdifferentiableAt (by simp))

/-- The polar chart at the south pole is injective on the unit disc. -/
theorem injOn_southPolarChart : InjOn southPolarChart (ball 0 1) :=
  equatorFlip.injective.comp_injOn injOn_polarChart

/-- The polar chart at the south pole takes the unit disc onto the sphere without the north
pole. -/
theorem image_southPolarChart : southPolarChart '' ball 0 1 = {north}ᶜ := by
  rw [show southPolarChart = equatorFlip ∘ polarChart from rfl, image_comp, image_polarChart]
  refine (image_compl_eq (f := equatorFlip) equatorFlip.bijective).trans ?_
  rw [image_singleton, ← equatorFlip_north]
  exact congrArg (fun x : Sphere2 => ({x}ᶜ : Set Sphere2)) (equatorFlip.left_inv north)

end LevelVacua
