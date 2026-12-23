/-
A function of three-space which is the height outside a ball as a function of the three-sphere.
-/
import Canon.Lemmas.Knot.Stereographic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The cap of a surface which is a plane outside a ball

A smooth function of three-space which is the third coordinate outside a ball is, up to a positive
factor, a smooth function of the three-sphere, the third coordinate near the pole.  So a surface of
space which is a plane outside a ball is capped by the point at infinity.

## Main definitions and results

* `FurtherProofs.StabilisationBall.cap κ`: the function of the sphere.
* `FurtherProofs.StabilisationBall.IsFlatOutside κ R`: the functions considered.
* `FurtherProofs.StabilisationBall.IsFlatOutside.contMDiff_cap`,
  `FurtherProofs.StabilisationBall.IsFlatOutside.mfderiv_cap_ne_zero`.
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.StabilisationBall

private abbrev Space := EuclideanSpace ℝ (Fin 3)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The function of the sphere with the signs of `κ`; it vanishes at the pole. -/
def cap (κ : Space → ℝ) (y : S3) : ℝ := (1 - y.1 3) * κ (Knot.stereoProj y.1)

/-- The function `κ` is smooth without critical zeros, and is the third coordinate outside the ball
of radius `R`. -/
structure IsFlatOutside (κ : Space → ℝ) (R : ℝ) : Prop where
  pos : 0 < R
  contDiff : ContDiff ℝ ∞ κ
  fderiv_ne_zero : ∀ x, κ x = 0 → fderiv ℝ κ x ≠ 0
  eq_coord : ∀ x, R ≤ ‖x‖ → κ x = x 2

variable {κ : Space → ℝ} {R : ℝ}

/-- The factor of the cap at an image point. -/
theorem one_sub_stereoInv_pos (x : Space) : 0 < 1 - (Knot.stereoInv x).1 3 := by
  have h : (Knot.stereoInv x).1 3 ≤ 1 := by
    have h1 := EuclideanSpace.norm_eq (Knot.stereoInv x).1
    have h2 : ‖(Knot.stereoInv x).1‖ = 1 := mem_sphere_zero_iff_norm.1 (Knot.stereoInv x).2
    have h3 := Knot.norm_sq_eq_sum_four (Knot.stereoInv x).1
    rw [h2] at h3
    nlinarith [sq_nonneg ((Knot.stereoInv x).1 0), sq_nonneg ((Knot.stereoInv x).1 1),
      sq_nonneg ((Knot.stereoInv x).1 2)]
  exact sub_pos.2 (h.lt_of_ne (Knot.stereoInv_apply_three_ne_one x))

theorem cap_stereoInv (x : Space) :
    cap κ (Knot.stereoInv x) = (1 - (Knot.stereoInv x).1 3) * κ x := by
  rw [cap, Knot.stereoProj_stereoInv]

theorem cap_stereoInv_pos_iff (x : Space) : 0 < cap κ (Knot.stereoInv x) ↔ 0 < κ x := by
  rw [cap_stereoInv, mul_pos_iff_of_pos_left (one_sub_stereoInv_pos x)]

theorem cap_stereoInv_neg_iff (x : Space) : cap κ (Knot.stereoInv x) < 0 ↔ κ x < 0 := by
  rw [cap_stereoInv, mul_neg_iff]
  have h := one_sub_stereoInv_pos x
  constructor
  · rintro (h' | h')
    · exact h'.2
    · exact absurd h'.1 h.not_gt
  · exact fun h' => .inl ⟨h, h'⟩

theorem cap_stereoInv_eq_zero_iff (x : Space) : cap κ (Knot.stereoInv x) = 0 ↔ κ x = 0 := by
  rw [cap_stereoInv, mul_eq_zero, or_iff_right (one_sub_stereoInv_pos x).ne']

theorem cap_of_pole {y : S3} (hy : y.1 3 = 1) : cap κ y = 0 := by
  rw [cap, hy, sub_self, zero_mul]

/-- A diffeomorphism of space keeps the critical points of a function. -/
theorem fderiv_comp_ne_zero (hκ : ContDiff ℝ ∞ κ) (G : Space ≃ₘ[ℝ] Space) {x : Space}
    (h : fderiv ℝ κ (G x) ≠ 0) : fderiv ℝ (fun y => κ (G y)) x ≠ 0 := fun h0 => by
  have hd : DifferentiableAt ℝ κ (G x) := hκ.differentiable (by simp) _
  have hGd : DifferentiableAt ℝ G x := G.contDiff.differentiable (by simp) _
  have hGs : DifferentiableAt ℝ G.symm (G x) := G.symm.contDiff.differentiable (by simp) _
  rw [show (fun x => κ (G x)) = κ ∘ G from rfl, fderiv_comp x hd hGd] at h0
  have h1 : (fderiv ℝ G x).comp (fderiv ℝ G.symm (G x)) = ContinuousLinearMap.id ℝ Space := by
    have h2 := fderiv_comp (G x) (f := G.symm) (g := G)
      (by rw [G.symm_apply_apply]; exact hGd) hGs
    rw [G.symm_apply_apply] at h2
    rw [← h2, show (G ∘ G.symm : Space → Space) = id from funext G.apply_symm_apply, fderiv_id]
  refine h (ContinuousLinearMap.ext fun v => ?_)
  have h3 := DFunLike.congr_fun h0 (fderiv ℝ G.symm (G x) v)
  have h4 := DFunLike.congr_fun h1 v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h3 h4
  rwa [h4] at h3

/-- The pole. -/
def pole : S3 := ⟨EuclideanSpace.single 3 1, by simp⟩

theorem pole_apply : pole.1 3 = 1 := by simp [pole]

/-- There is one pole. -/
theorem eq_of_apply_three {y y' : S3} (hy : y.1 3 = 1) (hy' : y'.1 3 = 1) : y = y' := by
  have key : ∀ z : S3, z.1 3 = 1 → ∀ i : Fin 4, i ≠ 3 → z.1 i = 0 := fun z hz i hi => by
    have h1 := Knot.norm_sq_eq_sum_four z.1
    rw [mem_sphere_zero_iff_norm.1 z.2, hz] at h1
    refine (pow_eq_zero_iff two_ne_zero).1 (le_antisymm ?_ (sq_nonneg _))
    fin_cases i
    exacts [by simp; nlinarith [sq_nonneg (z.1 1), sq_nonneg (z.1 2)],
      by simp; nlinarith [sq_nonneg (z.1 0), sq_nonneg (z.1 2)],
      by simp; nlinarith [sq_nonneg (z.1 0), sq_nonneg (z.1 1)], absurd rfl hi]
  refine Subtype.ext (PiLp.ext fun i => ?_)
  by_cases hi : i = 3
  · rw [hi, hy, hy']
  · rw [key y hy i hi, key y' hy' i hi]

/-- A point of the sphere is the pole or an image point. -/
theorem exists_stereoInv_eq {y : S3} (hy : y.1 3 ≠ 1) : ∃ x, Knot.stereoInv x = y :=
  (Knot.range_stereoInv ▸ hy : y ∈ range Knot.stereoInv)

/-- The projection from the pole is smooth off the pole. -/
theorem contDiffAt_stereoProj {v : EuclideanSpace ℝ (Fin 4)} (hv : v 3 ≠ 1) :
    ContDiffAt ℝ ∞ Knot.stereoProj v := by
  have hc : ∀ i : Fin 4, ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 4) => v i) v :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  unfold Knot.stereoProj
  refine ((contDiffAt_const.sub (hc 3)).inv (sub_ne_zero.2 (Ne.symm hv))).smul ?_
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  exacts [hc 0, hc 1, hc 2]

namespace IsFlatOutside

variable (h : IsFlatOutside κ R)
include h

/-- Near the pole the cap is the third coordinate. -/
theorem eventually_cap_eq {p : S3} (hp : p.1 3 = 1) : ∀ᶠ y : S3 in 𝓝 p, cap κ y = y.1 2 := by
  have hC : IsClosed (Knot.stereoInv '' closedBall 0 R) :=
    ((isCompact_closedBall 0 R).image Knot.continuous_stereoInv).isClosed
  have hpC : p ∉ Knot.stereoInv '' closedBall 0 R := by
    rintro ⟨x, -, rfl⟩
    exact Knot.stereoInv_apply_three_ne_one x hp
  filter_upwards [hC.isOpen_compl.mem_nhds hpC] with y hy
  by_cases h3 : y.1 3 = 1
  · rw [cap_of_pole h3]
    have h1 := Knot.norm_sq_eq_sum_four y.1
    rw [mem_sphere_zero_iff_norm.1 y.2, h3] at h1
    have h2 : y.1 2 ^ 2 ≤ 0 := by nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 1)]
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h2 (sq_nonneg _)) |>.symm
  · obtain ⟨x, rfl⟩ := exists_stereoInv_eq h3
    have hx : R ≤ ‖x‖ := le_of_lt (not_le.1 fun hx => hy ⟨x, mem_closedBall_zero_iff.2 hx, rfl⟩)
    rw [cap_stereoInv, h.eq_coord x hx, Knot.stereoInv_apply]
    have : (‖x‖ ^ 2 + 1 : ℝ) ≠ 0 := by positivity
    simp
    field_simp
    ring

/-- The cap is smooth. -/
theorem contMDiff_cap : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (cap κ) := fun y => by
  have hfin : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hc : ∀ i : Fin 4, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 4) => v i :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  by_cases h3 : y.1 3 = 1
  · exact ((hc 2).contMDiff.comp contMDiff_coe_sphere y).congr_of_eventuallyEq
      (h.eventually_cap_eq h3)
  · have hproj := contDiffAt_stereoProj h3
    have hg : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 4) =>
        (1 - v 3) * κ (Knot.stereoProj v)) y.1 :=
      (contDiffAt_const.sub (hc 3).contDiffAt).mul (h.contDiff.contDiffAt.comp _ hproj)
    exact hg.contMDiffAt.comp y contMDiff_coe_sphere.contMDiffAt

/-- The cap has no critical zeros. -/
theorem mfderiv_cap_ne_zero {y : S3} (hy : cap κ y = 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (cap κ) y ≠ 0 := fun hd => by
  have hfin : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hdiff := (h.contMDiff_cap y).mdifferentiableAt (by simp)
  by_cases h3 : y.1 3 = 1
  · -- along a great circle through the pole the cap is the sine
    let v : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => !₂[0, 0, Real.sin t, Real.cos t]
    have hv : ∀ t, v t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun t => by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        Knot.norm_sq_eq_sum_four]
      simp [v]
    have hvc : ContDiff ℝ ∞ v := contDiff_euclidean.2 fun i => by
      fin_cases i
      exacts [contDiff_const, contDiff_const, Real.contDiff_sin, Real.contDiff_cos]
    let c : ℝ → S3 := fun t => ⟨v t, hv t⟩
    have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c := ContMDiff.codRestrict_sphere hvc.contMDiff hv
    have hc0 : c 0 = y := Subtype.ext <| by
      have h1 := Knot.norm_sq_eq_sum_four y.1
      rw [mem_sphere_zero_iff_norm.1 y.2, h3] at h1
      have hz : ∀ i : Fin 4, y.1 i ^ 2 ≤ 0 → y.1 i = 0 := fun i hi =>
        (pow_eq_zero_iff two_ne_zero).1 (le_antisymm hi (sq_nonneg _))
      ext i
      fin_cases i
      · simpa [c, v] using (hz 0 (by nlinarith [sq_nonneg (y.1 1), sq_nonneg (y.1 2)])).symm
      · simpa [c, v] using (hz 1 (by nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 2)])).symm
      · simpa [c, v] using (hz 2 (by nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 1)])).symm
      · simpa [c, v] using h3.symm
    subst hc0
    have heq : cap κ ∘ c =ᶠ[𝓝 0] Real.sin := by
      filter_upwards [hc.continuous.continuousAt.eventually (h.eventually_cap_eq h3)] with t ht
      simpa [c, v] using ht
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (cap κ ∘ c) 0 = 0 := by
      rw [mfderiv_comp _ hdiff ((hc 0).mdifferentiableAt (by simp)), hd]
      exact ContinuousLinearMap.zero_comp _
    rw [mfderiv_eq_fderiv, heq.fderiv_eq] at h1
    have h2 : deriv Real.sin 0 = 0 := by rw [← fderiv_apply_one_eq_deriv, h1]; rfl
    simp at h2
  · obtain ⟨x, rfl⟩ := exists_stereoInv_eq h3
    have hx : κ x = 0 := (cap_stereoInv_eq_zero_iff x).1 hy
    refine h.fderiv_ne_zero x hx ?_
    have h1 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (cap κ ∘ Knot.stereoInv) x = 0 := by
      rw [mfderiv_comp x hdiff (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp)), hd]
      exact ContinuousLinearMap.zero_comp _
    have h2 : cap κ ∘ Knot.stereoInv = fun x => (1 - (Knot.stereoInv x).1 3) * κ x :=
      funext cap_stereoInv
    have hf : DifferentiableAt ℝ (fun x => 1 - (Knot.stereoInv x).1 3) x :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.comp
        Knot.contDiff_coe_stereoInv).differentiable (by simp) x).const_sub 1
    rw [h2, mfderiv_eq_fderiv, fderiv_fun_mul hf (h.contDiff.differentiable (by simp) x), hx,
      zero_smul, add_zero] at h1
    exact (smul_eq_zero.1 h1).resolve_left (one_sub_stereoInv_pos x).ne'

end IsFlatOutside

end FurtherProofs.StabilisationBall

end
