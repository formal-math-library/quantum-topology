/-
Critical points of a smoothed corner over a critical point of the side.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Middle.LowPoints
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Middle.Weights

/-!
# Lifted critical points

Where the smooth maximum of `-h` and `h + 2 δ ν` is `δ ν + softAbs ε (h + δ ν)` and `ν` is constant
along a vector `v` along which `h` moves, its critical points are the critical points of `ν` on
`h + δ ν = 0`.  If the second derivative of `ν` there has `v` for kernel and is positive on a
plane, they are non-degenerate and low.

## Main definitions and results

* `HandleCalculus.Trisect.softMax_neg_eq`: the smooth maximum of `-h` and `h + 2 δ ν`.
* `HandleCalculus.Trisect.IsLowLift ν v x`.
* `HandleCalculus.Trisect.eq_zero_of_isCriticalPoint_corner`: the critical points of the corner.
* `HandleCalculus.Trisect.IsLowLift.isLowPoint_corner`: they are non-degenerate and low.
-/

noncomputable section

open Set Filter Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The smooth maximum of `-h` and `h + 2 δ ν`. -/
theorem softMax_neg_eq (ε δ h ν : ℝ) :
    softMax ε (-h) (h + 2 * δ * ν) = δ * ν + softAbs ε (h + δ * ν) := by
  rw [softMax, ← softAbs_neg ε (h + δ * ν)]
  congr 1
  · ring
  · congr 1; ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]

/-- The second derivative of `ν` at `x` has exactly the multiples of `v` for kernel and is
positive on a plane. -/
structure IsLowLift (ν : M → ℝ) (v : E4) (x : M) : Prop where
  /-- The vector is in the kernel, on either side. -/
  mem_ker : ∀ w, chartHessian (𝓡 4) ν x v w = 0 ∧ chartHessian (𝓡 4) ν x w v = 0
  /-- Nothing else is. -/
  eq_smul : ∀ w, (∀ u, chartHessian (𝓡 4) ν x w u = 0) → ∃ c : ℝ, c • v = w
  /-- It is positive on a plane. -/
  exists_plane : ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E4,
    ∀ u, u ≠ 0 → 0 < chartHessian (𝓡 4) ν x (L u) (L u)

/-- The differential read in the preferred chart. -/
theorem differential_eq_fderiv {u : M → ℝ} {x : M} (hu : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) u x) :
    differential (𝓡 4) 𝓘(ℝ, ℝ) u x =
      fderiv ℝ (u ∘ (extChartAt (𝓡 4) x).symm) (extChartAt (𝓡 4) x x) := by
  rw [differential, hu.mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  rfl

variable [IsManifold (𝓡 4) ∞ M] {h ν : M → ℝ} {δ ε : ℝ} {x : M}

omit [IsManifold (𝓡 4) ∞ M] in
/-- The differential of the corner. -/
theorem differential_corner (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hν : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ν) (δ ε : ℝ) (x : M) :
    differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => δ * ν y + softAbs ε (h y + δ * ν y)) x =
      δ • differential (𝓡 4) 𝓘(ℝ, ℝ) ν x + softSign ε (h x + δ * ν x) •
        (differential (𝓡 4) 𝓘(ℝ, ℝ) h x + δ • differential (𝓡 4) 𝓘(ℝ, ℝ) ν x) := by
  have h1 := ((hh x).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := ((hν x).mdifferentiableAt (by simp)).hasMFDerivAt
  refine (((h2.const_smul δ).add ((hasDerivAt_softAbs ε _).hasFDerivAt.hasMFDerivAt.comp x
    (h1.add (h2.const_smul δ)))).congr_mfderiv ?_).mfderiv
  ext u
  show _ + _ * softSign ε _ = _ + softSign ε _ * _
  congr 1
  exact mul_comm _ _

omit [IsManifold (𝓡 4) ∞ M] in
/-- A critical point of the corner at which `ν` is constant along a vector moving `h` is a
critical point of `ν` on `h + δ ν = 0`. -/
theorem eq_zero_of_isCriticalPoint_corner (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hν : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ν) (hδ : δ ≠ 0) (hε : 0 < ε) {v : E4}
    (hv : differential (𝓡 4) 𝓘(ℝ, ℝ) ν x v = 0) (hhv : differential (𝓡 4) 𝓘(ℝ, ℝ) h x v ≠ 0)
    (hc : IsCriticalPoint (𝓡 4) (fun y => δ * ν y + softAbs ε (h y + δ * ν y)) x) :
    h x + δ * ν x = 0 ∧ IsCriticalPoint (𝓡 4) ν x := by
  have e := differential_corner hh hν δ ε x
  rw [show differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => δ * ν y + softAbs ε (h y + δ * ν y)) x = 0 from
    hc.2] at e
  have h0 : softSign ε (h x + δ * ν x) = 0 := by
    have := DFunLike.congr_fun e v
    simp only [zero_apply, add_apply, smul_apply, hv, smul_eq_mul, mul_zero, add_zero,
      zero_add] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hhv
  rw [h0, zero_smul, add_zero] at e
  exact ⟨(softSign_eq_zero_iff hε).1 h0, (hν x).mdifferentiableAt (by simp),
    ((smul_eq_zero.1 e.symm).resolve_left hδ)⟩

omit [IsManifold (𝓡 4) ∞ M] in
/-- The second derivative of the corner at a critical point of `ν` on `h + δ ν = 0`. -/
theorem chartHessian_corner (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hν : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ν) (hε : 0 < ε) (hu : h x + δ * ν x = 0)
    (hc : IsCriticalPoint (𝓡 4) ν x) (w u : E4) :
    chartHessian (𝓡 4) (fun y => δ * ν y + softAbs ε (h y + δ * ν y)) x w u =
      δ * chartHessian (𝓡 4) ν x w u + deriv (softSign ε) 0 *
        (differential (𝓡 4) 𝓘(ℝ, ℝ) h x w * differential (𝓡 4) 𝓘(ℝ, ℝ) h x u) := by
  set z₀ := extChartAt (𝓡 4) x x
  set n := ν ∘ (extChartAt (𝓡 4) x).symm
  set p := h ∘ (extChartAt (𝓡 4) x).symm
  have hz : (extChartAt (𝓡 4) x).symm z₀ = x := extChartAt_to_inv x
  have hsm : ∀ {f : M → ℝ}, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f →
      ContDiffAt ℝ 2 (f ∘ (extChartAt (𝓡 4) x).symm) z₀ := fun hf =>
    contDiffAt_comp_extChartAt_symm BoundarylessManifold.isInteriorPoint
      ((hf x).of_le (WithTop.coe_le_coe.2 le_top))
  have hd : ∀ {g : E4 → ℝ}, ContDiffAt ℝ 2 g z₀ → ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ g z :=
    fun hg => (hg.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have hu0 : p z₀ + δ * n z₀ = 0 := by
    show h ((extChartAt (𝓡 4) x).symm z₀) + δ * ν ((extChartAt (𝓡 4) x).symm z₀) = 0
    rw [hz, hu]
  have hev : fderiv ℝ (fun z => δ * n z + softAbs ε (p z + δ * n z)) =ᶠ[𝓝 z₀] fun z =>
      δ • fderiv ℝ n z + softSign ε (p z + δ * n z) • (fderiv ℝ p z + δ • fderiv ℝ n z) := by
    filter_upwards [hd (hsm hν), hd (hsm hh)] with z h2 h1
    exact ((h2.hasFDerivAt.const_mul δ).add ((hasDerivAt_softAbs ε _).comp_hasFDerivAt z
      (h1.hasFDerivAt.add (h2.hasFDerivAt.const_mul δ)))).fderiv
  have hn0 : fderiv ℝ n z₀ = 0 := by
    rw [← differential_eq_fderiv hc.1]
    exact hc.2
  have hp0 : fderiv ℝ p z₀ = differential (𝓡 4) 𝓘(ℝ, ℝ) h x :=
    (differential_eq_fderiv ((hh x).mdifferentiableAt (by simp))).symm
  have d2 : ∀ {g : E4 → ℝ}, ContDiffAt ℝ 2 g z₀ →
      HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) z₀) z₀ := fun hg =>
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hs : HasFDerivAt (fun z => softSign ε (p z + δ * n z))
      (deriv (softSign ε) 0 • fderiv ℝ p z₀) z₀ := by
    have h1 : HasFDerivAt (fun z => p z + δ * n z) (fderiv ℝ p z₀) z₀ := by
      exact (((hsm hh).differentiableAt (by norm_num)).hasFDerivAt.fun_add
        (((hsm hν).differentiableAt (by norm_num)).hasFDerivAt.const_mul δ)).congr_fderiv
          (by rw [hn0, smul_zero, add_zero])
    refine HasDerivAt.comp_hasFDerivAt (h₂ := softSign ε) z₀ ?_ h1
    rw [hu0]
    exact ((contDiff_softSign ε).differentiable (by simp) 0).hasDerivAt
  have hfull : HasFDerivAt (fun z => δ • fderiv ℝ n z + softSign ε (p z + δ * n z) •
      (fderiv ℝ p z + δ • fderiv ℝ n z)) _ z₀ :=
    ((d2 (hsm hν)).fun_const_smul δ).fun_add
      (hs.fun_smul ((d2 (hsm hh)).fun_add ((d2 (hsm hν)).fun_const_smul δ)))
  rw [chartHessian, show (fun y => δ * ν y + softAbs ε (h y + δ * ν y)) ∘
      (extChartAt (𝓡 4) x).symm = fun z => δ * n z + softAbs ε (p z + δ * n z) from rfl,
    hev.fderiv_eq, hfull.fderiv, (softSign_eq_zero_iff hε).2 hu0, zero_smul, zero_add]
  simp only [n, p] at hn0 hp0 ⊢
  rw [hn0, hp0, smul_zero, add_zero]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, chartHessian,
    z₀]
  ring

omit [IsManifold (𝓡 4) ∞ M] in
/-- Over a low lift the corner has a non-degenerate low critical point. -/
theorem IsLowLift.isLowPoint_corner {v : E4} (hl : IsLowLift ν v x)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h) (hν : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ν) (hδ : 0 < δ)
    (hε : 0 < ε) (hu : h x + δ * ν x = 0) (hc : IsCriticalPoint (𝓡 4) ν x)
    (hhv : differential (𝓡 4) 𝓘(ℝ, ℝ) h x v ≠ 0) :
    IsNondegenerateCriticalPoint (𝓡 4) (fun y => δ * ν y + softAbs ε (h y + δ * ν y)) x ∧
      IsLowPoint (fun y => δ * ν y + softAbs ε (h y + δ * ν y)) x := by
  have hH := chartHessian_corner hh hν hε hu hc
  have hσ := deriv_softSign_zero_pos hε
  have hsm : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun y => δ * ν y + softAbs ε (h y + δ * ν y) :=
    (contMDiff_const.mul hν).add
      ((contDiff_softAbs ε).contMDiff.comp (hh.add (contMDiff_const.mul hν)))
  refine ⟨⟨BoundarylessManifold.isInteriorPoint, (hsm x).of_le (WithTop.coe_le_coe.2 le_top),
    ⟨(hsm x).mdifferentiableAt (by simp), ?_⟩, fun w hw => ?_⟩, ?_⟩
  · show differential (𝓡 4) 𝓘(ℝ, ℝ) _ x = 0
    rw [differential_corner hh hν δ ε x, (softSign_eq_zero_iff hε).2 hu, zero_smul, add_zero,
      show differential (𝓡 4) 𝓘(ℝ, ℝ) ν x = 0 from hc.2, smul_zero]
  · have h0 : differential (𝓡 4) 𝓘(ℝ, ℝ) h x w = 0 := by
      have := hw v
      rw [hH, (hl.mem_ker w).2, mul_zero, zero_add] at this
      exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hσ.ne')).resolve_right hhv
    obtain ⟨c, rfl⟩ := hl.eq_smul w fun u => by
      have := hw u
      rw [hH, h0, zero_mul, mul_zero, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left hδ.ne'
    rw [map_smul, smul_eq_mul] at h0
    rw [(mul_eq_zero.1 h0).resolve_right hhv, zero_smul]
  · obtain ⟨L, hL⟩ := hl.exists_plane
    set P : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        (ContinuousLinearMap.pi ![EuclideanSpace.proj 0, EuclideanSpace.proj 1])
    refine ⟨L.comp P + (EuclideanSpace.proj (2 : Fin 3)).smulRight v, fun w hw => ?_⟩
    set y : E4 := (L.comp P + (EuclideanSpace.proj (2 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight v : EuclideanSpace ℝ (Fin 3) →L[ℝ] E4) w with hy
    have e : chartHessian (𝓡 4) ν x y y = chartHessian (𝓡 4) ν x (L (P w)) (L (P w)) := by
      simp [hy, (hl.mem_ker _).1, (hl.mem_ker _).2]
    rw [hH, e]
    by_cases hP : P w = 0
    · have e0 : ∀ k, P w k = 0 := fun k => by rw [hP]; rfl
      have h2 : w 2 ≠ 0 := fun h2 => hw <| by
        ext k
        fin_cases k
        · simpa [P] using e0 0
        · simpa [P] using e0 1
        · exact h2
      have : y = w 2 • v := by simp [hy, hP]
      rw [hP, this]
      simp only [map_zero, mul_zero, zero_add, map_smul, smul_eq_mul]
      exact mul_pos hσ (mul_self_pos.2 (mul_ne_zero h2 hhv))
    · exact add_pos_of_pos_of_nonneg (mul_pos hδ (hL _ hP))
        (mul_nonneg hσ.le (mul_self_nonneg _))

end HandleCalculus.Trisect

end
