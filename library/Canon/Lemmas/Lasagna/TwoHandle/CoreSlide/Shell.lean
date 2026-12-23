/-
The coordinates of a handle chart on the shrunk 0-handle.
-/
import Canon.Lemmas.Lasagna.TwoHandle.ChartExists.RadialTube
import Canon.Lemmas.Lasagna.TwoHandle.InnerBall
import Canon.Lemmas.Lasagna.TwoHandle.Standard
import Canon.Lemmas.Lasagna.UnitBall.Split

/-!
# The shell in the coordinates of a handle chart

The point `ρ • T i (t, z)` of the unit ball, shrunk by `r` and put into the 0-handle, is the point
of first coordinate `(2 - r ρ) e^{it}` and second coordinate `z` of the `i`-th chart, and the
scaled parallel fields are the constant fields of the second coordinate.

## Main results

* `Lasagna.apply_shellArg`: the point in the radial coordinates.
* `Lasagna.radialField_parallel_eq_radialTube`: the parallel field in the radial coordinates.
* `Lasagna.HandleChart.apply_shellArg`: the point in the chart.
* `Lasagna.HandleChart.tangentMap_radialField`: the parallel field in the chart.
* `Lasagna.HandleChart.mem_image_ball`: the points of a chart in a shrunk 0-handle.
* `Lasagna.HandleChart.radialTube_of_eq`: the points of a chart in the open 0-handle.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter Function

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L}

/-- The first coordinate of the points of radius `ρ` over the parameter `t`. -/
def shellArg (ρ t : ℝ) : ℂ := ((2 - ρ : ℝ) : ℂ) * Complex.exp (t * Complex.I)

theorem norm_shellArg {ρ : ℝ} (h : ρ ≤ 2) (t : ℝ) : ‖shellArg ρ t‖ = 2 - ρ := by
  rw [shellArg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]

/-- A point of the plane has the coordinate of its radius and argument. -/
theorem shellArg_arg (w : ℂ) : shellArg (2 - ‖w‖) w.arg = w := by
  rw [shellArg, sub_sub_cancel, Complex.norm_mul_exp_arg_mul_I]

/-- The radial coordinates of the point. -/
theorem apply_shellArg (i : Fin m) {ρ : ℝ} (h : ρ < 2) (t : ℝ) (z : ℂ) :
    radialTube T i (shellArg ρ t, z) = ρ • (T i (t, z) : EuclideanSpace ℝ (Fin 4)) := by
  rw [radialTube, norm_shellArg h.le, sub_sub_cancel, shellArg,
    Complex.arg_real_mul _ (by linarith), Complex.arg_exp_mul_I]
  congr 2
  have h : Periodic (fun u => T i (u, z)) (2 * Real.pi) := fun u => T.periodic i u z
  rw [← self_sub_toIocDiv_zsmul]
  exact h.sub_zsmul_eq _

theorem shellArg_mem_radialDomain {ρ : ℝ} (h0 : 0 < ρ) (h : ρ < 2) (t : ℝ) (z : ℂ) :
    (shellArg ρ t, z) ∈ radialDomain := by
  have hn := norm_shellArg h.le t
  refine ⟨fun e => ?_, by rw [hn]; linarith⟩
  rw [show shellArg ρ t = 0 from e, norm_zero] at hn
  linarith

/-- The scaled parallel field in the radial coordinates. -/
theorem radialField_parallel_eq_radialTube (i : Fin m) {ρ : ℝ} (h0 : 0 < ρ) (h : ρ < 2) (t : ℝ)
    (z v : ℂ) :
    radialField ρ (T.parallelField z v i t) =
      ⟨radialTube T i (shellArg ρ t, z), fderiv ℝ (radialTube T i) (shellArg ρ t, z) (0, v)⟩ := by
  have hd := ((contDiffAt_radialTube (T := T) (i := i)
    (shellArg_mem_radialDomain h0 h t z)).differentiableAt (by simp)).hasFDerivAt
  have hcurve : HasDerivAt (fun s : ℝ => ((shellArg ρ t, z + s • v) : ℂ × ℂ)) (0, v) 0 := by
    refine (hasDerivAt_const (0 : ℝ) _).prodMk ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have h1 := hd.comp_hasDerivAt_of_eq (0 : ℝ) hcurve (by simp)
  have hT : HasFDerivAt (fun p : ℝ × ℂ => (T i p : EuclideanSpace ℝ (Fin 4)))
      (fderiv ℝ (fun p : ℝ × ℂ => (T i p : EuclideanSpace ℝ (Fin 4))) (t, z)) (t, z) :=
    ((T.contDiff_coe i).differentiable (by simp) _).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => ((t, z + s • v) : ℝ × ℂ)) (0, v) 0 := by
    refine (hasDerivAt_const (0 : ℝ) _).prodMk ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have h2 := (hT.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).const_smul ρ
  have e : fderiv ℝ (radialTube T i) (shellArg ρ t, z) (0, v) =
      ρ • fderiv ℝ (fun p : ℝ × ℂ => (T i p : EuclideanSpace ℝ (Fin 4))) (t, z) (0, v) :=
    h1.unique (h2.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => apply_shellArg i h t (z + s • v)))
  rw [e, apply_shellArg i h t z, radialField, tangentMap_smul_apply]
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  refine congrArg (fun x => ρ • x) ?_
  rw [Manifold.fderiv_coe_sphere_comp ((T.contMDiff_self i).mdifferentiableAt (by simp))]
  refine congrArg (fun x => mvfderiv (𝓡 3)
    (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
    (T i (t, z)) x) ?_
  show mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (t, z) ((0 : ℝ), v) = _
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]

namespace HandleChart

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W} (H : HandleChart o g η T)

/-- Outside the unit circle the chart is the 0-handle in radial coordinates. -/
theorem apply_eq_radialTube (i : Fin m) {q : ℂ × ℂ} (h1 : 1 ≤ ‖q.1‖) (h2 : ‖q.1‖ < 2)
    (h3 : ‖q.2‖ < 1) : H i q = g (radialTube T i q) :=
  H.eq_radial' i q.1 q.2 h1 h2 h3

/-- The point in the chart. -/
theorem apply_shellArg (i : Fin m) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) (t : ℝ) {z : ℂ}
    (hz : ‖z‖ < 1) : H i (shellArg ρ t, z) = g (ρ • (T i (t, z) : EuclideanSpace ℝ (Fin 4))) := by
  have hn : ‖shellArg ρ t‖ = 2 - ρ := norm_shellArg (by linarith) t
  rw [H.apply_eq_radialTube i (by rw [hn]; linarith) (by rw [hn]; linarith) hz,
    Lasagna.apply_shellArg i (by linarith)]

/-- The parallel field, shrunk by `r` into the 0-handle, is the constant field of the chart. -/
theorem tangentMap_radialField (hm : IsHandleMaps o T g η) (i : Fin m) {r ρ : ℝ} (h0 : 0 < r * ρ)
    (h1 : r * ρ < 1) (t : ℝ) {z : ℂ} (hz : ‖z‖ < 1) (v : ℂ) :
    tangentMap (𝓡 4) (𝓡∂ 4) (fun x => g (r • x)) (radialField ρ (T.parallelField z v i t)) =
      H.push i (shellArg (r * ρ) t, z) (0, v) := by
  set q : ℂ × ℂ := (shellArg (r * ρ) t, z)
  have hn : ‖shellArg (r * ρ) t‖ = 2 - r * ρ := norm_shellArg (by linarith) t
  have hqd : q ∈ handleDomain :=
    ⟨mem_ball_zero_iff.2 (by rw [hn]; linarith), mem_ball_zero_iff.2 hz⟩
  have hqr : q ∈ radialDomain := shellArg_mem_radialDomain h0 (by linarith) t z
  have hgd : MDifferentiableAt (𝓡 4) (𝓡∂ 4) g (radialTube T i q) :=
    (hm.isLocalDiffeomorphAt_ball (by
      rw [norm_radialTube T i hqr.2.le]
      show 2 - ‖shellArg (r * ρ) t‖ < 1
      rw [hn]; linarith)).mdifferentiableAt (by simp)
  have he : (H i : ℂ × ℂ → W) =ᶠ[𝓝 q] g ∘ radialTube T i := by
    filter_upwards [continuous_fst.norm.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (show 1 < ‖q.1‖ by show 1 < ‖shellArg (r * ρ) t‖; rw [hn]; linarith) hqr.2),
      (isOpen_ball.preimage continuous_snd).mem_nhds (show q.2 ∈ ball (0 : ℂ) 1 from hqd.2)]
      with y hy hy'
    exact H.apply_eq_radialTube i hy.1.le hy.2 (mem_ball_zero_iff.1 hy')
  have hpush : ∀ u : ℂ × ℂ, H.push i q u =
      tangentMap (𝓡 4) (𝓡∂ 4) g ⟨radialTube T i q, fderiv ℝ (radialTube T i) q u⟩ := fun u => by
    refine Bundle.TotalSpace.ext (H.apply_eq_radialTube i ?_ hqr.2 hz) (heq_of_eq ?_)
    · show 1 ≤ ‖shellArg (r * ρ) t‖
      rw [hn]; linarith
    show mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i) q u = _
    have e := mfderiv_comp q hgd
      ((contDiffAt_radialTube (T := T) (i := i) hqr).differentiableAt (by simp)).mdifferentiableAt
    rw [mfderiv_eq_fderiv] at e
    rw [he.mfderiv_eq, e]
    rfl
  rw [hpush, ← radialField_parallel_eq_radialTube i h0 (by linarith)]
  refine (tangentMap_comp_at (I' := 𝓡 4) (g := g) (f := fun x : EuclideanSpace ℝ (Fin 4) => r • x)
    (radialField ρ (T.parallelField z v i t))
    (by
      rw [show r • (radialField ρ (T.parallelField z v i t)).proj = radialTube T i q from
        (smul_smul r ρ (T i (t, z) : EuclideanSpace ℝ (Fin 4))).trans
          (Lasagna.apply_shellArg i (by linarith) t z).symm]
      exact hgd)
    ((contDiff_id.const_smul r).contMDiff.mdifferentiableAt (n := ∞) (by simp))).trans ?_
  refine congrArg _ ?_
  rw [radialField, radialField, tangentMap_smul_apply, tangentMap_smul_apply,
    tangentMap_smul_apply]
  exact Bundle.TotalSpace.ext (smul_smul r ρ _) (heq_of_eq (smul_smul r ρ _))

/-- The points of a chart whose first coordinate has norm above `2 - r` lie in `g (r B)`. -/
theorem mem_image_ball (i : Fin m) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {w z : ℂ} (hw : 2 - r < ‖w‖)
    (hw' : ‖w‖ < 2) (hz : ‖z‖ < 1) :
    H i (w, z) ∈ (fun x => g (r • x)) '' ball (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  refine ⟨r⁻¹ • radialTube T i (w, z), ?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h0.le,
      norm_radialTube T i (show ‖w‖ ≤ 2 from hw'.le), inv_mul_lt_iff₀ h0]
    show 2 - ‖w‖ < r * 1
    linarith
  · show g (r • r⁻¹ • radialTube T i (w, z)) = _
    rw [smul_inv_smul₀ h0.ne']
    exact (H.apply_eq_radialTube i (show 1 ≤ ‖w‖ by linarith) hw' hz).symm

/-- A point of a chart in the open 0-handle lies outside the unit circle and has these radial
coordinates. -/
theorem radialTube_of_eq (hm : IsHandleMaps o T g η) (i : Fin m) {q : ℂ × ℂ}
    (hq : q ∈ handleDomain) {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ < 1) (he : H i q = g y) :
    1 < ‖q.1‖ ∧ radialTube T i q = y ∧ ‖q.1‖ = 2 - ‖y‖ := by
  have hq2 : ‖q.2‖ < 1 := mem_ball_zero_iff.1 hq.2
  have hq1 : ‖q.1‖ < 2 := mem_ball_zero_iff.1 hq.1
  have h1 : 1 < ‖q.1‖ := by
    by_contra h
    exact H.notMem_ball' i q.1 q.2 (not_lt.1 h) hq2 ⟨y, mem_ball_zero_iff.2 hy, he.symm⟩
  have e : radialTube T i q = y := by
    refine hm.injOn_ball (mem_closedBall_zero_iff.2 ?_) (mem_closedBall_zero_iff.2 hy.le)
      ((H.apply_eq_radialTube i h1.le hq1 hq2).symm.trans he)
    rw [norm_radialTube T i hq1.le]
    linarith
  refine ⟨h1, e, ?_⟩
  have h := congrArg norm e
  rw [norm_radialTube T i hq1.le] at h
  linarith

end HandleChart

end Lasagna

end
