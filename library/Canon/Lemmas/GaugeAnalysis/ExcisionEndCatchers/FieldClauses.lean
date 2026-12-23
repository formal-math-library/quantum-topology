/-
Almost complex structures that vary from point to point.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
import Canon.Lemmas.TopologicalTheories.Excision.FlatChart
import Canon.Lemmas.TopologicalTheories.Excision.LineModel
import Canon.Lemmas.TopologicalTheories.Excision.PlaneModel

/-!
# Almost complex structures that turn

The structures `cos θ I + sin θ K`, with `I : e₀ ↦ e₁, e₂ ↦ e₃` and `K : e₀ ↦ e₂, e₃ ↦ e₁`, are
orthogonal and positive.  About a singular plane an angle that is odd under the half turn gives a
structure of the bifold, provided it is smooth up to the plane; on flat space the angle must be
smooth, not only continuous.

## Main results

* `GaugeAnalysis.Excision.exists_field_turning`: a structure that changes under the half turn of the
  point and of the frame together.
* `GaugeAnalysis.Excision.not_exists_field_swirling`: none if it is not continuous on the plane.
* `GaugeAnalysis.Excision.not_exists_field_kinked`: none with a kink.
-/

noncomputable section

open scoped Manifold ContDiff Matrix Topology
open Set Filter
open InstantonWeb InstantonWeb.FlatModel FarTopology.Excision FarTopology.Excision.PlaneModel

namespace GaugeAnalysis.Excision

/-- The matrix of `e₀ ↦ e₂`, `e₃ ↦ e₁`. -/
def sideJ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, -1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, -1, 0, 0]

/-- The structure at the angle `θ` between the two. -/
def turningJ (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Real.cos θ • FlatChart.flatJ + Real.sin θ • sideJ

theorem turningJ_square (θ : ℝ) : turningJ θ * turningJ θ = -1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [turningJ, FlatChart.flatJ, sideJ, Matrix.mul_apply, Fin.sum_univ_four] <;>
    linarith [Real.sin_sq_add_cos_sq θ]

theorem turningJ_orthogonal (θ : ℝ) : (turningJ θ)ᵀ * 1 * turningJ θ = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [turningJ, FlatChart.flatJ, sideJ, Matrix.mul_apply, Fin.sum_univ_four] <;>
    linarith [Real.sin_sq_add_cos_sq θ]

theorem turningJ_positive (θ : ℝ) (v u : Fin 4 → ℝ) :
    0 ≤ (Matrix.of ![v, turningJ θ *ᵥ v, u, turningJ θ *ᵥ u]).det := by
  have key : ∀ a b : ℝ, (Matrix.of ![v, (a • FlatChart.flatJ + b • sideJ) *ᵥ v, u,
      (a • FlatChart.flatJ + b • sideJ) *ᵥ u]).det =
      (a * (v 0 * u 2 - v 1 * u 3 - v 2 * u 0 + v 3 * u 1) -
          b * (v 0 * u 1 - v 1 * u 0 + v 2 * u 3 - v 3 * u 2)) ^ 2 +
        (a ^ 2 + b ^ 2) * (v 0 * u 3 + v 1 * u 2 - v 2 * u 1 - v 3 * u 0) ^ 2 := fun a b => by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, FlatChart.flatJ, sideJ,
      dotProduct, Fin.succAbove]
    ring
  rw [turningJ, key]
  positivity

/-- The half turn carries the angle into its negative. -/
theorem diagonal_mul_turningJ (θ : ℝ) :
    Matrix.diagonal ![1, 1, -1, -1] * turningJ θ =
      turningJ (-θ) * Matrix.diagonal ![1, 1, -1, -1] := by
  ext a b
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases a <;> fin_cases b <;> simp [turningJ, FlatChart.flatJ, sideJ]

theorem turningJ_apply (θ : ℝ) : turningJ θ 2 0 = Real.sin θ ∧ turningJ θ 1 0 = Real.cos θ := by
  simp [turningJ, FlatChart.flatJ, sideJ]

/-- **A structure of the bifold with a singular plane that turns off the plane**: it is carried
into itself by the half turn of the point together with that of the frame. -/
theorem exists_field_turning :
    ∃ J : ComplexField planeMetric, J.toFun = fun _ z => turningJ (z 2) := by
  refine ⟨{
    toFun := fun _ z => turningJ (z 2)
    contDiffOn_toFun := fun _ a b => ?_
    square := fun _ z _ => turningJ_square _
    orthogonal := fun _ z _ => turningJ_orthogonal _
    positive := fun _ z _ => turningJ_positive _
    comm_lift := ?_ }, rfl⟩
  · have h : ContDiff ℝ ∞ fun z : Coord 4 => z 2 := by fun_prop
    simp only [turningJ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (((Real.contDiff_cos.comp h).mul contDiff_const).add
      ((Real.contDiff_sin.comp h).mul contDiff_const)).contDiffOn
  rintro ⟨⟩ ⟨⟩ U ψ hl r hr
  have hj := jacobian_lift_mem (P := {1, Matrix.diagonal ![1, 1, -1, -1]})
    (toFinite _).isClosed (Or.inl rfl) (Or.inr rfl) hl hr
  obtain ⟨hU, -, -, hψ, hc⟩ := hl
  rcases eq_or_ne (r 2) 0 with h2 | h2
  · have h2' : ψ r 2 = 0 := by
      rcases (square_eq_iff r (ψ r)).1 (hc r hr).symm with e | e <;> rw [e] <;> simp [h2, turn]
    show _ * turningJ (r 2) = turningJ (ψ r 2) * _
    rw [h2, h2']
    rcases hj with e | e <;> rw [e]
    · simp
    · simpa using diagonal_mul_turningJ 0
  · have hs : ∀ p ∈ U, ψ p = p ∨ ψ p = signAct turn p := fun p hp =>
      (square_eq_iff p (ψ p)).1 (hc p hp).symm
    have hc2 : ContinuousAt (fun p => ψ p 2) r :=
      (PiLp.continuous_apply 2 _ (2 : Fin 4)).continuousAt.comp
        (hψ.continuousOn.continuousAt (hU.mem_nhds hr))
    have hp2 : ContinuousAt (fun p : Coord 4 => p 2) r :=
      (PiLp.continuous_apply 2 _ (2 : Fin 4)).continuousAt
    show _ * turningJ (r 2) = turningJ (ψ r 2) * _
    rcases hs r hr with e | e
    · have he : ψ =ᶠ[𝓝 r] id := by
        filter_upwards [(hc2.add hp2).eventually_ne (show ψ r 2 + r 2 ≠ 0 by
          rw [e]; intro h; exact h2 (by linarith)), hU.mem_nhds hr] with p hp hpU
        exact (hs p hpU).resolve_right fun h => hp (by simp [h, turn])
      rw [show jacobian ψ r = 1 by
        ext a b; simp [jacobian, he.fderiv_eq, fderiv_id, Matrix.one_apply], e]
      simp
    · have he : ψ =ᶠ[𝓝 r] signAct turn := by
        filter_upwards [(hc2.sub hp2).eventually_ne (show ψ r 2 - r 2 ≠ 0 by
          rw [e]; simp [turn]; intro h; exact h2 (by linarith)), hU.mem_nhds hr] with p hp hpU
        exact (hs p hpU).resolve_left fun h => hp (by simp [h])
      rw [show jacobian ψ r = jacobian (signAct turn) r by
        ext a b; simp [jacobian, he.fderiv_eq], jacobian_turn, e]
      simpa [turn] using diagonal_mul_turningJ (r 2)

/-- **An angle that is smooth only off the plane gives no structure.** -/
theorem not_exists_field_swirling :
    ¬ ∃ J : ComplexField planeMetric,
      J.toFun = fun _ z => turningJ (z 2 / Real.sqrt (z 2 ^ 2 + z 3 ^ 2)) := by
  rintro ⟨J, hJ⟩
  have h := (J.contDiffOn_toFun () 2 0).continuousOn
  rw [hJ] at h
  simp only [turningJ_apply] at h
  have hline : Continuous fun t : ℝ => PlaneModel.pt 0 0 t 0 := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    fin_cases k <;> simp <;> fun_prop
  have hc := ((continuousOn_univ.1 h).comp hline).tendsto (0 : ℝ)
  have hc' : Tendsto (fun _ : ℝ => Real.sin 1) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine Tendsto.congr' ?_ (by simpa using hc.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [Real.sqrt_sq ht.le, div_self ht.ne']
  exact (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])).ne'
    (tendsto_nhds_unique tendsto_const_nhds hc')

/-- **An angle with a kink gives no structure.** -/
theorem not_exists_field_kinked :
    ¬ ∃ J : ComplexField LineModel.lineMetric, J.toFun = fun _ z => turningJ |z 0| := by
  rintro ⟨J, hJ⟩
  have h := (J.contDiffOn_toFun (0 : Fin 3) 2 0).differentiableOn (by simp)
  rw [hJ] at h
  simp only [turningJ_apply] at h
  have hd : DifferentiableAt ℝ (fun t : ℝ => Real.sin |t|) 0 := by
    have h' := (differentiableOn_univ.1 h).comp
      (((differentiable_id (𝕜 := ℝ) (E := ℝ)).smul_const (PlaneModel.pt 1 0 0 0)))
    simpa [Function.comp_def] using h' 0
  have e₁ : HasDerivWithinAt (fun t : ℝ => Real.sin |t|) (Real.cos 0) (Ici 0) 0 :=
    (Real.hasDerivAt_sin 0).hasDerivWithinAt.congr
      (fun t ht => by rw [abs_of_nonneg (mem_Ici.1 ht)]) (by simp)
  have e₂ : HasDerivWithinAt (fun t : ℝ => Real.sin |t|) (-Real.cos 0) (Iic 0) 0 :=
    ((Real.hasDerivAt_sin 0).neg).hasDerivWithinAt.congr
      (fun t ht => by simp [abs_of_nonpos (mem_Iic.1 ht)]) (by simp)
  have a := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt e₁
  have b := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt e₂
  norm_num [a] at b

end GaugeAnalysis.Excision

end
