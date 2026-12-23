/-
The cone metric and the complex structure of the four-torus with a singular two-torus.
-/
import Canon.TopologicalTheories.Excision.CylindricalEnd
import Canon.Lemmas.GaugeAnalysis.ExcisionSingularTorus.Atlas

/-!
# The four-torus singular along a complex two-torus

With the cone metric of angle `π` about the two-torus and the structure `e₀ ↦ e₁`, `e₂ ↦ e₃`, the
changes of charts are isometries, commute with the structure and keep the orientation.

## Main definitions

* `GaugeAnalysis.Excision.SingularTorus.singularMetric`: the metric.
* `GaugeAnalysis.Excision.SingularTorus.singularField`: the complex structure.
-/

noncomputable section

namespace GaugeAnalysis.Excision.SingularTorus

open scoped Manifold ContDiff Matrix Topology
open Set Filter
open InstantonWeb InstantonWeb.FlatModel
open FarTopology.Excision

/-- The Jacobian of squaring. -/
theorem jacobian_square (r : Coord 4) : jacobian PlaneModel.square r =
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 2 * r 2, -(2 * r 3); 0, 0, 2 * r 3, 2 * r 2] := by
  ext a b
  rw [jacobian, Matrix.of_apply, PlaneModel.fderiv_square]
  fin_cases a <;> fin_cases b <;> simp

/-- The metric below the charts. -/
def coneGram (p : Coord 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, 1, coneFactor p, coneFactor p]

/-- The metric in the charts. -/
def placeGram : Place → Coord 4 → Matrix (Fin 4) (Fin 4) ℝ
  | .inl _, x => coneGram x
  | .inr _, _ => 1

/-- The Jacobian below a chart commutes with the structure. -/
theorem commute_branch : ∀ i r,
    jacobian (branch i) r * FlatChart.flatJ = FlatChart.flatJ * jacobian (branch i) r
  | .inl _, r => by simp [branch, jacobian_id]
  | .inr _, r => by
    rw [branch, jacobian_square]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_four, FlatChart.flatJ]

/-- At a free point it has positive determinant. -/
theorem det_branch_pos : ∀ i r, IsFree (placeAxes i) r → 0 < (jacobian (branch i) r).det
  | .inl _, r, _ => by simp [branch, jacobian_id]
  | .inr _, r, h => by
    have e : (jacobian PlaneModel.square r).det = 4 * (r 2 ^ 2 + r 3 ^ 2) := by
      rw [jacobian_square]
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
      ring
    rw [branch, e]
    rw [PlaneModel.isFree_iff] at h
    have h2 := sq_nonneg (r 2)
    have h3 := sq_nonneg (r 3)
    by_contra hn
    exact h ⟨pow_eq_zero_iff two_ne_zero |>.1 (by linarith),
      pow_eq_zero_iff two_ne_zero |>.1 (by linarith)⟩

/-- At a free point the metric of the chart is that below it pulled back. -/
theorem placeGram_eq : ∀ i, ∀ r ∈ placeDomain i, IsFree (placeAxes i) r →
    placeGram i r =
      (jacobian (branch i) r)ᵀ * coneGram (branch i r) * jacobian (branch i) r
  | .inl _, r, _, _ => by simp [placeGram, branch, jacobian_id]
  | .inr c, r, hr, h => by
    obtain ⟨e, e'⟩ := square_small hr
    rw [PlaneModel.isFree_iff] at h
    have hpos : 0 < r 2 ^ 2 + r 3 ^ 2 := by
      by_contra hn
      have h2 := sq_nonneg (r 2)
      have h3 := sq_nonneg (r 3)
      exact h ⟨pow_eq_zero_iff two_ne_zero |>.1 (by linarith),
        pow_eq_zero_iff two_ne_zero |>.1 (by linarith)⟩
    have ef : coneFactor (PlaneModel.square r) = (4 * (r 2 ^ 2 + r 3 ^ 2))⁻¹ := by
      rw [coneFactor_near (by linarith [e]), e, Real.sqrt_sq hpos.le]
    rw [placeGram, branch, jacobian_square, coneGram, ef]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal] <;> field_simp <;> ring

/-- A change of charts composed with the map below the target is that below the source. -/
theorem jacobian_branch_lift {i j : singularAtlas.Index} {U : Set (Coord 4)}
    {ψ : Coord 4 → Coord 4} (hl : singularAtlas.IsLift i j U ψ) {r : Coord 4} (hr : r ∈ U) :
    jacobian (branch j) (ψ r) * jacobian ψ r = jacobian (branch i) r := by
  have hψ : DifferentiableAt ℝ ψ r :=
    (hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hr)).differentiableAt (by simp)
  rw [← jacobian_comp ((contDiff_branch j).differentiable (by simp) _) hψ]
  ext a b
  rw [jacobian, jacobian, Matrix.of_apply, Matrix.of_apply,
    (eventually_branch_lift hl hr).2.fderiv_eq, fderiv_add_const]

/-- A change of charts carries free points to free points. -/
theorem isFree_lift {i j : singularAtlas.Index} {U : Set (Coord 4)}
    {ψ : Coord 4 → Coord 4} (hl : singularAtlas.IsLift i j U ψ) {r : Coord 4} (hr : r ∈ U)
    (hf : IsFree (singularAtlas.axes i) r) : IsFree (singularAtlas.axes j) (ψ r) := by
  by_contra h
  have h1 := (singularAtlas.chart_mem_iff j _ (hl.2.2.1 hr)).2 h
  rw [hl.2.2.2.2 r hr] at h1
  exact (singularAtlas.chart_mem_iff i r (hl.2.1 hr)).1 h1 hf

/-- Near every point there are free points. -/
theorem frequently_isFree : ∀ (i : Place) (r : Coord 4), ∃ᶠ q in 𝓝 r, IsFree (placeAxes i) q
  | .inl _, r => (Eventually.of_forall fun q => isFree_empty q).frequently
  | .inr _, r => by
    by_cases h : IsFree ({2, 3} : Finset (Fin 4)) r
    · exact mem_closure_iff_frequently.1 (subset_closure h)
    rw [PlaneModel.isFree_iff, not_not] at h
    have hg : Tendsto (fun t : ℝ => r + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ))
        (𝓝[≠] 0) (𝓝 r) := by
      have hc : Continuous fun t : ℝ => r + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) := by
        fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine hg.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (PlaneModel.isFree_iff _).2 fun hh => ht (by simpa [h.1] using hh.1)

/-- At a free point a change of charts is an isometry, commutes with the structure and keeps the
orientation. -/
theorem lift_free {i j : singularAtlas.Index} {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (hl : singularAtlas.IsLift i j U ψ) {r : Coord 4} (hr : r ∈ U)
    (hf : IsFree (singularAtlas.axes i) r) :
    (jacobian ψ r)ᵀ * placeGram j (ψ r) * jacobian ψ r = placeGram i r ∧
      jacobian ψ r * FlatChart.flatJ = FlatChart.flatJ * jacobian ψ r ∧
      0 < (jacobian ψ r).det := by
  have hfj := isFree_lift hl hr hf
  have e := jacobian_branch_lift hl hr
  have hdj := det_branch_pos j _ hfj
  have hdi := det_branch_pos i _ hf
  have hG : coneGram (branch j (ψ r)) = coneGram (branch i r) := by
    have h := coneFactor_add (p := branch i r) (eventually_branch_lift hl hr).1
    rw [add_sub_cancel] at h
    rw [coneGram, coneGram, h]
  refine ⟨?_, ?_, ?_⟩
  · rw [placeGram_eq i r (hl.2.1 hr) hf, placeGram_eq j _ (hl.2.2.1 hr) hfj, ← e, hG,
      Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  · have hu : IsUnit (jacobian (branch j) (ψ r)) :=
      (Matrix.isUnit_iff_isUnit_det _).2 hdj.ne'.isUnit
    refine hu.mul_left_cancel ?_
    have ci : jacobian (branch i) r * FlatChart.flatJ =
        FlatChart.flatJ * jacobian (branch i) r := commute_branch _ _
    have cj : jacobian (branch j) (ψ r) * FlatChart.flatJ =
        FlatChart.flatJ * jacobian (branch j) (ψ r) := commute_branch _ _
    exact (Matrix.mul_assoc _ _ _).symm.trans ((congrArg (· * _) e).trans (ci.trans
      ((congrArg (_ * ·) e.symm).trans ((Matrix.mul_assoc _ _ _).symm.trans
        ((congrArg (· * _) cj.symm).trans (Matrix.mul_assoc _ _ _))))))
  · rw [← e, Matrix.det_mul] at hdi
    exact (pos_iff_pos_of_mul_pos hdi).1 hdj

/-- A closed condition on the Jacobian of a change of charts that holds at the free points holds
at all. -/
theorem jacobian_mem {i j : singularAtlas.Index} {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (hl : singularAtlas.IsLift i j U ψ) {P : Set (Matrix (Fin 4) (Fin 4) ℝ)} (hP : IsClosed P)
    (h : ∀ q ∈ U, IsFree (singularAtlas.axes i) q → jacobian ψ q ∈ P) {r : Coord 4} (hr : r ∈ U) :
    jacobian ψ r ∈ P := by
  have hc : ContinuousOn (jacobian ψ) U := continuousOn_pi.2 fun a => continuousOn_pi.2 fun b =>
    (PiLp.continuous_apply 2 _ a).comp_continuousOn
      ((hl.2.2.2.1.continuousOn_fderiv_of_isOpen hl.1 (by simp)).clm_apply continuousOn_const)
  refine hP.mem_of_frequently_of_tendsto ?_ (hc.continuousAt (hl.1.mem_nhds hr))
  exact ((frequently_isFree i r).and_eventually (hl.1.mem_nhds hr)).mono fun q hq => h q hq.2 hq.1

/-- A point over the two-torus has only charts along it. -/
theorem placeGram_of_not_isFree : ∀ i r, ¬ IsFree (placeAxes i) r → placeGram i r = 1
  | .inl _, r, h => absurd (isFree_empty r) h
  | .inr _, _, _ => rfl

/-- The cone metric. -/
def singularMetric : BifoldMetric singularAtlas where
  gram := placeGram
  contDiffOn_gram
    | .inr _, μ, ν => contDiffOn_const
    | .inl c, μ, ν => fun x hx => by
      have hf : ContDiffAt ℝ ∞ coneFactor x :=
        contDiffAt_coneFactor (not_not.1 (mt (proj_mem_iff x).2 (proj_notMem hx)))
      refine ContDiffAt.contDiffWithinAt ?_
      show ContDiffAt ℝ ∞ (fun y => coneGram y μ ν) x
      fin_cases μ <;> fin_cases ν <;> simp [coneGram, Matrix.diagonal] <;>
        first | exact contDiffAt_const | exact hf
  posDef_gram
    | .inr _, _, _ => Matrix.PosDef.one
    | .inl c, x, hx => Matrix.PosDef.diagonal fun k => by
      have hf := coneFactor_pos (not_not.1 (mt (proj_mem_iff x).2 (proj_notMem hx)))
      fin_cases k <;> simp [hf]
  gram_lift i j U ψ hl r hr := by
    by_cases hf : IsFree (singularAtlas.axes i) r
    · exact (lift_free hl hr hf).1
    have hfj : ¬ IsFree (singularAtlas.axes j) (ψ r) := fun h => hf (by
      by_contra h'
      have h1 := (singularAtlas.chart_mem_iff i r (hl.2.1 hr)).2 h'
      rw [← hl.2.2.2.2 r hr] at h1
      exact (singularAtlas.chart_mem_iff j _ (hl.2.2.1 hr)).1 h1 h)
    show (jacobian ψ r)ᵀ * placeGram j (ψ r) * jacobian ψ r = placeGram i r
    rw [placeGram_of_not_isFree i r hf, placeGram_of_not_isFree j _ hfj]
    obtain _ | c := i
    · exact absurd (isFree_empty r) hf
    obtain _ | d := j
    · exact absurd (isFree_empty (ψ r)) hfj
    exact jacobian_mem hl (P := {A | Aᵀ * 1 * A = 1})
      (isClosed_eq (by fun_prop) continuous_const) (fun q hq h => (lift_free hl hq h).1) hr

/-- A change of charts keeps the orientation. -/
theorem isOriented_singularAtlas : singularAtlas.IsOriented := fun i j U ψ hl r hr => by
  have h0 : 0 ≤ (jacobian ψ r).det := jacobian_mem hl (P := {A | 0 ≤ A.det})
    (isClosed_le continuous_const continuous_id.matrix_det)
    (fun q hq h => (lift_free hl hq h).2.2.le) hr
  refine lt_of_le_of_ne h0 fun e => ?_
  have h1 := congrArg Matrix.det (singularMetric.gram_lift i j U ψ hl r hr)
  rw [Matrix.det_mul, Matrix.det_mul, ← e, mul_zero] at h1
  exact ((singularMetric.posDef_gram i r (hl.2.1 hr)).det_pos).ne h1

/-- The complex structure. -/
def singularField : ComplexField singularMetric where
  toFun _ _ := FlatChart.flatJ
  contDiffOn_toFun _ _ _ := contDiffOn_const
  square _ _ _ :=
    FourTorus.torusField.square (0 : Coord 4) 0 (Metric.mem_ball_self (by norm_num))
  orthogonal i z _ := by
    rcases i with _ | _ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [singularMetric, placeGram, coneGram, FlatChart.flatJ, Matrix.mul_apply,
        Fin.sum_univ_four, Matrix.diagonal]
  positive _ _ _ v u :=
    FourTorus.torusField.positive (0 : Coord 4) 0 (Metric.mem_ball_self (by norm_num)) v u
  comm_lift i j U ψ hl r hr :=
    jacobian_mem hl (P := {A | A * FlatChart.flatJ = FlatChart.flatJ * A})
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun q hq h => (lift_free hl hq h).2.1) hr

end GaugeAnalysis.Excision.SingularTorus

end
