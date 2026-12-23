/-
Flat metrics of one-chart bifolds, and metrics and charts that are not smooth enough.
-/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic
import Canon.Lemmas.GaugeAnalysis.BifoldCone

/-!
# One-chart bifolds and failures of smoothness

A bifold with one chart carries the flat metric of the chart, whatever its local group: so there
are metrics at vertices and at tetrahedral points.  Smoothness is asked at the singular points
too: the conformal factor `1 + ρ`, for `ρ` the distance from an edge, is smooth off the edge and
continuous on it, and gives no metric.  Off the singular set the charts are smooth for the smooth
structure of `M`: a homeomorphism of space that is only once differentiable is no chart.

## Main results

* `GaugeAnalysis.BifoldCone.exists_flatMetric`: a bifold with one chart has a flat metric.
* `GaugeAnalysis.BifoldCone.not_gram_eq_one_add_radius`: the factor `1 + ρ` gives no metric.
* `GaugeAnalysis.BifoldCone.not_chart_eq_addMulAbs`: `x₀ ↦ x₀ + x₀ |x₀|` gives no chart.
-/

noncomputable section

namespace GaugeAnalysis

namespace BifoldCone

open scoped Manifold ContDiff Matrix Topology
open Set Filter InstantonWeb

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

/-- Near every point of an open set there is a point with no vanishing coordinate. -/
theorem exists_forall_ne_zero {V : Set (Coord n)} (hV : IsOpen V) {x : Coord n} (hx : x ∈ V) :
    ∃ y ∈ V, ∀ k, y k ≠ 0 := by
  let f : ℝ → Coord n := fun d => WithLp.toLp 2 fun k => x k + d
  have hf : Continuous f :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => continuous_const.add continuous_id)
  have h0 : f 0 = x := PiLp.ext fun k => by simp [f]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hV.preimage hf) 0
    (show f 0 ∈ V from h0.symm ▸ hx)
  obtain ⟨d, hd, hd'⟩ := ((Ioo_infinite (neg_lt_self hε)).sdiff
    (finite_range fun k => -x k)).nonempty
  refine ⟨f d, hball (by simpa [Metric.mem_ball, abs_lt] using hd), fun k h => hd' ⟨k, ?_⟩⟩
  have : x k + d = 0 := by simpa [f] using h
  linarith

/-- A change of charts of one chart is, near a point with no vanishing coordinate, one sign
change of its group. -/
theorem lift_eventuallyEq_signAct {i : A.Index} {U : Set (Coord n)} {ψ : Coord n → Coord n}
    (hl : A.IsLift i i U ψ) {r : Coord n} (hr : r ∈ U) (h0 : ∀ k, r k ≠ 0) :
    ∃ s ∈ signGroup (A.axes i), ψ =ᶠ[𝓝 r] signAct s := by
  obtain ⟨hU, hUi, hmaps, hψ, hc⟩ := hl
  have hcs : ∀ q ∈ U, ∃ s ∈ signGroup (A.axes i), ψ q = signAct s q := fun q hq =>
    (A.chart_eq_iff i q (hUi hq) _ (hmaps hq)).1 (hc q hq).symm
  obtain ⟨s, hs, he⟩ := hcs r hr
  have hψc : ContinuousAt ψ r := hψ.continuousOn.continuousAt (hU.mem_nhds hr)
  have hev : ∀ᶠ q in 𝓝 r, ∀ t : Fin n → ℤˣ, t ≠ s → ψ q ≠ signAct t q :=
    eventually_all.2 fun t => eventually_imp_distrib_left.2 fun ht => by
      obtain ⟨k, hk⟩ : ∃ k, t k ≠ s k := by
        by_contra h
        exact ht (funext fun k => not_not.1 fun hk => h ⟨k, hk⟩)
      have hct : ContinuousAt (signAct t) r := coe_signMap t ▸ (signMap t).continuous.continuousAt
      refine ((hψc.sub hct).eventually_ne (sub_ne_zero.2 fun h => ?_)).mono
        fun q hq h => hq (sub_eq_zero.2 h)
      have hcoord := congrArg (fun y : Coord n => y k) (he.symm.trans h)
      rcases Int.units_eq_one_or (t k) with e | e <;>
        rcases Int.units_eq_one_or (s k) with e' | e' <;>
          simp [signAct, e, e'] at hk hcoord <;> exact h0 k (by linarith)
  refine ⟨s, hs, ?_⟩
  filter_upwards [hev, hU.mem_nhds hr] with q hq hqU
  obtain ⟨t, -, het⟩ := hcs q hqU
  rcases eq_or_ne t s with rfl | h
  · exact het
  · exact absurd het (hq t h)

/-- A bifold with one chart has the flat metric of that chart, at a vertex as along an edge. -/
theorem exists_flatMetric [Subsingleton A.Index] :
    ∃ g : BifoldMetric A, ∀ i x, g.gram i x = 1 := by
  refine ⟨⟨fun _ _ => 1, fun _ _ _ => contDiffOn_const, fun _ _ _ => Matrix.PosDef.one,
    fun i j U ψ hl r hr => ?_⟩, fun _ _ => rfl⟩
  obtain rfl := Subsingleton.elim i j
  obtain ⟨hU, -, -, hψ, -⟩ := id hl
  have key : ∀ q ∈ U ∩ {q : Coord n | ∀ k, q k ≠ 0},
      (jacobian ψ q)ᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * jacobian ψ q = 1 := by
    rintro q ⟨hq, hq0⟩
    obtain ⟨s, -, e⟩ := lift_eventuallyEq_signAct hl hq hq0
    have : jacobian ψ q = jacobian (signAct s) q := by ext a b; simp [jacobian, e.fderiv_eq]
    rw [this, jacobian_signAct, Matrix.diagonal_transpose, Matrix.mul_one,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext k
    rcases Int.units_eq_one_or (s k) with h | h <;> simp [h]
  ext a b
  have hj : ∀ a b, ContinuousOn (fun q => jacobian ψ q a b) U := fun a b =>
    (PiLp.continuous_apply 2 _ a).comp_continuousOn
      ((hψ.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const)
  have hcont : ContinuousOn
      (fun q => ((jacobian ψ q)ᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * jacobian ψ q) a b) U := by
    simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply]
    exact continuousOn_finsetSum _ fun c _ => (hj c a).mul (hj c b)
  refine Set.EqOn.of_subset_closure (fun q hq => by rw [key q hq]) hcont continuousOn_const
    inter_subset_left ?_ hr
  intro q hq
  refine mem_closure_iff.2 fun o ho hqo => ?_
  obtain ⟨y, ⟨hyo, hyU⟩, hy⟩ := exists_forall_ne_zero (ho.inter hU) ⟨hqo, hq⟩
  exact ⟨y, hyo, hyU, hy⟩

/-- An axis of space as a line through the origin. -/
theorem hasDerivAt_line (k : Fin 3) :
    HasDerivAt (fun c : ℝ => c • EuclideanSpace.single k (1 : ℝ))
      (EuclideanSpace.single k (1 : ℝ)) 0 := by
  simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))

/-- The conformal factor `1 + ρ`, with `ρ` the distance from an edge through the origin, is smooth
off the edge and continuous on it; it gives no metric, as metrics are smooth on the edge too. -/
theorem not_gram_eq_one_add_radius {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
    {A : BifoldAtlas 3 I M S} {i : A.Index} (h0 : (0 : Coord 3) ∈ A.domain i)
    (g : BifoldMetric A) :
    ¬ ∀ x ∈ A.domain i, g.gram i x = (1 + Real.sqrt (x 1 ^ 2 + x 2 ^ 2)) • 1 := by
  intro h
  have hd : DifferentiableAt ℝ (fun x => g.gram i x 0 0) (0 : Coord 3) :=
    ((g.contDiffOn_gram i 0 0).differentiableOn (by simp) 0 h0).differentiableAt
      ((A.isOpen_domain i).mem_nhds h0)
  have hc := DifferentiableAt.comp (0 : ℝ) (by simpa using hd :
    DifferentiableAt ℝ (fun x => g.gram i x 0 0) ((0 : ℝ) • EuclideanSpace.single (1 : Fin 3) 1))
    (hasDerivAt_line 1).differentiableAt
  have he : ((fun x => g.gram i x 0 0) ∘ fun c : ℝ => c • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      =ᶠ[𝓝 0] fun c => 1 + |c| := by
    have hm : ∀ᶠ c : ℝ in 𝓝 0, c • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈ A.domain i :=
      (hasDerivAt_line 1).continuousAt.preimage_mem_nhds
        ((A.isOpen_domain i).mem_nhds (by simpa using h0))
    filter_upwards [hm] with c hc
    simp [Function.comp, h _ hc, Real.sqrt_sq_eq_abs]
  exact not_differentiableAt_abs_zero
    (by simpa using (he.differentiableAt_iff.1 hc).sub_const (1 : ℝ))

/-- The map `x₀ ↦ x₀ + x₀ |x₀|` is once differentiable with a bijective differential, but no chart:
off the singular set the charts are smooth for the smooth structure of `M`. -/
theorem not_chart_eq_addMulAbs {A : BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) (∅ : Set (Coord 3))}
    {i : A.Index} (h0 : (0 : Coord 3) ∈ A.domain i) :
    ¬ EqOn (A.chart i) (fun x => WithLp.toLp 2 ![x 0 + x 0 * |x 0|, x 1, x 2]) (A.domain i) := by
  intro h
  have hf : IsFree (A.axes i) (0 : Coord 3) :=
    not_not.1 fun hn => ((A.chart_mem_iff i 0 h0).2 hn).elim
  have hs : ContDiffAt ℝ 2 (A.chart i) 0 :=
    (contMDiffAt_iff_contDiffAt.1 (A.contMDiffAt_chart i 0 h0 hf)).of_le (WithTop.coe_le_coe.2 le_top)
  have hp : ContDiffAt ℝ 2
      (fun c : ℝ => A.chart i (c • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0) 0 :=
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := 0)).contDiffAt.comp
      (0 : ℝ) (ContDiffAt.comp (0 : ℝ) (by simpa using hs)
        (contDiff_id.smul contDiff_const).contDiffAt)
  have hm : ∀ᶠ c : ℝ in 𝓝 0, c • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ A.domain i :=
    (hasDerivAt_line 0).continuousAt.preimage_mem_nhds
      ((A.isOpen_domain i).mem_nhds (by simpa using h0))
  have he : ContDiffAt ℝ 2 (fun c : ℝ => c + c * |c|) 0 := by
    refine hp.congr_of_eventuallyEq ?_
    filter_upwards [hm] with c hc
    simp [h hc]
  have hd : ∀ c : ℝ, deriv (fun c : ℝ => c + c * |c|) c = 1 + 2 * |c| := by
    intro c
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have := ((hasDerivAt_id c).add ((hasDerivAt_id c).mul (hasDerivAt_abs_neg hc))).deriv
      simpa [Pi.add_def, Pi.mul_def, abs_of_neg hc, two_mul, sub_eq_add_neg] using this
    · have h1 : HasDerivAt (fun c : ℝ => c * |c|) 0 0 := by
        rw [hasDerivAt_iff_tendsto_slope]
        have : Tendsto (fun c : ℝ => |c|) (𝓝[≠] 0) (𝓝 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds (by simpa using continuous_abs.tendsto (0 : ℝ))
        refine this.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with c (hc : c ≠ 0)
        simp [slope_def_field, hc]
      simpa [Pi.add_def] using ((hasDerivAt_id (0 : ℝ)).add h1).deriv
    · have := ((hasDerivAt_id c).add ((hasDerivAt_id c).mul (hasDerivAt_abs_pos hc))).deriv
      simpa [Pi.add_def, Pi.mul_def, abs_of_pos hc, two_mul] using this
  have h2 : DifferentiableAt ℝ (deriv fun c : ℝ => c + c * |c|) 0 :=
    (he.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [show (deriv fun c : ℝ => c + c * |c|) = fun c => 1 + 2 * |c| from funext hd] at h2
  exact not_differentiableAt_abs_zero (by simpa using (h2.sub_const 1).const_mul (1 / 2 : ℝ))

end BifoldCone

end GaugeAnalysis

end
