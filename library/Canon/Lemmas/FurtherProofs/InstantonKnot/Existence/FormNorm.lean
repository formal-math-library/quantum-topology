/-
Uniform bounds of one-forms and their norm.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.IsolationNorm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.FormSpace

/-!
# Uniform bounds and the norm of one-forms

## Main definition

* `FurtherProofs.InstantonKnot.IsFrameBound s b N`: the components of `b` over the closed half
  cubes of the patches `s` are at most `N`.

## Main results

* `FurtherProofs.InstantonKnot.exists_formDensity_le`: small one-forms are short.
* `FurtherProofs.InstantonKnot.exists_norm_le`: small one-forms have small norm.
* `FurtherProofs.InstantonKnot.continuous_formSpace`: continuous families are continuous in the
  norm.
* `FurtherProofs.InstantonKnot.hasDerivAt_formSpace`: differentiable families are differentiable
  in the norm.
-/

open Filter Set InstantonWeb GaugeAnalysis MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The inner product is at most a multiple of the norms. -/
theorem abs_innerEnd_le (a b : End3) : |innerEnd a b| ≤ 3 / 2 * (‖a‖ * ‖b‖) := by
  have h : ∀ (c : End3) (k : Fin 3), ‖c (EuclideanSpace.single k 1)‖ ≤ ‖c‖ := fun c k =>
    (c.le_opNorm _).trans_eq (by rw [PiLp.norm_single, norm_one, mul_one])
  rw [innerEnd, abs_div, abs_two, div_le_iff₀ two_pos]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖a‖ * ‖b‖)
    fun k _ => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (h a k) (h b k) (norm_nonneg _) (norm_nonneg _))).trans_eq ?_)
  simp
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord 3) M]
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {P : BifoldBundle A} {g : BifoldMetric A}

/-- The components of the one-form over the closed half cubes of the patches are at most `N`. -/
def IsFrameBound (s : Finset (Patch A)) (b : FrameOneForm A) (N : ℝ) : Prop :=
  ∀ a ∈ s, ∀ x ∈ closure (cube 3 (1 / 2)), ∀ μ, ‖b a.index (a.toFun x) μ‖ ≤ N

/-- The closed half cube lies in the source of a patch. -/
theorem closure_halfCube_subset (a : Patch A) : closure (cube 3 (1 / 2)) ⊆ a.source :=
  (closure_mono (show cube 3 (1 / 2) ⊆ cube 3 1 from fun _ hx μ =>
    (hx μ).trans (by norm_num))).trans a.closure_subset

variable [IsManifold (𝓡 3) ∞ M] {s : Finset (Patch A)}

/-- The square length of a one-form is at most a multiple of the square of a bound. -/
theorem exists_formDensity_le (g : BifoldMetric A) (P : BifoldBundle A)
    (hs : ∀ p : M, ∃ a ∈ s, p ∈ a.point '' cube 3 (1 / 2)) :
    ∃ K, 0 ≤ K ∧ ∀ (b : FrameOneForm A) (N : ℝ), P.IsOneForm b → IsFrameBound s b N →
      ∀ p, ‖formDensity g P b b p‖ ≤ K * N ^ 2 := by
  have hG : ∀ (a : Patch A) μ ν, ∃ C, ∀ x ∈ closure (cube 3 (1 / 2)),
      ‖(g.gram a.index (a.toFun x))⁻¹ μ ν‖ ≤ C := fun a μ ν =>
    (Patch.isCompact_closure_cube (1 / 2)).exists_bound_of_continuousOn
      ((contDiffOn_inv_gram g a.index μ ν).continuousOn.comp
        (a.contDiffOn_toFun.continuousOn.mono (closure_halfCube_subset a))
          fun x hx => (a.mapsTo (closure_halfCube_subset a hx)).1)
  choose K hK using hG
  refine ⟨∑ a ∈ s, ∑ μ, ∑ ν, |K a μ ν| * (3 / 2), by positivity, fun b N hbP hb p => ?_⟩
  obtain ⟨a, ha, x, hx, rfl⟩ := hs p
  have hx' := subset_closure hx
  rw [Patch.point, formDensity_chart hbP hbP (a.mapsTo (closure_halfCube_subset a hx')).1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Finset.single_le_sum
    (f := fun a => ∑ μ, ∑ ν, |K a μ ν| * (3 / 2)) (fun a _ => by positivity) ha) (sq_nonneg N))
  simp only [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => ?_))
  rw [norm_mul, mul_assoc]
  refine mul_le_mul ((hK a μ ν x hx').trans (le_abs_self _)) ((abs_innerEnd_le _ _).trans ?_)
    (norm_nonneg _) (abs_nonneg _)
  have hN := (norm_nonneg _).trans (hb a ha x hx' μ)
  rw [sq]
  gcongr
  exacts [hb a ha x hx' μ, hb a ha x hx' ν]

/-- **Small one-forms have small norm.** -/
theorem exists_norm_le [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (hs : ∀ p : M, ∃ a ∈ s, p ∈ a.point '' cube 3 (1 / 2)) :
    ∃ C, 0 ≤ C ∧ ∀ (b : OneFormSpace g P) (N : ℝ), 0 ≤ N → IsFrameBound s b.form N →
      ‖b‖ ≤ C * N := by
  obtain ⟨K₀, hK₀0, hK₀⟩ := exists_formDensity_le g P hs
  have := Riemannian.volumeMeasure_isFiniteMeasure (bifoldRiemannMetric g)
  set V := (Riemannian.volumeMeasure (bifoldRiemannMetric g)).real univ
  refine ⟨√(K₀ * V), Real.sqrt_nonneg _, fun b N hN hb => ?_⟩
  rw [← Real.sqrt_sq hN, ← Real.sqrt_mul (by positivity), norm_eq_sqrt_real_inner]
  refine Real.sqrt_le_sqrt ((le_abs_self _).trans ((norm_integral_le_of_norm_le_const
    (Eventually.of_forall (hK₀ _ _ b.isOneForm hb))).trans_eq (by ring)))

omit [IsManifold (𝓡 3) ∞ M] in
/-- A continuous family of one-forms is uniformly near its value at a parameter. -/
theorem eventually_isFrameBound_sub {Z : Type*} [TopologicalSpace Z] {b : Z → FrameOneForm A}
    (hb : ∀ i μ, ContinuousOn (fun q : Z × Coord 3 => b q.1 i q.2 μ) (univ ×ˢ A.domain i))
    (z₀ : Z) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z in 𝓝 z₀, IsFrameBound s (b z - b z₀) ε := by
  have key : ∀ a ∈ s, ∀ᶠ z in 𝓝 z₀, ∀ x ∈ closure (cube 3 (1 / 2)), ∀ μ,
      ‖b z a.index (a.toFun x) μ - b z₀ a.index (a.toFun x) μ‖ ≤ ε := fun a _ => by
    refine (Patch.isCompact_closure_cube (1 / 2)).eventually_forall_of_forall_eventually
      fun x hx => eventually_all.2 fun μ => ?_
    have hxs := closure_halfCube_subset a hx
    have ha : ContinuousAt a.toFun x :=
      a.contDiffOn_toFun.continuousOn.continuousAt (a.isOpen_source.mem_nhds hxs)
    have hc : ContinuousAt (fun q : Z × Coord 3 => b q.1 a.index q.2 μ) (z₀, a.toFun x) :=
      (hb a.index μ).continuousAt (prod_mem_nhds univ_mem
        ((A.isOpen_domain _).mem_nhds (a.mapsTo hxs).1))
    have h1 : Tendsto (fun q : Z × Coord 3 => (q.1, a.toFun q.2)) (𝓝 (z₀, x))
        (𝓝 (z₀, a.toFun x)) :=
      continuousAt_fst.prodMk (ha.comp (f := fun q : Z × Coord 3 => q.2) continuousAt_snd)
    have h2 : Tendsto (fun q : Z × Coord 3 => (z₀, a.toFun q.2)) (𝓝 (z₀, x))
        (𝓝 (z₀, a.toFun x)) :=
      continuousAt_const.prodMk (ha.comp (f := fun q : Z × Coord 3 => q.2) continuousAt_snd)
    have h3 := ((hc.tendsto.comp h1).sub (hc.tendsto.comp h2)).norm
    rw [sub_self, norm_zero] at h3
    exact (h3.eventually_lt_const hε).mono fun q hq => hq.le
  exact (Finset.eventually_all s).2 key

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- **Continuous families are continuous in the norm.** -/
theorem continuous_formSpace {Z : Type*} [TopologicalSpace Z] {b : Z → OneFormSpace g P}
    (hb : ∀ i μ, ContinuousOn (fun q : Z × Coord 3 => (b q.1).form i q.2 μ)
      (univ ×ˢ A.domain i)) : Continuous b := by
  obtain ⟨s, hs⟩ := exists_finite_patches A
  obtain ⟨C, hC0, hC⟩ := exists_norm_le (g := g) (P := P) hs
  refine continuous_iff_continuousAt.2 fun z₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [eventually_isFrameBound_sub (s := s) (b := fun z => (b z).form) hb z₀
    (show 0 < ε / (C + 1) by positivity)] with z hz
  rw [dist_eq_norm]
  refine (hC (b z - b z₀) _ (by positivity) hz).trans_lt ?_
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith

/-- **Differentiable families are differentiable in the norm.** -/
theorem hasDerivAt_formSpace {b b' : ℝ → OneFormSpace g P}
    (hb : ∀ i, ∀ x ∈ A.domain i, ∀ μ t,
      HasDerivAt (fun r => (b r).form i x μ) ((b' t).form i x μ) t)
    (hb' : ∀ i μ, ContinuousOn (fun q : ℝ × Coord 3 => (b' q.1).form i q.2 μ)
      (univ ×ˢ A.domain i)) (t : ℝ) : HasDerivAt b (b' t) t := by
  obtain ⟨s, hs⟩ := exists_finite_patches A
  obtain ⟨C, hC0, hC⟩ := exists_norm_le (g := g) (P := P) hs
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_isFrameBound_sub (s := s)
    (b := fun z => (b' z).form) hb' t (show 0 < ε / (C + 1) by positivity))
  filter_upwards [Metric.ball_mem_nhds t hδ] with r hr
  have h : IsFrameBound s (b r - b t - (r - t) • b' t).form (ε / (C + 1) * ‖r - t‖) :=
    fun a ha x hx μ => by
      have hx' := (a.mapsTo (closure_halfCube_subset a hx)).1
      have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r => (b r).form a.index (a.toFun x) μ - r • (b' t).form a.index (a.toFun x) μ)
        (s := Metric.ball t δ) (C := ε / (C + 1)) (x := t) (y := r)
        (fun q _ => ((hb a.index _ hx' μ q).sub
          ((hasDerivAt_id q).smul_const ((b' t).form a.index (a.toFun x) μ))).hasDerivWithinAt)
        (fun q hq => by simpa using hball q hq a ha x hx μ) (convex_ball t δ)
        (Metric.mem_ball_self hδ) hr
      refine le_of_eq_of_le (congrArg norm ?_) key
      simp only [OneFormSpace.form_sub, OneFormSpace.form_smul, Pi.sub_apply, Pi.smul_apply,
        sub_smul]
      abel
  refine (hC _ _ (by positivity) h).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

end FurtherProofs.InstantonKnot
