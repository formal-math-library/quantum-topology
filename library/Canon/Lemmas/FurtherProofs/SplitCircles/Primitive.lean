/-
Primitives of closed one-forms between two turns of the first angle.
-/
import Canon.Lemmas.FurtherProofs.SplitCircles.Planar
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Primitives of closed forms on the slab

A closed one-form on the slab whose length is at most a multiple of `t ^ (-1/2)` near the ends has a
primitive which is continuous up to the ends.

## Main statements

* `FurtherProofs.SplitCircles.exists_primitive`: the primitive.
* `FurtherProofs.SplitCircles.hasFDerivAt_of_continuousOn`: its derivatives at the ends, where the
  form is continuous.
* `FurtherProofs.SplitCircles.setIntegral_eq_zero`: a form in the plane which has a primitive on
  the boundary of a rectangle.
-/

open MeasureTheory Set Filter
open scoped ContDiff Quaternion Topology Interval Uniformity

namespace FurtherProofs.SplitCircles

/-- The bound of the connections can be integrated. -/
theorem intervalIntegrable_sqrt_inv (M : ℝ) :
    IntervalIntegrable (fun t => M * ((√t)⁻¹ + (√(2 * Real.pi - t))⁻¹)) volume 0
      (2 * Real.pi) := by
  have h : IntervalIntegrable (fun t => (√t)⁻¹) volume 0 (2 * Real.pi) := by
    refine (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2)) (by norm_num)).congr ?_
    intro t ht
    rw [uIoc_of_le Real.two_pi_pos.le] at ht
    exact (Real.rpow_neg ht.1.le _).trans (congrArg _ (Real.sqrt_eq_rpow t).symm)
  have h' := (h.comp_sub_left (2 * Real.pi)).symm
  rw [sub_self, sub_zero] at h'
  exact (h.add h').const_mul M

/-- **Primitives up to the ends** of closed forms with imaginary values. -/
theorem exists_primitive {e : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]} (he : DifferentiableOn ℝ e slab)
    (hre : ∀ p ∈ slab, ∀ v, (e p v).re = 0)
    (hsymm : ∀ p ∈ slab, ∀ u v, fderiv ℝ e p u v = fderiv ℝ e p v u)
    (hb : ∀ C : Set (ℝ × ℝ), IsCompact C → ∃ M, ∀ t ∈ Ioo 0 (2 * Real.pi), ∀ x ∈ C,
      ‖e (t, x)‖ ≤ M * ((√t)⁻¹ + (√(2 * Real.pi - t))⁻¹)) :
    ∃ f : ℝ × ℝ × ℝ → ℍ[ℝ], Continuous f ∧ (∀ p, (f p).re = 0) ∧
      ∀ p ∈ slab, HasFDerivAt f (e p) p := by
  obtain ⟨g, hg⟩ := convex_slab.exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_slab he hsymm
  have hπ : Real.pi ∈ Ioo 0 (2 * Real.pi) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  set F : ℝ × ℝ → ℝ → ℍ[ℝ] := fun x => (Ioo 0 (2 * Real.pi)).indicator fun s => e (s, x) (1, 0)
  have hF (x : ℝ × ℝ) : ContinuousOn (fun s => e (s, x) (1, 0)) (Ioo 0 (2 * Real.pi)) :=
    ((he.continuousOn.comp (f := fun s : ℝ => (s, x)) (by fun_prop)
      fun s hs => ⟨hs, trivial⟩)).clm_apply continuousOn_const
  set f : ℝ × ℝ × ℝ → ℍ[ℝ] := fun p => g (Real.pi, p.2) + ∫ s in Real.pi..p.1, F p.2 s
  have hfg : ∀ p ∈ slab, f p = g p := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    have hsub : [[Real.pi, t]] ⊆ Ioo 0 (2 * Real.pi) := ordConnected_Ioo.uIcc_subset hπ ht
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => g (s, x)) (f' := F x)
      (a := Real.pi) (b := t) (fun s hs => ?_) (ContinuousOn.intervalIntegrable ?_)
    · exact (congrArg (g (Real.pi, x) + ·) this).trans (add_sub_cancel _ _)
    · rw [show F x s = e (s, x) (1, 0) from indicator_of_mem (hsub hs) _]
      exact (hg _ ⟨hsub hs, trivial⟩).comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
    · exact ((hF x).mono hsub).congr fun s hs => indicator_of_mem (hsub hs) _
  have hfc : Continuous f := by
    refine .add ?_ (continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_)
    · refine continuous_iff_continuousAt.2 fun p => ?_
      exact ContinuousAt.comp (g := g) (f := fun p : ℝ × ℝ × ℝ => (Real.pi, p.2))
        (hg (Real.pi, p.2) ⟨hπ, trivial⟩).continuousAt (by fun_prop)
    obtain ⟨C, hC, hxC⟩ := exists_compact_mem_nhds x
    obtain ⟨M, hM⟩ := hb C hC
    have := intervalIntegral.continuousAt_parametric_primitive_of_dominated (F := F) (μ := volume)
      (x₀ := x) (a₀ := Real.pi) (b₀ := t)
      ((Ioo 0 (2 * Real.pi)).indicator fun t : ℝ => M * ((√t)⁻¹ + (√(2 * Real.pi - t))⁻¹))
      (min 0 (t - 1)) (max (2 * Real.pi) (t + 1)) (fun y => ?_) ?_ ?_ (.of_forall fun s => ?_)
      ⟨(min_le_left _ _).trans_lt hπ.1, hπ.2.trans_le (le_max_left _ _)⟩
      ⟨(min_le_right _ _).trans_lt (sub_one_lt t), (lt_add_one t).trans_le (le_max_right _ _)⟩
      (measure_singleton t)
    · exact ContinuousAt.comp (f := Prod.swap) (x := (t, x)) this continuous_swap.continuousAt
    · rw [aestronglyMeasurable_indicator_iff measurableSet_Ioo]
      exact ((hF y).aestronglyMeasurable measurableSet_Ioo).mono_measure
        (Measure.restrict_mono subset_rfl Measure.restrict_le_self)
    · refine eventually_of_mem hxC fun y hy => .of_forall fun s => ?_
      by_cases hs : s ∈ Ioo 0 (2 * Real.pi)
      · rw [indicator_of_mem hs, show F y s = e (s, y) (1, 0) from indicator_of_mem hs _]
        exact ((e (s, y)).unit_le_opNorm _ (by simp)).trans (hM s hs y hy)
      · rw [indicator_of_notMem hs, show F y s = 0 from indicator_of_notMem hs _, norm_zero]
    · exact (((intervalIntegrable_sqrt_inv M).1.mono_set
        Ioo_subset_Ioc_self).integrable_indicator measurableSet_Ioo).intervalIntegrable
    · by_cases hs : s ∈ Ioo 0 (2 * Real.pi)
      · simp only [F, indicator_of_mem hs]
        have := (he (s, x) ⟨hs, trivial⟩).differentiableAt (isOpen_slab.mem_nhds ⟨hs, trivial⟩)
        exact (ContinuousAt.comp (f := fun y : ℝ × ℝ => (s, y)) this.continuousAt
          (by fun_prop)).clm_apply continuousAt_const
      · simp only [F, indicator_of_notMem hs]
        exact continuousAt_const
  refine ⟨fun p => (1 / 2 : ℝ) • (f p - star (f p)), by fun_prop, fun p => by simp, fun p hp => ?_⟩
  have hfp : HasFDerivAt f (e p) p :=
    (hg p hp).congr_of_eventuallyEq (eventually_of_mem (isOpen_slab.mem_nhds hp) hfg)
  have : StarModule ℝ ℍ[ℝ] := ⟨fun _ _ => by ext <;> simp⟩
  refine ((hfp.sub hfp.star).const_smul (1 / 2 : ℝ)).congr_fderiv
    (ContinuousLinearMap.ext fun v => ?_)
  change (1 / 2 : ℝ) • (e p v - star (e p v)) = e p v
  rw [Quaternion.star_eq_neg.2 (hre p hp v), sub_neg_eq_add, ← two_smul ℝ, smul_smul,
    one_div_mul_cancel two_ne_zero, one_smul]

/-- The derivative of a form on the plane. -/
theorem fderiv_planar {e : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]} {x : ℝ × ℝ}
    (he : DifferentiableAt ℝ e (Real.pi, x)) (u v : ℝ × ℝ) :
    fderiv ℝ (planar e) x u v = fderiv ℝ e (Real.pi, x) (0, u) (0, v) := by
  have h := HasFDerivAt.comp (g := e) x he.hasFDerivAt
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) Real.pi x)
  have h : HasFDerivAt (planar e) _ x :=
    h.clm_comp (hasFDerivAt_const (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) x)
  simp [h.fderiv]

/-- **The part along the first angle** of a form whose derivative does not see this angle. -/
theorem exists_vertical_primitive {e : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]}
    (he : ContDiffOn ℝ 1 e slab) (hre : ∀ p ∈ slab, ∀ v, (e p v).re = 0) {κ : ℝ × ℝ → ℍ[ℝ]}
    (hκ : ∀ p ∈ slab, ∀ u v, fderiv ℝ e p u v - fderiv ℝ e p v u =
      (u.2.1 * v.2.2 - u.2.2 * v.2.1) • κ p.2)
    (hb : ∀ C : Set (ℝ × ℝ), IsCompact C → ∃ M, ∀ t ∈ Ioo 0 (2 * Real.pi), ∀ x ∈ C,
      ‖e (t, x)‖ ≤ M * ((√t)⁻¹ + (√(2 * Real.pi - t))⁻¹)) :
    ∃ f : ℝ × ℝ × ℝ → ℍ[ℝ], Continuous f ∧ (∀ p, (f p).re = 0) ∧
      ∀ p ∈ slab, HasFDerivAt f (e p - planar e p.2 ∘L .snd ℝ ℝ (ℝ × ℝ)) p := by
  have hed {p : ℝ × ℝ × ℝ} (hp : p ∈ slab) : DifferentiableAt ℝ e p :=
    (he.contDiffAt (isOpen_slab.mem_nhds hp)).differentiableAt one_ne_zero
  have hβ : ContDiff ℝ 1 (planar e) :=
    (he.comp_contDiff (by fun_prop) mem_slab).clm_comp contDiff_const
  set β : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ] := fun q => planar e q.2 ∘L .snd ℝ ℝ (ℝ × ℝ)
  have hd (p : ℝ × ℝ × ℝ) : HasFDerivAt β
      ((ContinuousLinearMap.compL ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ) ℍ[ℝ]).flip (.snd ℝ ℝ (ℝ × ℝ)) ∘L
        fderiv ℝ (planar e) p.2 ∘L .snd ℝ ℝ (ℝ × ℝ)) p := by
    have h := HasFDerivAt.comp (g := planar e) p (hβ.differentiable one_ne_zero p.2).hasFDerivAt
      hasFDerivAt_snd
    exact (h.clm_comp (hasFDerivAt_const (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) p)).congr_fderiv
      (by simp)
  have hE {p : ℝ × ℝ × ℝ} (hp : p ∈ slab) := HasFDerivAt.sub (f := e) (g := β)
    (hed hp).hasFDerivAt (hd p)
  refine exists_primitive (e := e - β) (fun p hp => (hE hp).differentiableAt.differentiableWithinAt)
    (fun p hp v => ?_) (fun p hp u v => ?_) fun C hC => ?_
  · refine (Quaternion.re_sub (e p v) _).trans ?_
    rw [hre p hp, zero_sub, neg_eq_zero]
    exact hre _ (mem_slab p.2) _
  · rw [(hE hp).fderiv, ← sub_eq_zero]
    have h1 := hκ p hp u v
    have h2 := hκ _ (mem_slab p.2) (0, u.2) (0, v.2)
    rw [← fderiv_planar (hed (mem_slab _)), ← fderiv_planar (hed (mem_slab _))] at h2
    exact (sub_sub_sub_comm _ _ _ _).trans (sub_eq_zero.2 (h1.trans h2.symm))
  · obtain ⟨M, hM⟩ := hb C hC
    obtain ⟨N, hN⟩ := hC.exists_bound_of_continuousOn (f := planar e) hβ.continuous.continuousOn
    refine ⟨M + |N| * √(2 * Real.pi), fun t ht x hx => ?_⟩
    refine (norm_sub_le (e (t, x)) (β (t, x))).trans ?_
    rw [add_mul]
    refine add_le_add (hM t ht x hx) ?_
    have h1 : ‖β (t, x)‖ ≤ N :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (ContinuousLinearMap.norm_snd_le _ _ _)).trans (hN x hx))
    have h2 : 1 ≤ √(2 * Real.pi) * ((√t)⁻¹ + (√(2 * Real.pi - t))⁻¹) := by
      rw [mul_add]
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [← div_eq_mul_inv, one_le_div (Real.sqrt_pos.2 ht.1)]
      exact Real.sqrt_le_sqrt ht.2.le
    rw [mul_assoc]
    exact h1.trans ((le_abs_self N).trans (le_mul_of_one_le_right (abs_nonneg N) h2))

/-- The part of the form along the first angle can be integrated. -/
theorem intervalIntegrable_apply {e : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]} (he : ContinuousOn e slab)
    (hb : ∀ C : Set (ℝ × ℝ), IsCompact C → ∃ M, ∀ t ∈ Ioo 0 (2 * Real.pi), ∀ x ∈ C,
      ‖e (t, x)‖ ≤ M * ((√t)⁻¹ + (√(2 * Real.pi - t))⁻¹)) (x : ℝ × ℝ) :
    IntervalIntegrable (fun t => e (t, x) (1, 0)) volume 0 (2 * Real.pi) := by
  obtain ⟨M, hM⟩ := hb {x} isCompact_singleton
  refine (intervalIntegrable_sqrt_inv M).mono_fun' ?_ ?_
  all_goals rw [uIoc_of_le Real.two_pi_pos.le, ← restrict_Ioo_eq_restrict_Ioc]
  · exact ((he.comp (f := fun s : ℝ => (s, x)) (by fun_prop) fun s hs =>
      ⟨hs, trivial⟩).clm_apply continuousOn_const).aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact ((e (t, x)).unit_le_opNorm _ (by simp)).trans (hM t ht x rfl)

/-- **Derivatives at the ends**, where the form is continuous. -/
theorem hasFDerivAt_of_continuousOn {f : ℝ × ℝ × ℝ → ℍ[ℝ]} {f' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hf : ContinuousOn f (Icc 0 (2 * Real.pi) ×ˢ univ))
    (hf' : ∀ p ∈ slab, HasFDerivAt f (f' p) p)
    (hc : ContinuousOn f' (Icc 0 (2 * Real.pi) ×ˢ U)) {t : ℝ} (ht : t ∈ Icc 0 (2 * Real.pi))
    {x : ℝ × ℝ} (hx : x ∈ U) :
    HasFDerivAt (fun y => f (t, y)) (f' (t, x) ∘L .inr ℝ ℝ (ℝ × ℝ)) x := by
  have : (𝓝[Ioo 0 (2 * Real.pi)] t).NeBot := by
    rwa [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo Real.two_pi_pos.ne]
  have hc' : Tendsto (fun q : ℝ × ℝ × ℝ => f' q ∘L .inr ℝ ℝ (ℝ × ℝ))
      (𝓝[Icc 0 (2 * Real.pi)] t ×ˢ 𝓝 x) (𝓝 (f' (t, x) ∘L .inr ℝ ℝ (ℝ × ℝ))) := by
    rw [← hU.nhdsWithin_eq hx, ← nhdsWithin_prod_eq]
    exact (hc.clm_comp continuousOn_const) (t, x) ⟨ht, hx⟩
  refine hasFDerivAt_of_tendstoUniformlyOnFilter (l := 𝓝[Ioo 0 (2 * Real.pi)] t)
    (f := fun s y => f (s, y)) (f' := fun s y => f' (s, y) ∘L .inr ℝ ℝ (ℝ × ℝ))
    (g' := fun y => f' (t, y) ∘L .inr ℝ ℝ (ℝ × ℝ)) ?_ ?_ ?_
  · rw [tendstoUniformlyOnFilter_iff_tendsto]
    refine Tendsto.mono_right (.prodMk ?_ (hc'.mono_left (Filter.prod_mono
      (nhdsWithin_mono _ Ioo_subset_Icc_self) le_rfl))) (nhds_prod_eq.ge.trans
        (nhds_le_uniformity (f' (t, x) ∘L .inr ℝ ℝ (ℝ × ℝ))))
    exact hc'.comp (.prodMk (tendsto_const_pure.mono_right (pure_le_nhdsWithin ht)) tendsto_snd)
  · filter_upwards [prod_mem_prod self_mem_nhdsWithin univ_mem] with q hq
    exact (hf' q ⟨hq.1, trivial⟩).comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)
  · refine .of_forall fun y => ?_
    have := hf.comp (f := fun s : ℝ => (s, y)) (s := Icc 0 (2 * Real.pi)) (by fun_prop)
      fun s hs => ⟨hs, trivial⟩
    exact (this t ht).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)

/-- **Green's formula** for a form which has a primitive on the boundary of a rectangle. -/
theorem setIntegral_eq_zero {β : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℍ[ℝ]} (hβ : ContDiff ℝ 1 β) {G : ℝ × ℝ → ℍ[ℝ]}
    {a b : ℝ × ℝ} (hab : a ≤ b)
    (hG : ∀ x ∈ Icc a b, x.1 = a.1 ∨ x.1 = b.1 ∨ x.2 = a.2 ∨ x.2 = b.2 → HasFDerivAt G (β x) x) :
    ∫ x in Icc a b, (fderiv ℝ β x (1, 0) (0, 1) - fderiv ℝ β x (0, 1) (1, 0)) = 0 := by
  have hd (x v : ℝ × ℝ) : HasFDerivAt (fun y => β y v) ((fderiv ℝ β x).flip v) x := by
    exact ((hβ.differentiable one_ne_zero).differentiableAt.hasFDerivAt.clm_apply
      (hasFDerivAt_const v x)).congr_fderiv (by ext <;> simp)
  have hc (v : ℝ × ℝ) : Continuous fun x => β x v := by fun_prop
  have hI : Continuous fun x => fderiv ℝ β x := hβ.continuous_fderiv one_ne_zero
  have h := integral_divergence_prod_Icc_of_hasFDerivAt_of_le (fun x => β x (0, 1))
    (fun x => -β x (1, 0)) (fun x => (fderiv ℝ β x).flip (0, 1))
    (fun x => -(fderiv ℝ β x).flip (1, 0)) a b hab (hc _).continuousOn (hc _).neg.continuousOn
    (fun x _ => hd x _) (fun x _ => (hd x _).neg) ?_
  · refine (setIntegral_congr_fun measurableSet_Icc fun x _ => ?_).trans (h.trans ?_)
    · exact sub_eq_add_neg _ _
    have h1 (z : ℝ) (hz : z = a.2 ∨ z = b.2) :
        ∫ y in a.1..b.1, β (y, z) (1, 0) = G (b.1, z) - G (a.1, z) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => G (y, z))
        (fun y hy => ?_) (((hc _).comp (by fun_prop)).intervalIntegrable _ _)
      rw [uIcc_of_le hab.1] at hy
      have hz' : z ∈ Icc a.2 b.2 := by
        rcases hz with rfl | rfl
        exacts [left_mem_Icc.2 hab.2, right_mem_Icc.2 hab.2]
      exact (hG (y, z) ⟨⟨hy.1, hz'.1⟩, hy.2, hz'.2⟩ (.inr (.inr hz))).comp_hasDerivAt y
        ((hasDerivAt_id y).prodMk (hasDerivAt_const y z))
    have h2 (y : ℝ) (hy : y = a.1 ∨ y = b.1) :
        ∫ z in a.2..b.2, β (y, z) (0, 1) = G (y, b.2) - G (y, a.2) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z => G (y, z))
        (fun z hz => ?_) (((hc _).comp (by fun_prop)).intervalIntegrable _ _)
      rw [uIcc_of_le hab.2] at hz
      have hy' : y ∈ Icc a.1 b.1 := by
        rcases hy with rfl | rfl
        exacts [left_mem_Icc.2 hab.1, right_mem_Icc.2 hab.1]
      exact (hG (y, z) ⟨⟨hy'.1, hz.1⟩, hy'.2, hz.2⟩ (hy.imp_right .inl)).comp_hasDerivAt z
        ((hasDerivAt_const z y).prodMk (hasDerivAt_id z))
    simp only [intervalIntegral.integral_neg, h1 _ (.inl rfl), h1 _ (.inr rfl), h2 _ (.inl rfl),
      h2 _ (.inr rfl)]
    abel
  · refine Continuous.integrableOn_Icc ?_
    change Continuous fun x => fderiv ℝ β x (1, 0) (0, 1) + -fderiv ℝ β x (0, 1) (1, 0)
    fun_prop

end FurtherProofs.SplitCircles
