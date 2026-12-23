/-
Functions with given values on loops.
-/
import Canon.Lemmas.StatementNotions.Manifold.ArcCoordinates
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Functions with given values on loops

A function that vanishes near the ends of an embedded curve is the restriction of a smooth function
on the manifold, which vanishes near a given closed set.  So the same is true for finitely many
loops through one point that meet nowhere else.

## Main results

* `ContactClass.exists_curveFunction`: functions on a curve.
* `ContactClass.exists_loopFunction`: functions on loops.
* `ContactClass.exists_endPrimitive`: functions on the unit interval with a given derivative.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ContactClass

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

/-- **Functions on a curve.**  A function that vanishes near the ends of a curve, embedded between
them, is the restriction of a function that vanishes near a closed set. -/
theorem exists_curveFunction {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hγ' : ∀ u, mfderiv 𝓘(ℝ, ℝ) I γ u (1 : ℝ) ≠ 0) (hinj : InjOn γ (Ioo 0 1)) {C : Set M}
    (hC : IsClosed C) (hγC : ∀ u ∈ Ioo (0 : ℝ) 1, γ u ∉ C) (hC0 : γ 0 ∈ C) (hC1 : γ 1 ∈ C)
    {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) (h0 : ∀ᶠ u in 𝓝 0, m u = 0) (h1 : ∀ᶠ u in 𝓝 1, m u = 0) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x ∈ C, f =ᶠ[𝓝 x] 0) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, f (γ u) = m u := by
  obtain ⟨ε, hε, hε4, hm0, hm1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ (∀ u ∈ Icc 0 ε, m u = 0) ∧
      ∀ u ∈ Icc (1 - ε) 1, m u = 0 := by
    obtain ⟨a, ha, ha'⟩ := Metric.eventually_nhds_iff.1 h0
    obtain ⟨b, hb, hb'⟩ := Metric.eventually_nhds_iff.1 h1
    have h2 : min (min a b) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have h3 : min (min a b) (1 / 2) ≤ a := (min_le_left _ _).trans (min_le_left _ _)
    have h4 : min (min a b) (1 / 2) ≤ b := (min_le_left _ _).trans (min_le_right _ _)
    refine ⟨min (min a b) (1 / 2) / 2, by positivity, by linarith, fun u hu => ha' ?_,
      fun u hu => hb' ?_⟩ <;> rw [Real.dist_eq, abs_lt] <;> constructor <;>
      linarith [hu.1, hu.2]
  -- the parameter on the middle part of the curve
  set d : ℝ := 1 / 2 - ε / 2 with hd
  have hd0 : 0 < d := by linarith
  let φ : ℝ → ℝ := fun v => 1 / 2 + d * v
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hφI : ∀ v ∈ Icc (-1 : ℝ) 1, φ v ∈ Ioo (0 : ℝ) 1 := fun v hv => by
    constructor <;> simp only [φ] <;> nlinarith [hv.1, hv.2]
  have hne : ∀ v ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I (γ ∘ φ) (Icc (-1) 1) v ≠ 0 := by
    intro v hv h
    have h2 : HasDerivAt φ d v :=
      (((hasDerivAt_id' v).const_mul d).const_add (1 / 2)).congr_deriv (mul_one d)
    have h3 := HasMFDerivAt.comp v (hγ.mdifferentiableAt (by simp) (x := φ v)).hasMFDerivAt
      h2.hasFDerivAt.hasMFDerivAt
    rw [mfderivWithin_eq_mfderiv (uniqueDiffOn_Icc (by norm_num) v hv).uniqueMDiffWithinAt
      h3.mdifferentiableAt, h3.mfderiv] at h
    have h4 : mfderiv 𝓘(ℝ, ℝ) I γ (φ v) ((1 : ℝ) • d) = 0 := DFunLike.congr_fun h (1 : ℝ)
    refine hγ' (φ v) ((smul_eq_zero.1 ((map_smul (mfderiv 𝓘(ℝ, ℝ) I γ (φ v)) d (1 : ℝ)).symm.trans
      ?_)).resolve_left hd0.ne')
    rw [← h4]
    congr 1
    simp
  obtain ⟨r, hr, hrγ⟩ := StatementNotions.exists_arc_parameter (I := I) (γ := γ ∘ φ)
    (hγ.comp hφ.contMDiff).contMDiffOn hne
    (hinj.comp (fun a _ b _ h => mul_left_cancel₀ hd0.ne' (add_left_cancel h)) hφI)
  have hρ : ∀ u ∈ Icc (ε / 2) (1 - ε / 2), 1 / 2 + d * r (γ u) = u := fun u hu => by
    have h2 : φ ((u - 1 / 2) / d) = u := by simp only [φ]; field_simp; ring
    have h3 : r (γ (φ ((u - 1 / 2) / d))) = (u - 1 / 2) / d := hrγ ((u - 1 / 2) / d)
      ⟨(le_div_iff₀ hd0).2 (by linarith [hu.1]), (div_le_iff₀ hd0).2 (by linarith [hu.2])⟩
    rw [h2] at h3
    rw [h3]
    exact h2
  -- a function that is zero near the ends
  have hcl : ∀ a b : ℝ, IsClosed (γ '' Icc a b) := fun a b =>
    (isCompact_Icc.image hγ.continuous).isClosed
  have hoff : ∀ u ∈ Icc ε (1 - ε), ∀ v ∈ Icc (0 : ℝ) 1, γ v = γ u → v = u := fun u hu v hv h => by
    have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rcases hv.1.eq_or_lt with rfl | h2
    · exact (hγC u hu' (h ▸ hC0)).elim
    rcases hv.2.eq_or_lt with rfl | h3
    · exact (hγC u hu' (h ▸ hC1)).elim
    exact hinj ⟨h2, h3⟩ hu' h
  obtain ⟨θ, hθ0, hθ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := ⊤)
    ((hC.union (hcl 0 (ε / 2))).union (hcl (1 - ε / 2) 1)) (hcl ε (1 - ε)) (by
      rw [disjoint_left]
      rintro _ ((hx | ⟨v, hv, hvx⟩) | ⟨v, hv, hvx⟩) ⟨u, hu, rfl⟩
      · exact hγC u ⟨by linarith [hu.1], by linarith [hu.2]⟩ hx
      · linarith [hoff u hu v ⟨hv.1, by linarith [hv.2]⟩ hvx, hu.1, hv.2]
      · linarith [hoff u hu v ⟨by linarith [hv.1], hv.2⟩ hvx, hu.2, hv.1])
  rw [eventually_nhdsSet_iff_forall] at hθ0
  refine ⟨fun x => θ x * m (1 / 2 + d * r x), θ.contMDiff.mul (hm.contMDiff.comp
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.comp hr)), fun x hx => ?_,
    fun u hu => ?_⟩
  · filter_upwards [hθ0 x (Or.inl (Or.inl hx))] with y hy
    simp [hy]
  · show θ (γ u) * m (1 / 2 + d * r (γ u)) = m u
    by_cases h2 : u ∈ Icc (ε / 2) (1 - ε / 2)
    · rw [hρ u h2]
      by_cases h3 : u ∈ Icc ε (1 - ε)
      · rw [hθ1.self_of_nhdsSet _ (mem_image_of_mem γ h3), one_mul]
      · have h4 : m u = 0 := by
          rcases le_or_gt u ε with h4 | h4
          · exact hm0 u ⟨hu.1, h4⟩
          · exact hm1 u ⟨(not_le.1 fun h5 => h3 ⟨h4.le, h5⟩).le, hu.2⟩
        rw [h4, mul_zero]
    · rcases lt_or_ge u (ε / 2) with h3 | h3
      · rw [(hθ0 _ (Or.inl (Or.inr ⟨u, ⟨hu.1, h3.le⟩, rfl⟩))).self_of_nhds, zero_mul,
          hm0 u ⟨hu.1, by linarith⟩]
      · have h4 : 1 - ε / 2 ≤ u := (not_le.1 fun h5 => h2 ⟨h3, h5⟩).le
        rw [(hθ0 _ (Or.inr ⟨u, ⟨h4, hu.2⟩, rfl⟩)).self_of_nhds, zero_mul,
          hm1 u ⟨by linarith, hu.2⟩]

/-- **Functions on loops.**  Functions on finitely many loops, embedded but for one common point,
that vanish near the ends are the restrictions of one function, which vanishes near a closed set
that contains the point and nothing else of the loops. -/
theorem exists_loopFunction {κ : Type*} [Finite κ] {g : κ → ℝ → M}
    (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (g i))
    (hg' : ∀ i u, mfderiv 𝓘(ℝ, ℝ) I (g i) u (1 : ℝ) ≠ 0)
    (hinj : ∀ i k, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, g i u = g k v → i = k ∧ u = v)
    {C : Set M} (hC : IsClosed C) (hgC : ∀ i, ∀ u ∈ Ioo (0 : ℝ) 1, g i u ∉ C)
    (hC0 : ∀ i, g i 0 ∈ C) (hC1 : ∀ i, g i 1 ∈ C) {m : κ → ℝ → ℝ}
    (hm : ∀ i, ContDiff ℝ ∞ (m i)) (h0 : ∀ i, ∀ᶠ u in 𝓝 0, m i u = 0)
    (h1 : ∀ i, ∀ᶠ u in 𝓝 1, m i u = 0) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x ∈ C, f =ᶠ[𝓝 x] 0) ∧
      ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, f (g i u) = m i u := by
  have key : ∀ i, ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ x ∈ C ∪ ⋃ k ∈ {k | k ≠ i}, g k '' Icc 0 1, f =ᶠ[𝓝 x] 0) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, f (g i u) = m i u := fun i => by
    refine exists_curveFunction (hg i) (hg' i)
      (fun u hu v hv h => (hinj i i u hu v (Ioo_subset_Icc_self hv) h).2)
      (hC.union ((toFinite _).isClosed_biUnion fun k _ =>
        (isCompact_Icc.image (hg k).continuous).isClosed)) ?_ (Or.inl (hC0 i)) (Or.inl (hC1 i))
      (hm i) (h0 i) (h1 i)
    rintro u hu (h | h)
    · exact hgC i u hu h
    · obtain ⟨k, hk, v, hv, h⟩ := mem_iUnion₂.1 h
      exact hk (hinj i k u hu v hv h.symm).1.symm
  choose f hf hfC hfm using key
  have := Fintype.ofFinite κ
  refine ⟨fun x => ∑ i, f i x, contMDiff_finsetSum fun i _ => hf i, fun x hx => ?_,
    fun i u hu => ?_⟩
  · filter_upwards [eventually_all.2 fun i => hfC i x (Or.inl hx)] with y hy
    exact Finset.sum_eq_zero fun i _ => hy i
  · refine (Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)).trans (hfm i u hu)
    exact (hfC k _ (Or.inr (mem_iUnion₂.2 ⟨i, hk.symm, u, hu, rfl⟩))).self_of_nhds

/-- **Primitives.**  A function that vanishes near the ends of the unit interval is, up to a
multiple of one with a positive integral, the derivative of a function that vanishes there. -/
theorem exists_endPrimitive {k e : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (he : ContDiff ℝ ∞ e)
    (h0 : ∀ᶠ u in 𝓝 0, k u = 0 ∧ e u = 0) (h1 : ∀ᶠ u in 𝓝 1, k u = 0 ∧ e u = 0)
    (hpos : 0 < ∫ u in (0 : ℝ)..1, e u) :
    ∃ (c : ℝ) (m : ℝ → ℝ), ContDiff ℝ ∞ m ∧ (∀ᶠ u in 𝓝 0, m u = 0) ∧ (∀ᶠ u in 𝓝 1, m u = 0) ∧
      ∀ u, HasDerivAt m (k u - c * e u) u := by
  set c : ℝ := (∫ u in (0 : ℝ)..1, k u) / ∫ u in (0 : ℝ)..1, e u with hc
  have hh : ContDiff ℝ ∞ fun u => k u - c * e u := hk.sub (contDiff_const.mul he)
  have hint : ∀ a b, IntervalIntegrable (fun u => k u - c * e u) MeasureTheory.volume a b :=
    fun a b => hh.continuous.intervalIntegrable a b
  have hd : ∀ u, HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, (k s - c * e s)) (k u - c * e u) u :=
    fun u => intervalIntegral.integral_hasDerivAt_right (hint 0 u)
      (hh.continuous.stronglyMeasurableAtFilter _ _) hh.continuous.continuousAt
  -- the function vanishes near a zero near which its derivative vanishes
  have key : ∀ a : ℝ, (∫ s in (0 : ℝ)..a, (k s - c * e s)) = 0 →
      (∀ᶠ u in 𝓝 a, k u = 0 ∧ e u = 0) → ∀ᶠ u in 𝓝 a, ∫ s in (0 : ℝ)..u, (k s - c * e s) = 0 := by
    intro a ha h
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
    filter_upwards [Metric.ball_mem_nhds a hε] with u hu
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a u), ha, zero_add]
    refine (intervalIntegral.integral_congr (g := fun _ => 0) fun s hs => ?_).trans
      intervalIntegral.integral_zero
    obtain ⟨h1, h2⟩ := hball s ((convex_ball a ε).ordConnected.uIcc_subset
      (Metric.mem_ball_self hε) hu hs)
    simp only [h1, h2, mul_zero, sub_zero]
  refine ⟨c, fun u => ∫ s in (0 : ℝ)..u, (k s - c * e s), contDiff_infty_iff_deriv.2
    ⟨fun u => (hd u).differentiableAt, ?_⟩, key 0 intervalIntegral.integral_same h0,
    key 1 ?_ h1, hd⟩
  · rwa [show deriv (fun u => ∫ s in (0 : ℝ)..u, (k s - c * e s)) = fun u => k u - c * e u from
      funext fun u => (hd u).deriv]
  · rw [intervalIntegral.integral_sub (hk.continuous.intervalIntegrable 0 1)
      ((show Continuous fun u => c * e u from continuous_const.mul he.continuous).intervalIntegrable
        0 1),
      intervalIntegral.integral_const_mul, hc, div_mul_cancel₀ _ hpos.ne', sub_self]

end ContactClass
