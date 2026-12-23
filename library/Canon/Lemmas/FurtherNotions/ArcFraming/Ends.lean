/-
The end of a band at a framed point, about a given arc.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.Strict
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# The end of a band at a framed point

An arc `g` of a manifold with boundary sets out from the centre of a framed point `ζ`, an interval
in the boundary, and leaves the boundary strictly inwards: every function that supports the manifold
at the centre grows along `g` with positive speed. This file constructs the end of a band about `g`
at this framed point. It is a smooth map of the rectangle `[0, 1] × [-1, 1]` whose end line is `ζ`
and whose centre line is `g`, and all its curves `s ↦ (s, t)` leave the boundary strictly inwards.

Near the centre the band is drawn in a chart, in which the curve at `t` is made of points of the
segments from `ζ t` to points which the arc `g` aims at. Off the centre the points of the framed
point are carried inwards by an inward push.

## Main results

* `FurtherNotions.ArcFraming.exists_coneMap`: the end of the band near the centre.
* `FurtherNotions.ArcFraming.exists_endMap`: the end of the band.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.ArcFraming

open Skein Manifold FurtherNotions.TransverseEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W]

/-- **The end of a band near the centre of a framed point.** Let the arc `g` set out from the centre
of `ζ` and leave the boundary strictly inwards. There is a smooth map `M` of `[0, η] × [-1, 1]` with
the end line `ζ` and the centre line `g`, and there is a bump function `β` about the centre with the
following properties. For `s > 0` the point `M (s, t)` is `ζ t` if `β t` vanishes, and an interior
point of the manifold otherwise. Where `β t = 1` the curve `s ↦ M (s, t)` leaves the boundary
strictly inwards. -/
theorem exists_coneMap {ζ g : ℝ → W} (hζ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ ζ (Icc (-1) 1))
    (hg : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ g (Icc 0 1)) (h0 : ζ 0 = g 0)
    (hin : ∀ f, IsSupportFunction I univ (g 0) f →
      0 < derivWithin (fun s => f (g s)) (Icc 0 1) 0) :
    ∃ (η : ℝ) (β : ContDiffBump (0 : ℝ)) (M : ℝ × ℝ → W), 0 < η ∧ η ≤ 1 ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ M (Icc 0 η ×ˢ Icc (-1) 1) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, M (0, t) = ζ t) ∧ (∀ s ∈ Icc 0 η, M (s, 0) = g s) ∧
      (∀ s ∈ Ioc 0 η, ∀ t ∈ Icc (-1 : ℝ) 1, (β t = 0 → M (s, t) = ζ t) ∧
        (β t ≠ 0 → I.IsInteriorPoint (M (s, t)))) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, β t = 1 → ∀ f, IsSupportFunction I univ (ζ t) f →
        0 < derivWithin (fun s => f (M (s, t))) (Icc 0 1) 0 := by
  set φ := extChartAt I (g 0) with hφ
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h0ζ : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨r, hr, hrt⟩ := exists_pos_ball_inter_range_subset_target (J := I) (g 0)
  obtain ⟨v, hv, R, hR, hc⟩ := exists_add_smul_derivWithin_mem_interior (N := univ) (c := g)
    (φ := φ) contMDiffAt_extChartAt (isInvertible_mfderiv_extChartAt
      (mem_extChartAt_source _)).surjective I.convex_range I.nonempty_interior (mem_range_self _)
    (Eventually.of_forall fun x => mem_range_self _) (hg 0 h01) hin
  -- the framed point and the arc near the centre
  have hD : chartDisc I (g 0) (r / 4) ∈ 𝓝 (g 0) :=
    (isOpen_chartDisc _ _).mem_nhds (mem_chartDisc_self _ (by linarith))
  obtain ⟨t₂, ht₂, hζD⟩ : ∃ t₂ > 0, ∀ t ∈ Icc (-1 : ℝ) 1, |t| < t₂ →
      ζ t ∈ chartDisc I (g 0) (r / 4) := by
    have h1 := (hζ.continuousOn 0 h0ζ).preimage_mem_nhdsWithin (by rwa [h0])
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    exact ⟨ε, hε, fun t ht htε => h2 ⟨by simpa using htε, ht⟩⟩
  obtain ⟨η, hη, hη1, hηR, hgD⟩ : ∃ η > 0, η ≤ 1 ∧ η ≤ R ∧ ∀ s ∈ Ioc (0 : ℝ) η,
      g s ∈ chartDisc I (g 0) (r / 4) ∧ φ (g 0) + R • slope (φ ∘ g) 0 s ∈ interior (range I) := by
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), g s ∈ chartDisc I (g 0) (r / 4) := by
      have h2 := hg.continuousOn 0 h01
      rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE zero_lt_one] at h2
      exact (h2.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).eventually hD
    obtain ⟨u, hu, h2⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
      (h1.and (eventually_add_smul_slope_mem_interior hv hc))
    exact ⟨min u (min 1 R), lt_min hu (lt_min one_pos hR),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
      fun s hs => h2 ⟨hs.1, hs.2.trans (min_le_left _ _)⟩⟩
  have hgD' : ∀ s ∈ Icc 0 η, g s ∈ chartDisc I (g 0) (r / 4) := fun s hs => by
    rcases hs.1.eq_or_lt with rfl | h1
    · exact mem_of_mem_nhds hD
    · exact (hgD s ⟨h1, hs.2⟩).1
  let β : ContDiffBump (0 : ℝ) := ⟨t₂ / 4, t₂ / 2, by linarith, by linarith⟩
  have hβ0 : β 0 = 1 := β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le)
  have hβt : ∀ t, β t ≠ 0 → |t| < t₂ := fun t ht => by
    have h1 : t ∈ Metric.ball (0 : ℝ) (t₂ / 2) := β.support_eq ▸ ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h1
    linarith
  -- the band in the chart
  set y : ℝ × ℝ → E := fun q => φ (ζ q.2) +
    β q.2 • (φ (g q.1) - φ (g 0) - (q.1 / R) • (φ (ζ q.2) - φ (g 0))) with hy
  have hcombo : ∀ s, s ≠ 0 → ∀ t, y (s, t) = (1 - β t * (s / R)) • φ (ζ t) +
      (β t * (s / R)) • (φ (g 0) + R • slope (φ ∘ g) 0 s) := fun s hs t => by
    have h1 : (β t * (s / R)) • R • slope (φ ∘ g) 0 s = β t • (φ (g s) - φ (g 0)) := by
      rw [slope_def_module, sub_zero, smul_smul, smul_smul]
      congr 1
      field_simp
    rw [smul_add, h1, hy]
    module
  have hweight : ∀ s ∈ Icc 0 η, ∀ t, β t * (s / R) ∈ Icc (0 : ℝ) 1 := fun s hs t =>
    ⟨mul_nonneg β.nonneg (div_nonneg hs.1 hR.le), mul_le_one₀ β.le_one (div_nonneg hs.1 hR.le)
      ((div_le_one hR).2 (hs.2.trans hηR))⟩
  have hyr : ∀ s ∈ Icc 0 η, ∀ t ∈ Icc (-1 : ℝ) 1, |t| < t₂ → y (s, t) ∈ φ.target := by
    intro s hs t ht htt
    have hζr : φ (ζ t) ∈ range I :=
      extChartAt_target_subset_range _ (φ.map_source (hζD t ht htt).1)
    refine hrt ⟨?_, ?_⟩
    · have e1 : ‖φ (ζ t) - φ (g 0)‖ < r / 4 := by
        rw [← dist_eq_norm]
        exact (hζD t ht htt).2
      have e2 : ‖φ (g s) - φ (g 0)‖ < r / 4 := by
        rw [← dist_eq_norm]
        exact (hgD' s hs).2
      have h2 : ‖(s / R) • (φ (ζ t) - φ (g 0))‖ ≤ ‖φ (ζ t) - φ (g 0)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs.1 hR.le)]
        exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hR).2 (hs.2.trans hηR))
      have h3 : ‖β t • (φ (g s) - φ (g 0) - (s / R) • (φ (ζ t) - φ (g 0)))‖ ≤
          ‖φ (g s) - φ (g 0)‖ + ‖φ (ζ t) - φ (g 0)‖ := by
        rw [norm_smul, Real.norm_of_nonneg β.nonneg]
        exact (mul_le_of_le_one_left (norm_nonneg _) β.le_one).trans
          ((norm_sub_le _ _).trans (add_le_add_right h2 _))
      have h4 : y (s, t) - φ (g 0) = (φ (ζ t) - φ (g 0)) +
          β t • (φ (g s) - φ (g 0) - (s / R) • (φ (ζ t) - φ (g 0))) :=
        add_sub_right_comm _ _ _
      rw [Metric.mem_ball, dist_eq_norm, h4]
      exact (norm_add_le _ _).trans_lt (by linarith)
    · rcases hs.1.eq_or_lt with rfl | h1
      · simpa [hy] using hζr
      · rw [hcombo s h1.ne']
        exact I.convex_range hζr (interior_subset (hgD s ⟨h1, hs.2⟩).2)
          (sub_nonneg.2 (hweight s hs t).2) (hweight s hs t).1 (by ring)
  have hsrc : MapsTo (fun q : ℝ × ℝ => g q.1) (Icc 0 η ×ˢ Icc (-1) 1) (chartAt H (g 0)).source :=
    fun q hq => by simpa only [extChartAt_source] using (hgD' q.1 hq.1).1
  have hgs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun q : ℝ × ℝ => φ (g q.1))
      (Icc 0 η ×ˢ Icc (-1) 1) :=
    contMDiffOn_extChartAt.comp (hg.comp contDiff_fst.contMDiff.contMDiffOn fun q hq =>
      ⟨hq.1.1, hq.1.2.trans hη1⟩) hsrc
  have hζs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q : ℝ × ℝ => ζ q.2) (Icc 0 η ×ˢ Icc (-1) 1) :=
    hζ.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2
  set M : ℝ × ℝ → W := fun q => if |q.2| < t₂ then φ.symm (y q) else ζ q.2 with hM
  have hMy : ∀ q : ℝ × ℝ, |q.2| < t₂ → M q = φ.symm (y q) := fun q hq => if_pos hq
  have hMζ : ∀ q : ℝ × ℝ, q.2 ∈ Icc (-1 : ℝ) 1 → y q = φ (ζ q.2) → M q = ζ q.2 := by
    intro q hq h1
    by_cases h2 : |q.2| < t₂
    · rw [hMy q h2, h1, φ.left_inv (hζD q.2 hq h2).1]
    · exact if_neg h2
  have hyβ : ∀ q : ℝ × ℝ, β q.2 = 0 → y q = φ (ζ q.2) := fun q hq => by
    simp only [hy, hq, zero_smul, add_zero]
  have hy0 : ∀ t, y (0, t) = φ (ζ t) := fun t => by simp [hy]
  refine ⟨η, β, M, hη, hη1, fun q hq => ?_, fun t ht => hMζ (0, t) ht (hy0 t), fun s hs => ?_,
    fun s hs t ht => ⟨fun hβ => hMζ (s, t) ht (hyβ (s, t) hβ), fun hβ => ?_⟩,
    fun t ht hβ f hf => ?_⟩
  · by_cases h1 : |q.2| < t₂
    · set S : Set (ℝ × ℝ) := {p | p ∈ Icc 0 η ×ˢ Icc (-1 : ℝ) 1 ∧ |p.2| < t₂} with hS
      have hφζ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun q : ℝ × ℝ => φ (ζ q.2)) S :=
        contMDiffOn_extChartAt.comp (hζs.mono fun p hp => hp.1) fun p hp => by
          have h3 := (hζD p.2 hp.1.2 hp.2).1
          rwa [extChartAt_source] at h3
      have hβs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × ℝ => β q.2) S :=
        (β.contDiff.comp contDiff_snd).contMDiff.contMDiffOn
      have hR' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × ℝ => q.1 / R) S :=
        (contDiff_fst.div_const R).contMDiff.contMDiffOn
      have hys : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ y S :=
        hφζ.add (hβs.smul (((hgs.mono fun p hp => hp.1).sub contMDiffOn_const).sub
          (hR'.smul (hφζ.sub contMDiffOn_const))))
      have h2 := (contMDiffOn_extChartAt_symm (g 0)).comp hys fun p hp =>
        hyr p.1 hp.1.1 p.2 hp.1.2 hp.2
      have h3 : {p : ℝ × ℝ | |p.2| < t₂} ∈ 𝓝 q :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds h1
      exact ((h2.congr fun p hp => hMy p hp.2) q ⟨hq, h1⟩).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ h3)
    · refine (hζs q hq).congr_of_eventuallyEq ?_ (if_neg h1)
      have h2 : {p : ℝ × ℝ | t₂ / 2 < |p.2|} ∈ 𝓝 q :=
        (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by
          show t₂ / 2 < |q.2|
          linarith [not_lt.1 h1])
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h2] with p hp hp'
      refine hMζ p hp.2 (hyβ p (β.zero_of_le_dist ?_))
      rw [Real.dist_eq, sub_zero]
      exact le_of_lt hp'
  · rw [hMy (s, 0) (by simpa using ht₂)]
    have h1 : y (s, 0) = φ (g s) := by simp [hy, hβ0, h0]
    rw [h1, φ.left_inv (hgD' s hs).1]
  · have h1 := hβt t hβ
    have hs' : s ∈ Icc 0 η := Ioc_subset_Icc_self hs
    have h2 := hyr s hs' t ht h1
    rw [hMy (s, t) h1, isInteriorPoint_iff_extChartAt (φ.map_target h2), ← hφ, φ.right_inv h2,
      hcombo s hs.1.ne' t]
    exact I.convex_range.combo_closure_interior_mem_interior
      (subset_closure (extChartAt_target_subset_range _ (φ.map_source (hζD t ht h1).1)))
      (hgD s hs).2 (sub_nonneg.2 (hweight s hs' t).2)
      (mul_pos (lt_of_le_of_ne β.nonneg (Ne.symm hβ)) (div_pos hs.1 hR)) (by ring)
  · have h1 := hβt t (by rw [hβ]; exact one_ne_zero)
    have hz := (hζD t ht h1).1
    obtain ⟨g', hg'0, hg'⟩ := exists_hasFDerivWithinAt_comp_symm hz
      (hf.contMDiffAt.mdifferentiableAt (by simp)) hf.mfderiv_ne
    have hpos : 0 < g' (φ (g 0) + R • v - φ (ζ t)) := by
      refine apply_sub_pos_of_mem_interior I.convex_range
        (extChartAt_target_subset_range _ (φ.map_source hz)) hc hg' ?_ ?_ hg'0
      · show f (φ.symm (φ (ζ t))) = 0
        rw [φ.left_inv hz, hf.apply_eq]
      · have h2 : Tendsto φ.symm (𝓝 (φ (ζ t))) (𝓝 (φ.symm (φ (ζ t)))) :=
          continuousAt_extChartAt_symm' hz
        rw [φ.left_inv hz] at h2
        have h3 := hf.nonneg
        rw [nhdsWithin_univ] at h3
        exact (h2.mono_left nhdsWithin_le_nhds).eventually h3
    have hcurve : HasDerivWithinAt (fun s => y (s, t)) (R⁻¹ • (φ (g 0) + R • v - φ (ζ t)))
        (Icc 0 η) 0 := by
      have h2 : HasDerivWithinAt (fun s => φ (ζ t) + (φ (g s) - φ (g 0) -
          (s / R) • (φ (ζ t) - φ (g 0)))) (v - (1 / R) • (φ (ζ t) - φ (g 0))) (Icc 0 η) 0 :=
        (((hv.mono (Icc_subset_Icc_right hη1)).sub_const _).sub
          (((hasDerivWithinAt_id _ _).div_const R).smul_const _)).const_add _
      have h3 : R⁻¹ • (φ (g 0) + R • v - φ (ζ t)) = v - (1 / R) • (φ (ζ t) - φ (g 0)) := by
        rw [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hR.ne', one_div]
        module
      rw [h3]
      exact h2.congr (fun s _ => by simp [hy, hβ]) (by simp [hy, hβ])
    have h4 := HasFDerivWithinAt.comp_hasDerivWithinAt (0 : ℝ) (f := fun s => y (s, t))
      (t := range I) (l := fun z => f (φ.symm z)) (by rw [hy0]; exact hg') hcurve fun s hs =>
        extChartAt_target_subset_range _ (hyr s hs t ht h1)
    have h5 : HasDerivWithinAt (fun s => f (M (s, t))) (g' (R⁻¹ • (φ (g 0) + R • v - φ (ζ t))))
        (Icc 0 1) 0 := by
      refine (h4.congr (fun s _ => ?_) ?_).mono_of_mem_nhdsWithin ?_
      · rw [hMy (s, t) h1]
        rfl
      · rw [hMy (0, t) h1]
        rfl
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hη)]
          with s hs hs'
        exact ⟨hs.1, le_of_lt hs'⟩
    rw [h5.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 h01), map_smul, smul_eq_mul]
    exact mul_pos (inv_pos.2 hR) hpos

/-- **The end of a band at a framed point.** Let the arc `g` set out from the centre of `ζ`, leave
the boundary strictly inwards and run in the interior of the manifold. There is a smooth map `A` of
the rectangle `[0, 1] × [-1, 1]` with the end line `ζ` and the centre line `g`, which does not
depend on the second variable where the first is at least `1/3`. It maps the points between the two
end lines to the interior, and its curves `s ↦ A (s, t)` leave the boundary strictly inwards. -/
theorem exists_endMap [FiniteDimensional ℝ E] [T2Space W] {ζ g : ℝ → W}
    (hζ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ ζ (Icc (-1) 1)) (hg : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ g (Icc 0 1))
    (h0 : ζ 0 = g 0) (hint : ∀ s ∈ Ioo (0 : ℝ) 1, I.IsInteriorPoint (g s))
    (hin : ∀ f, IsSupportFunction I univ (g 0) f →
      0 < derivWithin (fun s => f (g s)) (Icc 0 1) 0) :
    ∃ A : ℝ × ℝ → W, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ A bandRect ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, A (0, t) = ζ t) ∧ (∀ s ∈ Icc (0 : ℝ) 1, A (s, 0) = g s) ∧
      (∀ q : ℝ × ℝ, 1 / 3 ≤ q.1 → A q = g q.1) ∧
      (∀ q ∈ bandRect, q.1 ∈ Ioo (0 : ℝ) 1 → I.IsInteriorPoint (A q)) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, ∀ f, IsSupportFunction I univ (ζ t) f →
        0 < derivWithin (fun s => f (A (s, t))) (Icc 0 1) 0 := by
  obtain ⟨η, β, M, hη, hη1, hMs, hM0, hMg, hMi, hMin⟩ := exists_coneMap hζ hg h0 hin
  obtain ⟨P, hP, hPK⟩ := exists_isInwardPush (I := I)
    (isCompact_Icc.image_of_continuousOn hζ.continuousOn)
  have hβ0 : β 0 = 1 := β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le)
  let χ : ContDiffBump (0 : ℝ) := ⟨η / 6, η / 3, by linarith, by linarith⟩
  have hχ0 : ∀ s, η / 3 ≤ s → χ s = 0 := fun s hs => χ.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero]
    exact hs.trans (le_abs_self s))
  have hχ1 : ∀ s, |s| ≤ η / 6 → χ s = 1 := fun s hs => χ.one_of_mem_closedBall (by
    rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero])
  have hβ01 : ∀ t, 1 - β t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨sub_nonneg.2 β.le_one, sub_le_self _ β.nonneg⟩
  have hχt : ∀ s, ∀ t ∈ Icc (-1 : ℝ) 1, χ s * t ∈ Icc (-1 : ℝ) 1 := fun s t ht => by
    refine abs_le.1 ?_
    rw [abs_mul, abs_of_nonneg χ.nonneg]
    exact mul_le_one₀ χ.le_one (abs_nonneg t) (abs_le.2 ht)
  -- the end, and the arc
  set B : ℝ × ℝ → W := fun q =>
    P (q.1 * (1 - β (χ q.1 * q.2)), M (q.1, χ q.1 * q.2)) with hB
  have hBg : ∀ q : ℝ × ℝ, q.1 ∈ Icc 0 η → χ q.1 * q.2 = 0 → B q = g q.1 := fun q hq h => by
    simp only [hB, h, hβ0, sub_self, mul_zero, hP.zero, hMg q.1 hq]
  set A : ℝ × ℝ → W := fun q => if q.1 < η then B q else g q.1 with hA
  have hAB : ∀ q : ℝ × ℝ, q.1 < η → A q = B q := fun q hq => if_pos hq
  have hAg : ∀ q : ℝ × ℝ, η / 3 ≤ q.1 → A q = g q.1 := fun q hq => by
    by_cases h1 : q.1 < η
    · rw [hAB q h1, hBg q ⟨by linarith, h1.le⟩ (by rw [hχ0 _ hq, zero_mul])]
    · exact if_neg h1
  refine ⟨A, fun q hq => ?_, fun t ht => ?_, fun s hs => ?_, fun q hq => hAg q (by linarith),
    fun q hq hq1 => ?_, fun t ht f hf => ?_⟩
  · by_cases h1 : q.1 < η
    · set S : Set (ℝ × ℝ) := {p | p ∈ bandRect ∧ p.1 < η} with hS
      have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => χ p.1 * p.2 :=
        (χ.contDiff.comp contDiff_fst).mul contDiff_snd
      have hMS : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ => M (p.1, χ p.1 * p.2)) S :=
        hMs.comp (contDiff_fst.prodMk hw).contMDiff.contMDiffOn fun p hp =>
          ⟨⟨hp.1.1.1, le_of_lt hp.2⟩, hχt p.1 p.2 hp.1.2⟩
      have hτ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × ℝ => p.1 * (1 - β (χ p.1 * p.2))) S :=
        (contDiff_fst.mul (contDiff_const.sub (β.contDiff.comp hw))).contMDiff.contMDiffOn
      have hBS : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ B S :=
        hP.contMDiffOn.comp (hτ.prodMk hMS) fun p hp =>
          ⟨⟨mul_nonneg hp.1.1.1 (hβ01 _).1, mul_le_one₀ hp.1.1.2 (hβ01 _).1 (hβ01 _).2⟩, mem_univ _⟩
      have h3 : {p : ℝ × ℝ | p.1 < η} ∈ 𝓝 q :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds h1
      exact ((hBS.congr fun p hp => hAB p hp.2) q ⟨hq, h1⟩).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ h3)
    · have h3 : {p : ℝ × ℝ | η / 3 < p.1} ∈ 𝓝 q :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds (by
          show η / 3 < q.1
          linarith [not_lt.1 h1])
      refine ((hg.comp contDiff_fst.contMDiff.contMDiffOn fun p hp => hp.1 :
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ => g p.1) bandRect) q
        hq).congr_of_eventuallyEq ?_ (if_neg h1)
      filter_upwards [mem_nhdsWithin_of_mem_nhds h3] with p hp
      exact hAg p (le_of_lt hp)
  · rw [hAB (0, t) hη]
    simp only [hB, zero_mul, hP.zero, hχ1 0 (by rw [abs_zero]; positivity), one_mul, hM0 t ht]
  · by_cases h1 : s < η
    · rw [hAB (s, 0) h1, hBg (s, 0) ⟨hs.1, h1.le⟩ (mul_zero _)]
    · exact if_neg h1
  · by_cases h1 : q.1 < η
    · rw [hAB q h1]
      have hs : q.1 ∈ Ioc 0 η := ⟨hq1.1, h1.le⟩
      have ht := hχt q.1 q.2 hq.2
      by_cases h2 : β (χ q.1 * q.2) = 0
      · simp only [hB, h2, sub_zero, mul_one, (hMi q.1 hs _ ht).1 h2]
        exact hPK q.1 ⟨hq1.1, hq1.2.le⟩ _ (mem_image_of_mem ζ ht)
      · have h3 := hP.notMem (q.1 * (1 - β (χ q.1 * q.2)))
          ⟨mul_nonneg hq1.1.le (hβ01 _).1, mul_le_one₀ hq1.2.le (hβ01 _).1 (hβ01 _).2⟩
          (M (q.1, χ q.1 * q.2)) (mem_univ _)
        rw [regionBoundary_univ_eq_boundary] at h3
        exact (I.isInteriorPoint_iff_not_isBoundaryPoint _).2
          (h3 ((I.isInteriorPoint_iff_not_isBoundaryPoint _).1 ((hMi q.1 hs _ ht).2 h2)))
    · rw [show A q = g q.1 from if_neg h1]
      exact hint q.1 hq1
  · have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have hnear : Icc (0 : ℝ) (η / 6) ∈ 𝓝[Icc 0 1] (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show (0 : ℝ) < η / 6 by positivity))] with s hs hs'
      exact ⟨hs.1, le_of_lt hs'⟩
    have hAs : ∀ s ∈ Icc (0 : ℝ) (η / 6), A (s, t) = P ((1 - β t) * s, M (s, t)) := fun s hs => by
      rw [hAB (s, t) (by linarith [hs.2] : s < η)]
      simp only [hB, hχ1 s (by rw [abs_of_nonneg hs.1]; exact hs.2), one_mul, mul_comm s]
    have h1 : derivWithin (fun s => f (A (s, t))) (Icc 0 1) 0 =
        derivWithin (fun s => f (P ((1 - β t) * s, M (s, t)))) (Icc 0 1) 0 := by
      refine Filter.EventuallyEq.derivWithin_eq ?_ (by
        rw [hAs 0 ⟨le_rfl, by positivity⟩])
      filter_upwards [hnear] with s hs
      rw [hAs s hs]
    rw [h1]
    by_cases h2 : β t = 1
    · simpa only [h2, sub_self, zero_mul, hP.zero] using hMin t ht h2 f hf
    · have hMt : ContMDiffWithinAt 𝓘(ℝ, ℝ) I ∞ (fun s => M (s, t)) (Icc 0 1) 0 := by
        have h3 : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (fun s => M (s, t)) (Icc 0 η) :=
          hMs.comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn fun s hs => ⟨hs, ht⟩
        refine (h3 0 ⟨le_rfl, hη.le⟩).mono_of_mem_nhdsWithin (mem_of_superset hnear fun s hs => ?_)
        exact ⟨hs.1, by linarith [hs.2]⟩
      have hr : HasDerivWithinAt (fun s : ℝ => (1 - β t) * s) (1 - β t) (Icc 0 1) 0 := by
        simpa using (hasDerivWithinAt_id (0 : ℝ) (Icc 0 1)).const_mul (1 - β t)
      exact hP.derivWithin_curve_pos (mem_image_of_mem ζ ht) hf hMt (hM0 t ht)
        (fun _ _ => mem_univ _) hr (mul_zero _) (fun s hs => ⟨mul_nonneg (hβ01 t).1 hs.1,
          mul_le_one₀ (hβ01 t).2 hs.1 hs.2⟩)
        (lt_of_le_of_ne (hβ01 t).1 fun h => h2 (by linarith))

end FurtherNotions.ArcFraming
