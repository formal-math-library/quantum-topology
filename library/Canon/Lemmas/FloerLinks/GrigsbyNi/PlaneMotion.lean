/-
A smooth motion of points of the open disc is followed by a smooth isotopy of the plane.
-/
import Canon.Lemmas.Analysis.BoundedFlow
import Canon.Lemmas.Knot.TangleClosure.Interval
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth motions of points in the disc

The velocities of finitely many moving points, each spread over a small disc around its point,
form a field on time and plane whose flow carries the points along and fixes the outside of the
disc.

## Main results

* `FloerLinks.GrigsbyNi.exists_plane_isotopy`: the isotopy and its inverses.
-/

open Set Metric Topology Filter
open scoped ContDiff NNReal

noncomputable section

namespace FloerLinks

namespace GrigsbyNi

open Knot

variable {ι : Type*} [Fintype ι]

/-- The velocities of the moving points spread over the discs of radius `r` around them. -/
def spreadVelocity (c : ι → ℝ → ℂ) (r : ℝ) (q : ℝ × ℂ) : ℂ :=
  ∑ i, cutoff (r ^ 2 / 4) (r ^ 2) (‖q.2 - c i q.1‖ ^ 2) • deriv (c i) q.1

/-- Moving points of the open disc keep apart from one another and from the circle. -/
theorem exists_radius {e : ι → ℝ → ℂ} (he : ∀ i, Continuous (e i))
    (hball : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ‖e i u‖ < 1)
    (hinj : ∀ i j, ∀ u ∈ Icc (0 : ℝ) 1, e i u = e j u → i = j) :
    ∃ r : ℝ, 0 < r ∧ (∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ‖e i u‖ + r ≤ 1) ∧
      ∀ i j, i ≠ j → ∀ u ∈ Icc (0 : ℝ) 1, r ≤ ‖e i u - e j u‖ := by
  have h1 : ∀ i, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ‖e i u‖ + r ≤ 1 := fun i => by
    obtain ⟨δ, hδ, hδ'⟩ := isCompact_Icc.exists_forall_le' (f := fun u => 1 - ‖e i u‖)
      (continuous_const.sub (he i).norm).continuousOn (a := 0)
      fun u hu => sub_pos.2 (hball i u hu)
    filter_upwards [Ioc_mem_nhdsGT hδ] with r hr u hu
    linarith [hδ' u hu, hr.2]
  have h2 : ∀ i j, ∀ᶠ r in 𝓝[>] (0 : ℝ), i ≠ j → ∀ u ∈ Icc (0 : ℝ) 1, r ≤ ‖e i u - e j u‖ :=
    fun i j => by
    by_cases hij : i = j
    · exact Eventually.of_forall fun r h => absurd hij h
    obtain ⟨δ, hδ, hδ'⟩ := isCompact_Icc.exists_forall_le' (f := fun u => ‖e i u - e j u‖)
      ((he i).sub (he j)).norm.continuousOn (a := 0)
      fun u hu => norm_pos_iff.2 (sub_ne_zero.2 fun h => hij (hinj i j u hu h))
    filter_upwards [Ioc_mem_nhdsGT hδ] with r hr _ u hu
    linarith [hδ' u hu, hr.2]
  exact (eventually_mem_nhdsWithin.and
    ((eventually_all.2 h1).and (eventually_all.2 fun i => eventually_all.2 (h2 i)))).exists

/-- **Isotopy extension for points of the disc.**  A smooth motion of distinct points of the open
disc, run through the smooth transition, is followed by a smooth family of diffeomorphisms of the
plane that begins at the identity, keeps the open disc and fixes its outside. -/
theorem exists_plane_isotopy (e : ι → ℝ → ℂ) (he : ∀ i, ContDiff ℝ ∞ (e i))
    (hball : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ‖e i u‖ < 1)
    (hinj : ∀ i j, ∀ u ∈ Icc (0 : ℝ) 1, e i u = e j u → i = j) :
    ∃ g χ : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (fun p : ℝ × ℂ => g p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => χ p.1 p.2) ∧ (∀ u z, χ u (g u z) = z) ∧
      (∀ u z, g u (χ u z) = z) ∧ (∀ z, g 0 z = z) ∧
      (∀ u z, 1 ≤ ‖z‖ → g u z = z ∧ χ u z = z) ∧
      (∀ u z, ‖z‖ < 1 → ‖g u z‖ < 1 ∧ ‖χ u z‖ < 1) ∧
      ∀ u i, g u (e i 0) = e i (Real.smoothTransition u) := by
  set σ := Real.smoothTransition
  have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  obtain ⟨r, hr, hredge, hrsep⟩ := exists_radius (fun i => (he i).continuous) hball hinj
  have hab : r ^ 2 / 4 < r ^ 2 := by nlinarith
  set c : ι → ℝ → ℂ := fun i u => e i (σ u) with hc
  have hcs : ∀ i, ContDiff ℝ ∞ (c i) := fun i => (he i).comp Real.smoothTransition.contDiff
  set V : ℝ × ℂ → ℝ × ℂ := fun q => (0, spreadVelocity c r q) with hV
  have hsv : ContDiff ℝ ∞ (spreadVelocity c r) :=
    ContDiff.sum fun i _ => ((contDiff_cutoff _ _).comp ((contDiff_snd.sub
      ((hcs i).comp contDiff_fst)).norm_sq ℝ)).smul ((contDiff_infty_iff_deriv.1 (hcs i)).2.comp
        contDiff_fst)
  have hVs : ContDiff ℝ ∞ V := contDiff_const.prodMk hsv
  have hout : ∀ u z, 1 ≤ ‖z‖ → spreadVelocity c r (u, z) = 0 := fun u z hz => by
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 := norm_sub_norm_le z (c i u)
    have h2 := hredge i _ (hσ u)
    rw [cutoff_of_ge hab (by
      have : r ≤ ‖z - c i u‖ := by simp only [hc] at h1 ⊢; linarith
      nlinarith), zero_smul]
  have htime : ∀ u ∉ Icc (0 : ℝ) 1, ∀ i, deriv (c i) u = 0 := fun u hu i => by
    rw [mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with hu | hu
    · refine (EventuallyEq.deriv_eq (f := fun _ => e i 0) ?_).trans (deriv_const _ _)
      filter_upwards [eventually_lt_nhds hu] with v hv
      simp [hc, σ, Real.smoothTransition.zero_of_nonpos hv.le]
    · refine (EventuallyEq.deriv_eq (f := fun _ => e i 1) ?_).trans (deriv_const _ _)
      filter_upwards [eventually_gt_nhds hu] with v hv
      simp [hc, σ, Real.smoothTransition.one_of_one_le hv.le]
  have hVsupp : HasCompactSupport V := by
    refine HasCompactSupport.intro (K := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1)
      (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) 1)) fun q hq => ?_
    obtain ⟨u, z⟩ := q
    rw [mem_prod, not_and_or] at hq
    refine Prod.ext rfl ?_
    rcases hq with hq | hq
    · exact Finset.sum_eq_zero fun i _ => by simp [htime u hq i]
    · exact hout u z (le_of_lt (by simpa using hq))
  obtain ⟨L, hL⟩ := hVs.lipschitzWith_of_hasCompactSupport hVsupp (by simp)
  obtain ⟨C, hC⟩ := hVsupp.exists_bound_of_continuous hVs.continuous
  set W : ℝ × ℂ → ℝ × ℂ := fun q => V q + (1, 0) with hW
  have hWL : LipschitzWith L W := LipschitzWith.of_dist_le_mul fun p q => by
    simpa [hW, dist_eq_norm] using hL.dist_le_mul p q
  have hWC : ∀ q, ‖W q‖ ≤ (|C| + 1).toNNReal := fun q => by
    rw [Real.coe_toNNReal _ (by positivity)]
    have h1 := norm_add_le (V q) ((1 : ℝ), (0 : ℂ))
    have h2 : ‖((1 : ℝ), (0 : ℂ))‖ = 1 := by simp [Prod.norm_def]
    show ‖V q + (1, 0)‖ ≤ _
    linarith [hC q, le_abs_self C]
  obtain ⟨Θ, hΘs, hΘ0, hΘ, hΘadd⟩ :=
    SmoothFlow.exists_contDiff_flow_of_bounded (hVs.add contDiff_const) hWL hWC
  have hclock : ∀ t q, (Θ t q).1 = q.1 + t := fun t q => by
    have hd : ∀ s, HasDerivAt (fun s => (Θ s q).1 - s) 0 s := fun s => by
      have := ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt s (hΘ s q)).sub
        (hasDerivAt_id' s)
      simp only [hV, ContinuousLinearMap.coe_fst', Prod.mk_add_mk, zero_add, sub_self,
        Function.comp_def] at this
      exact this
    have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
    simp only [hΘ0, sub_zero] at this
    linarith
  have huniq : ∀ γ : ℝ → ℝ × ℂ, (∀ s, HasDerivAt γ (W (γ s)) s) → ∀ t, Θ t (γ 0) = γ t :=
    fun γ hγ t => congrFun (ODE_solution_unique_univ (v := fun _ => W) (s := fun _ => univ)
      (t₀ := 0) (K := L) (fun _ => hWL.lipschitzOnWith) (fun s => ⟨hΘ s _, mem_univ _⟩)
      (fun s => ⟨hγ s, mem_univ _⟩) (hΘ0 _)) t
  have hfixed : ∀ z, 1 ≤ ‖z‖ → ∀ t u, Θ t (u, z) = (u + t, z) := fun z hz t u => by
    have h := huniq (fun s => (u + s, z)) (fun s => by
      have hd := ((hasDerivAt_id' s).const_add u).prodMk (hasDerivAt_const s z)
      simpa [hW, hV, hout _ z hz] using hd) t
    simpa using h
  set g : ℝ → ℂ → ℂ := fun u z => (Θ u (0, z)).2 with hg
  set χ : ℝ → ℂ → ℂ := fun u z => (Θ (-u) (u, z)).2 with hχ
  have hgΘ : ∀ u z, Θ u (0, z) = (u, g u z) := fun u z =>
    Prod.ext ((hclock _ _).trans (zero_add u)) rfl
  have hχΘ : ∀ u z, Θ (-u) (u, z) = (0, χ u z) := fun u z =>
    Prod.ext ((hclock _ _).trans (add_neg_cancel u)) rfl
  have hχg : ∀ u z, χ u (g u z) = z := fun u z => by
    rw [hχ]
    simp only
    rw [← hgΘ, ← hΘadd, neg_add_cancel, hΘ0]
  have hgχ : ∀ u z, g u (χ u z) = z := fun u z => by
    rw [hg]
    simp only
    rw [← hχΘ, ← hΘadd, add_neg_cancel, hΘ0]
  have hfix : ∀ u z, 1 ≤ ‖z‖ → g u z = z ∧ χ u z = z := fun u z hz => by
    simp [hg, hχ, hfixed z hz]
  refine ⟨g, χ, contDiff_snd.comp (hΘs.comp (contDiff_fst.prodMk
      (contDiff_const.prodMk contDiff_snd))),
    contDiff_snd.comp (hΘs.comp (contDiff_fst.neg.prodMk (contDiff_fst.prodMk contDiff_snd))),
    hχg, hgχ, fun z => by simp [hg, hΘ0], hfix, fun u z hz => ⟨?_, ?_⟩, fun u i => ?_⟩
  · by_contra hc'
    have h1 := (hfix u _ (not_lt.1 hc')).2
    rw [hχg] at h1
    exact hc' (h1 ▸ hz)
  · by_contra hc'
    have h1 := (hfix u _ (not_lt.1 hc')).1
    rw [hgχ] at h1
    exact hc' (h1 ▸ hz)
  · have hsol := huniq (fun s => (s, c i s)) (fun s => by
      have hd := (hasDerivAt_id' s).prodMk ((hcs i).differentiable (by simp) s).hasDerivAt
      have hsum : spreadVelocity c r (s, c i s) = deriv (c i) s := by
        rw [spreadVelocity, Finset.sum_eq_single i (fun j _ hji => ?_)
          (fun h => absurd (Finset.mem_univ i) h)]
        · rw [sub_self, norm_zero, cutoff_of_le hab (by simp; positivity), one_smul]
        · rw [cutoff_of_ge hab, zero_smul]
          have := hrsep i j (Ne.symm hji) _ (hσ s)
          simp only [hc]
          nlinarith
      simpa [hW, hV, hsum] using hd) u
    simp only [hc, σ, Real.smoothTransition.zero] at hsol
    simp [hg, σ, hsol]

end GrigsbyNi

end FloerLinks
