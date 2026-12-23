/-
A smooth family of motions of points of the disc is followed by a smooth family of isotopies of the
plane.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.PlaneMotion

/-!
# Families of motions of points in the disc

The isotopy of the plane that follows finitely many moving points can be chosen smoothly in a
parameter, and it is constant wherever the points rest.

## Main results

* `FurtherTheory.TangleClosure.exists_plane_isotopy_family`: the isotopies and their inverses.
-/

open Set Metric Topology Filter
open scoped ContDiff NNReal

noncomputable section

namespace FurtherTheory

namespace TangleClosure

open Knot

variable {ι : Type*} [Fintype ι]

/-- Moving points of the open disc, with a parameter, keep apart from one another and from the
circle. -/
theorem exists_radius_family {e : ι → ℝ × ℝ → ℂ} (he : ∀ i, Continuous (e i))
    (hball : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖e i p‖ < 1)
    (hinj : ∀ i j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, e i p = e j p → i = j) :
    ∃ r : ℝ, 0 < r ∧ (∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖e i p‖ + r ≤ 1) ∧
      ∀ i j, i ≠ j → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, r ≤ ‖e i p - e j p‖ := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have h1 : ∀ i, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖e i p‖ + r ≤ 1 :=
    fun i => by
    obtain ⟨δ, hδ, hδ'⟩ := hK.exists_forall_le' (f := fun p => 1 - ‖e i p‖)
      (continuous_const.sub (he i).norm).continuousOn (a := 0)
      fun p hp => sub_pos.2 (hball i p hp)
    filter_upwards [Ioc_mem_nhdsGT hδ] with r hr p hp
    linarith [hδ' p hp, hr.2]
  have h2 : ∀ i j, ∀ᶠ r in 𝓝[>] (0 : ℝ), i ≠ j →
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, r ≤ ‖e i p - e j p‖ := fun i j => by
    by_cases hij : i = j
    · exact Eventually.of_forall fun r h => absurd hij h
    obtain ⟨δ, hδ, hδ'⟩ := hK.exists_forall_le' (f := fun p => ‖e i p - e j p‖)
      ((he i).sub (he j)).norm.continuousOn (a := 0)
      fun p hp => norm_pos_iff.2 (sub_ne_zero.2 fun h => hij (hinj i j p hp h))
    filter_upwards [Ioc_mem_nhdsGT hδ] with r hr _ p hp
    linarith [hδ' p hp, hr.2]
  exact (eventually_mem_nhdsWithin.and
    ((eventually_all.2 h1).and (eventually_all.2 fun i => eventually_all.2 (h2 i)))).exists

/-- The velocities of the moving points spread over the discs of radius `r` around them; the
first coordinate is the parameter. -/
def spreadField (c c' : ι → ℝ × ℝ → ℂ) (r : ℝ) (q : (ℝ × ℝ) × ℂ) : ℂ :=
  cutoff 1 2 (q.1.1 ^ 2) • ∑ i, cutoff (r ^ 2 / 4) (r ^ 2) (‖q.2 - c i q.1‖ ^ 2) • c' i q.1

/-- **Isotopy extension for points of the disc, with a parameter.**  A smooth family of motions of
distinct points of the open disc, run through the smooth transition, is followed by a smooth family
of isotopies of the plane that begin at the identity, keep the open disc and fix its outside.  An
isotopy of the family is constant if its points rest. -/
theorem exists_plane_isotopy_family (e : ι → ℝ × ℝ → ℂ) (he : ∀ i, ContDiff ℝ ∞ (e i))
    (hball : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖e i p‖ < 1)
    (hinj : ∀ i j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, e i p = e j p → i = j) :
    ∃ g χ : ℝ × ℝ → ℂ → ℂ, ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℂ => g p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℂ => χ p.1 p.2) ∧ (∀ p z, χ p (g p z) = z) ∧
      (∀ p z, g p (χ p z) = z) ∧ (∀ v z, g (v, 0) z = z) ∧
      (∀ p z, 1 ≤ ‖z‖ → g p z = z ∧ χ p z = z) ∧
      (∀ p z, ‖z‖ < 1 → ‖g p z‖ < 1 ∧ ‖χ p z‖ < 1) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ u i, g (v, u) (e i (Real.smoothTransition v, 0)) =
        e i (Real.smoothTransition v, Real.smoothTransition u)) ∧
      ∀ v, (∀ i u, e i (Real.smoothTransition v, u) = e i (Real.smoothTransition v, 0)) →
        ∀ u z, g (v, u) z = z := by
  set σ := Real.smoothTransition
  have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hσσ : ∀ p : ℝ × ℝ, (σ p.1, σ p.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun p =>
    ⟨hσ p.1, hσ p.2⟩
  obtain ⟨r, hr, hredge, hrsep⟩ := exists_radius_family (fun i => (he i).continuous) hball hinj
  have hab : r ^ 2 / 4 < r ^ 2 := by nlinarith
  set c : ι → ℝ × ℝ → ℂ := fun i p => e i (σ p.1, σ p.2) with hc
  have hcs : ∀ i, ContDiff ℝ ∞ (c i) := fun i => (he i).comp
    ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      (Real.smoothTransition.contDiff.comp contDiff_snd))
  set c' : ι → ℝ × ℝ → ℂ := fun i p => fderiv ℝ (c i) p (0, 1) with hc'
  have hcs' : ∀ i, ContDiff ℝ ∞ (c' i) := fun i =>
    ((hcs i).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hder : ∀ i v u, HasDerivAt (fun u => c i (v, u)) (c' i (v, u)) u := fun i v u => by
    have h1 : HasDerivAt (fun u : ℝ => (v, u)) ((0 : ℝ), (1 : ℝ)) u :=
      (hasDerivAt_const u v).prodMk (hasDerivAt_id' u)
    exact ((hcs i).differentiable (by simp) (v, u)).hasFDerivAt.comp_hasDerivAt u h1
  set V : (ℝ × ℝ) × ℂ → (ℝ × ℝ) × ℂ := fun q => (0, spreadField c c' r q) with hV
  have hsv : ContDiff ℝ ∞ (spreadField c c' r) :=
    ((contDiff_cutoff _ _).comp ((contDiff_fst.comp contDiff_fst).pow 2)).smul
      (ContDiff.sum fun i _ => ((contDiff_cutoff _ _).comp ((contDiff_snd.sub
        ((hcs i).comp contDiff_fst)).norm_sq ℝ)).smul ((hcs' i).comp contDiff_fst))
  have hVs : ContDiff ℝ ∞ V := contDiff_const.prodMk hsv
  have hout : ∀ p z, 1 ≤ ‖z‖ → spreadField c c' r (p, z) = 0 := fun p z hz => by
    refine (congrArg _ (Finset.sum_eq_zero fun i _ => ?_)).trans (smul_zero _)
    have h1 := norm_sub_norm_le z (c i p)
    have h2 := hredge i _ (hσσ p)
    rw [cutoff_of_ge hab (by
      have : r ≤ ‖z - c i p‖ := by simp only [hc] at h1 ⊢; linarith
      nlinarith), zero_smul]
  have htime : ∀ v, ∀ u ∉ Icc (0 : ℝ) 1, ∀ i, c' i (v, u) = 0 := fun v u hu i => by
    rw [mem_Icc, not_and_or, not_le, not_le] at hu
    refine (hder i v u).unique ?_
    rcases hu with hu | hu
    · refine (hasDerivAt_const u (e i (σ v, 0))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds hu] with w hw
      simp [hc, σ, Real.smoothTransition.zero_of_nonpos hw.le]
    · refine (hasDerivAt_const u (e i (σ v, 1))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hu] with w hw
      simp [hc, σ, Real.smoothTransition.one_of_one_le hw.le]
  have hVsupp : HasCompactSupport V := by
    refine HasCompactSupport.intro
      (K := (Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1) ×ˢ closedBall (0 : ℂ) 1)
      ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall (0 : ℂ) 1)) fun q hq => ?_
    obtain ⟨⟨v, u⟩, z⟩ := q
    rw [mem_prod, not_and_or, mem_prod, not_and_or] at hq
    refine Prod.ext rfl ?_
    rcases hq with (hq | hq) | hq
    · have hv : (2 : ℝ) ≤ v ^ 2 := by
        by_contra h
        exact hq ⟨by nlinarith, by nlinarith⟩
      simp [hV, spreadField, cutoff_of_ge (one_lt_two (α := ℝ)) hv]
    · exact (congrArg _ (Finset.sum_eq_zero fun i _ => by simp [htime v u hq i])).trans
        (smul_zero _)
    · exact hout (v, u) z (le_of_lt (by simpa using hq))
  obtain ⟨L, hL⟩ := hVs.lipschitzWith_of_hasCompactSupport hVsupp (by simp)
  obtain ⟨C, hC⟩ := hVsupp.exists_bound_of_continuous hVs.continuous
  set W : (ℝ × ℝ) × ℂ → (ℝ × ℝ) × ℂ := fun q => V q + ((0, 1), 0) with hW
  have hWL : LipschitzWith L W := LipschitzWith.of_dist_le_mul fun p q => by
    simpa [hW, dist_eq_norm] using hL.dist_le_mul p q
  have hWC : ∀ q, ‖W q‖ ≤ (|C| + 1).toNNReal := fun q => by
    rw [Real.coe_toNNReal _ (by positivity)]
    have h1 := norm_add_le (V q) (((0 : ℝ), (1 : ℝ)), (0 : ℂ))
    have h2 : ‖(((0 : ℝ), (1 : ℝ)), (0 : ℂ))‖ = 1 := by simp [Prod.norm_def]
    show ‖V q + ((0, 1), 0)‖ ≤ _
    linarith [hC q, le_abs_self C]
  obtain ⟨Θ, hΘs, hΘ0, hΘ, hΘadd⟩ :=
    SmoothFlow.exists_contDiff_flow_of_bounded (hVs.add contDiff_const) hWL hWC
  have huniq : ∀ γ : ℝ → (ℝ × ℝ) × ℂ, (∀ s, HasDerivAt γ (W (γ s)) s) → ∀ t, Θ t (γ 0) = γ t :=
    fun γ hγ t => congrFun (ODE_solution_unique_univ (v := fun _ => W) (s := fun _ => univ)
      (t₀ := 0) (K := L) (fun _ => hWL.lipschitzOnWith) (fun s => ⟨hΘ s _, mem_univ _⟩)
      (fun s => ⟨hγ s, mem_univ _⟩) (hΘ0 _)) t
  have hclock : ∀ t q, (Θ t q).1 = (q.1.1, q.1.2 + t) := fun t q => by
    have hd : ∀ s, HasDerivAt (fun s => (Θ s q).1 - (0, s)) 0 s := fun s => by
      have := ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℂ).hasFDerivAt.comp_hasDerivAt s (hΘ s q)).sub
        ((hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id' s))
      simp only [hV, ContinuousLinearMap.coe_fst', Prod.mk_add_mk, zero_add, sub_self,
        Function.comp_def] at this
      exact this
    have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
    simp only [hΘ0] at this
    rw [sub_eq_iff_eq_add] at this
    rw [this]
    ext <;> simp
  have hfixed : ∀ z v, (∀ u, spreadField c c' r ((v, u), z) = 0) →
      ∀ t u, Θ t ((v, u), z) = ((v, u + t), z) := fun z v hz t u => by
    have h := huniq (fun s => ((v, u + s), z)) (fun s => by
      have hd := ((hasDerivAt_const s v).prodMk ((hasDerivAt_id' s).const_add u)).prodMk
        (hasDerivAt_const s z)
      simpa [hW, hV, hz] using hd) t
    simpa using h
  set g : ℝ × ℝ → ℂ → ℂ := fun p z => (Θ p.2 ((p.1, 0), z)).2 with hg
  set χ : ℝ × ℝ → ℂ → ℂ := fun p z => (Θ (-p.2) (p, z)).2 with hχ
  have hgΘ : ∀ p z, Θ p.2 ((p.1, 0), z) = (p, g p z) := fun p z =>
    Prod.ext ((hclock _ _).trans (Prod.ext rfl (zero_add p.2))) rfl
  have hχΘ : ∀ p z, Θ (-p.2) (p, z) = ((p.1, 0), χ p z) := fun p z =>
    Prod.ext ((hclock _ _).trans (Prod.ext rfl (add_neg_cancel p.2))) rfl
  have hχg : ∀ p z, χ p (g p z) = z := fun p z => by
    rw [hχ]
    simp only
    rw [← hgΘ, ← hΘadd, neg_add_cancel, hΘ0]
  have hgχ : ∀ p z, g p (χ p z) = z := fun p z => by
    rw [hg]
    simp only
    rw [← hχΘ, ← hΘadd, add_neg_cancel, hΘ0]
  have hfix : ∀ p z, 1 ≤ ‖z‖ → g p z = z ∧ χ p z = z := fun p z hz => by
    have h := hfixed z p.1 fun u => hout _ z hz
    exact ⟨by simp [hg, h], by simpa [hχ] using congrArg Prod.snd (h (-p.2) p.2)⟩
  refine ⟨g, χ, contDiff_snd.comp (hΘs.comp ((contDiff_snd.comp contDiff_fst).prodMk
      (((contDiff_fst.comp contDiff_fst).prodMk contDiff_const).prodMk contDiff_snd))),
    contDiff_snd.comp (hΘs.comp ((contDiff_snd.comp contDiff_fst).neg.prodMk
      (contDiff_fst.prodMk contDiff_snd))),
    hχg, hgχ, fun v z => by simp [hg, hΘ0], hfix, fun p z hz => ⟨?_, ?_⟩, fun v hv u i => ?_,
    fun v hv u z => ?_⟩
  · by_contra hc'
    have h1 := (hfix p _ (not_lt.1 hc')).2
    rw [hχg] at h1
    exact hc' (h1 ▸ hz)
  · by_contra hc'
    have h1 := (hfix p _ (not_lt.1 hc')).1
    rw [hgχ] at h1
    exact hc' (h1 ▸ hz)
  · have hsol := huniq (fun s => ((v, s), c i (v, s))) (fun s => by
      have hd := ((hasDerivAt_const s v).prodMk (hasDerivAt_id' s)).prodMk (hder i v s)
      have hsum : spreadField c c' r ((v, s), c i (v, s)) = c' i (v, s) := by
        rw [spreadField, cutoff_of_le (one_lt_two (α := ℝ)) (by
          show v ^ 2 ≤ 1
          nlinarith [hv.1, hv.2]), one_smul, Finset.sum_eq_single i (fun j _ hji => ?_)
          (fun h => absurd (Finset.mem_univ i) h)]
        · rw [sub_self, norm_zero, cutoff_of_le hab (by simp; positivity), one_smul]
        · rw [cutoff_of_ge hab, zero_smul]
          have := hrsep i j (Ne.symm hji) _ (hσσ (v, s))
          simp only [hc]
          nlinarith
      simpa [hW, hV, hsum] using hd) u
    simp only [hc, σ, Real.smoothTransition.zero] at hsol
    simp [hg, σ, hsol]
  · have hrest : ∀ i u, c' i (v, u) = 0 := fun i u => (hder i v u).unique <| by
      rw [show (fun u => c i (v, u)) = fun _ => e i (σ v, 0) from funext fun u => hv i _]
      exact hasDerivAt_const u _
    have h := hfixed z v fun u => (congrArg _ (Finset.sum_eq_zero fun i _ => by
      simp [hrest])).trans (smul_zero _)
    simp [hg, h]

end TangleClosure

end FurtherTheory
