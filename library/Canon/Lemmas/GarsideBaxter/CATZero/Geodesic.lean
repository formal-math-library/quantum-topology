import Canon.Lemmas.GarsideBaxter.CATZero.Family

/-!
# Geodesics in a proper space

In a proper metric space in which any two points are joined by a geodesic, a unique geodesic from
a point depends continuously on its other end. So near a time at which the geodesics from `p` to
a geodesic are unique and stay among points with small balls satisfying the midpoint inequality,
the squared distance to `p` satisfies the midpoint inequality along that geodesic.

* `GarsideBaxter.CATZero.continuousWithinAt_of_geodesic_unique`: continuity in the end.
* `GarsideBaxter.CATZero.exists_local_midpoint`: the midpoint inequality near such a time.
-/

open Set EMetric Metric Filter Topology

namespace GarsideBaxter.CATZero

variable {X : Type*} [MetricSpace X]

variable [ProperSpace X] (hgeo : ∀ x y : X, ∃ (γ : ℝ → X) (L : ℝ), IsGeodesic γ L x y)
include hgeo

/-- **A unique geodesic depends continuously on its end.** The point dividing a geodesic from `p`
to `q t` in a fixed proportion is continuous at a time at which that geodesic is unique. -/
theorem continuousWithinAt_of_geodesic_unique {T : Type*} [TopologicalSpace T] {S : Set T}
    {t₀ : T} {q : T → X} (hq : ContinuousWithinAt q S t₀) (ht₀ : t₀ ∈ S) {p : X} {l : ℝ}
    {z : T → X} (hpz : ∀ t ∈ S, dist p (z t) = l * dist p (q t))
    (hzq : ∀ t ∈ S, dist (z t) (q t) = (1 - l) * dist p (q t))
    (huniq : ∀ (g g' : ℝ → X) (L L' : ℝ), IsGeodesic g L p (q t₀) → IsGeodesic g' L' p (q t₀) →
      EqOn g g' (Icc 0 L)) :
    ContinuousWithinAt z S t₀ := by
  set d := dist p (q t₀)
  have hd : Tendsto (fun t => dist p (q t)) (𝓝[S] t₀) (𝓝 d) := tendsto_const_nhds.dist hq
  have hqq : Tendsto (fun t => dist (q t) (q t₀)) (𝓝[S] t₀) (𝓝 0) := by
    simpa using hq.dist (tendsto_const_nhds (x := q t₀))
  have hS : ∀ᶠ t in 𝓝[S] t₀, t ∈ S := self_mem_nhdsWithin
  have lim1 : Tendsto (fun t => dist p (z t)) (𝓝[S] t₀) (𝓝 (l * d)) :=
    (hd.const_mul l).congr' (hS.mono fun t ht => (hpz t ht).symm)
  have lim2 : Tendsto (fun t => dist (z t) (q t₀)) (𝓝[S] t₀) (𝓝 ((1 - l) * d)) := by
    have h1 : Tendsto (fun t => dist (z t) (q t) - dist (q t) (q t₀)) (𝓝[S] t₀)
        (𝓝 ((1 - l) * d)) := by
      simpa using ((hd.const_mul (1 - l)).congr'
        (hS.mono fun t ht => (hzq t ht).symm)).sub hqq
    have h2 : Tendsto (fun t => dist (z t) (q t) + dist (q t) (q t₀)) (𝓝[S] t₀)
        (𝓝 ((1 - l) * d)) := by
      simpa using ((hd.const_mul (1 - l)).congr'
        (hS.mono fun t ht => (hzq t ht).symm)).add hqq
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun t => ?_)
      fun t => dist_triangle _ _ _
    rw [sub_le_iff_le_add, dist_comm (q t)]
    exact dist_triangle _ _ _
  have hball : ∀ᶠ t in 𝓝[S] t₀, z t ∈ Metric.closedBall p (l * d + 1) :=
    (lim1.eventually (eventually_le_nhds (lt_add_one (l * d)))).mono fun t ht => by
      rwa [Metric.mem_closedBall']
  refine (isCompact_closedBall p (l * d + 1)).tendsto_nhds_of_unique_mapClusterPt hball
    fun w _ hw => ?_
  have e1 : dist p w = l * d := by
    have h := hw.continuousAt_comp (f := fun x => dist p x)
      (continuous_const.dist continuous_id).continuousAt
    exact eq_of_nhds_neBot (h.neBot.mono (inf_le_inf le_rfl lim1))
  have e2 : dist w (q t₀) = (1 - l) * d := by
    have h := hw.continuousAt_comp (f := fun x => dist x (q t₀))
      (continuous_id.dist continuous_const).continuousAt
    exact eq_of_nhds_neBot (h.neBot.mono (inf_le_inf le_rfl lim2))
  obtain ⟨g₁, L₁, h₁⟩ := hgeo p w
  obtain ⟨g₂, L₂, h₂⟩ := hgeo w (q t₀)
  obtain ⟨k₁, M₁, k₁h⟩ := hgeo p (z t₀)
  obtain ⟨k₂, M₂, k₂h⟩ := hgeo (z t₀) (q t₀)
  have hsum : L₁ + L₂ = d ∧ M₁ + M₂ = d ∧ L₁ = M₁ := by
    rw [length_eq_dist h₁, length_eq_dist h₂, length_eq_dist k₁h, length_eq_dist k₂h, e1, e2,
      hpz t₀ ht₀, hzq t₀ ht₀]
    refine ⟨?_, ?_, rfl⟩ <;> ring
  have c₁ := isGeodesic_concat h₁ h₂ hsum.1.le
  have c₂ := isGeodesic_concat k₁h k₂h hsum.2.1.le
  have := huniq _ _ _ _ c₁ c₂ ⟨h₁.1, le_add_of_nonneg_right h₂.1⟩
  rw [concat_of_le le_rfl, hsum.2.2, concat_of_le le_rfl, k₁h.2.2.1, ← hsum.2.2, h₁.2.2.1]
    at this
  exact this

/-- **The midpoint inequality near a time with unique geodesics.** The geodesics from `p` to
`γ t`, for `t` near `c`, are unique and stay in a set `U` whose points have small balls with the
midpoint inequality. Then the squared distance to `p` satisfies the inequality near `c`. -/
theorem exists_local_midpoint {U : Set X} (hU : ∀ x ∈ U, ∃ ρ > 0, IsCNBall x ρ) {p x y : X}
    {γ : ℝ → X} {L : ℝ} (hγ : IsGeodesic γ L x y) {c : ℝ} (hc : c ∈ Ioo 0 L) {η : ℝ} (hη : 0 < η)
    (huniq : ∀ t ∈ Icc 0 L, |t - c| < η → ∀ (g g' : ℝ → X) (L₁ L₂ : ℝ),
      IsGeodesic g L₁ p (γ t) → IsGeodesic g' L₂ p (γ t) → EqOn g g' (Icc 0 L₁))
    (hmem : ∀ t ∈ Icc 0 L, |t - c| < η → ∀ (g : ℝ → X) (L' : ℝ),
      IsGeodesic g L' p (γ t) → ∀ s ∈ Icc 0 L', g s ∈ U) :
    ∃ δ > 0, ∀ h ∈ Ioc (0 : ℝ) δ, h ≤ c → c + h ≤ L →
      dist p (γ c) ^ 2 + h ^ 2 ≤ (dist p (γ (c - h)) ^ 2 + dist p (γ (c + h)) ^ 2) / 2 := by
  set a := max 0 (c - η / 2)
  set b := min L (c + η / 2)
  have hac : a < c := max_lt hc.1 (by linarith)
  have hcb : c < b := lt_min hc.2 (by linarith)
  have hsub : ∀ t ∈ Icc a b, t ∈ Icc 0 L ∧ |t - c| < η := fun t ht => by
    obtain ⟨h1, h2⟩ := max_le_iff.1 ht.1
    obtain ⟨h3, h4⟩ := le_min_iff.1 ht.2
    exact ⟨⟨h1, h3⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  choose g Lg hg using fun t => hgeo p (γ t)
  have hlen : ∀ t, Lg t = dist p (γ t) := fun t => length_eq_dist (hg t)
  have hin : ∀ t, ∀ l ∈ Icc (0 : ℝ) 1, l * Lg t ∈ Icc 0 (Lg t) := fun t l hl =>
    ⟨mul_nonneg hl.1 (hg t).1, mul_le_of_le_one_left (hg t).1 hl.2⟩
  set σ : ℝ → ℝ → X := fun t l => g t (l * Lg t) with hσ
  have hone : ∀ t, σ t 1 = γ t := fun t => by simp only [hσ, one_mul, (hg t).2.2.1]
  have hzero : ∀ t, σ t 0 = p := fun t => by simp only [hσ, zero_mul, (hg t).2.1]
  have hdist : ∀ t, ∀ l ∈ Icc (0 : ℝ) 1, ∀ l' ∈ Icc (0 : ℝ) 1,
      dist (σ t l) (σ t l') = |l - l'| * dist p (γ t) := fun t l hl l' hl' => by
    rw [hσ, dist_geodesic (hg t) (hin t l hl) (hin t l' hl'), ← sub_mul, abs_mul,
      abs_of_nonneg (hg t).1, hlen]
  have hqc : ContinuousOn γ (Icc a b) :=
    (continuousOn_geodesic hγ).mono fun t ht => (hsub t ht).1
  have hfam : IsGeodesicFamily U p σ a b := by
    refine ⟨?_, fun t ht l hl => ?_, fun t _ => hzero t, fun t _ l hl l' hl' => ?_⟩
    · rintro ⟨t₀, l₀⟩ ⟨ht₀, hl₀⟩
      have hfix : ContinuousWithinAt (fun t => σ t l₀) (Icc a b) t₀ := by
        refine continuousWithinAt_of_geodesic_unique hgeo (hqc t₀ ht₀) ht₀ (l := l₀) (p := p)
          (fun t _ => ?_) (fun t _ => ?_) (huniq t₀ (hsub t₀ ht₀).1 (hsub t₀ ht₀).2)
        · rw [← hzero t, hdist t 0 (left_mem_Icc.2 zero_le_one) l₀ hl₀, zero_sub, abs_neg,
            abs_of_nonneg hl₀.1, hzero]
        · rw [← hone t, hdist t l₀ hl₀ 1 (right_mem_Icc.2 zero_le_one), abs_sub_comm,
            abs_of_nonneg (sub_nonneg.2 hl₀.2), hone]
      rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
      have hfst : Tendsto Prod.fst (𝓝[Icc a b ×ˢ Icc (0 : ℝ) 1] (t₀, l₀)) (𝓝[Icc a b] t₀) := by
        rw [nhdsWithin_prod_eq]
        exact tendsto_fst
      have hsnd : Tendsto Prod.snd (𝓝[Icc a b ×ˢ Icc (0 : ℝ) 1] (t₀, l₀)) (𝓝 l₀) :=
        (continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds
      have hlim := ((hsnd.sub_const l₀).abs.mul
        ((tendsto_const_nhds (x := p)).dist ((hqc t₀ ht₀).tendsto.comp hfst))).add
        ((hfix.tendsto.comp hfst).dist (tendsto_const_nhds (x := σ t₀ l₀)))
      simp only [sub_self, abs_zero, zero_mul, dist_self, add_zero, Function.comp_apply] at hlim
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with k hk
      exact (dist_triangle _ (σ k.1 l₀) _).trans
        (add_le_add (hdist k.1 k.2 hk.2 l₀ hl₀).le le_rfl)
    · exact hmem t (hsub t ht).1 (hsub t ht).2 _ _ (hg t) _ (hin t l hl)
    · rw [hone, hdist t l hl l' hl']
  have hspeed : HasLocalSpeed (fun t => σ t 1) a b 1 := fun t _ => ⟨1, one_pos,
    fun u hu v hv _ _ => by
      simp only [hone]
      rw [one_mul, dist_geodesic hγ (hsub u hu).1 (hsub v hv).1]⟩
  have hconv := hfam.convexOn_sq_dist_sub hU hspeed
  simp only [hone, one_pow, one_mul] at hconv
  refine ⟨min (c - a) (b - c), lt_min (sub_pos.2 hac) (sub_pos.2 hcb), fun h hh _ _ => ?_⟩
  obtain ⟨h1, h2⟩ := le_min_iff.1 hh.2
  have hm : c - h ∈ Icc a b := ⟨by linarith, by linarith [hh.1]⟩
  have hp : c + h ∈ Icc a b := ⟨by linarith [hh.1], by linarith⟩
  have h' : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have := hconv.2 hm hp h' h' (by norm_num)
  simp only [smul_eq_mul] at this
  rw [show 1 / 2 * (c - h) + 1 / 2 * (c + h) = c by ring] at this
  linear_combination this

end GarsideBaxter.CATZero
