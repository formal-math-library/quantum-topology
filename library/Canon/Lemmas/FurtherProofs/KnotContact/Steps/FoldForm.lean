/-
The normal form of a simple fold of a family of functions of two variables.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.FoldCoordinates

/-!
# The normal form of a simple fold

Near a simple fold a family of functions of two variables is, in coordinates that depend smoothly on
half the distance `a` of the two critical points, the sum of `± s² / 2` and of a function of `x`
alone, whose derivative has the zeros `±a`.

## Main results

* `KnotContact.IsFoldPoint.exists_form`: this statement.
-/

open Set Metric Filter
open scoped ContDiff Topology

noncomputable section

namespace KnotContact

/-- **The normal form of a simple fold.**  The critical points are there on one side of the time
`t₀`, at the times `τ a`. -/
theorem IsFoldPoint.exists_form {G : ℝ → ℝ × ℝ → ℝ} {t₀ : ℝ} {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O)
    (h0 : (t₀, 0, 0) ∈ O) (hG : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ × ℝ => G x.1 x.2) O)
    (h : IsFoldPoint G t₀ 0) {ϱ r₀ : ℝ} (hϱ : 0 < ϱ) (hr₀ : 0 < r₀) :
    ∃ (σ ε r δ : ℝ) (τ : ℝ → ℝ) (Ψ : ℝ × ℝ × ℝ → ℝ × ℝ) (R : ℝ × ℝ → ℝ) (k : ℝ → ℝ → ℝ),
      |σ| = 1 ∧ |ε| = 1 ∧ 0 < r ∧ r < r₀ ∧ r < ϱ ∧ 0 < δ ∧ δ < r ∧
      ContDiffOn ℝ ∞ τ (Ioo (-δ) δ) ∧ τ 0 = t₀ ∧ StrictMonoOn (fun a => σ * τ a) (Ico 0 δ) ∧
      ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ ball 0 r) ∧ Ψ 0 = 0 ∧
      (∀ a ∈ Ioo (-δ) δ, InjOn (fun y => Ψ (a, y)) (ball 0 r) ∧
        ball 0 δ ⊆ (fun y => Ψ (a, y)) '' ball 0 r ∧ ∀ y ∈ ball 0 r, (τ a, Ψ (a, y)) ∈ O ∧
          Function.Injective (fderiv ℝ (fun y => Ψ (a, y)) y) ∧
            G (τ a) (Ψ (a, y)) = k a y.1 + ε * y.2 ^ 2 / 2) ∧
      ContDiffOn ℝ ∞ R (Ioo (-δ) δ ×ˢ Ioo (-r) r) ∧
      (∀ a ∈ Ioo (-δ) δ, ∀ x ∈ Ioo (-r) r, 0 < R (a, x) ∧
        HasDerivAt (k a) (R (a, x) * arcHeight ϱ a x) x) ∧
      ∀ t, 0 < σ * (t₀ - t) → σ * (t₀ - t) < δ → ∀ u ∈ ball 0 δ, fderiv ℝ (G t) u ≠ 0 := by
  obtain ⟨ε, ν, ρ, K, e, hε, hν, hν0, hν1, hρ, h0e, he0, hes, het, he⟩ :=
    h.exists_coordinates hO h0 hG
  -- the sign of the derivative of `ν`
  obtain ⟨σ, r₁, hσ, hr₁, hmono⟩ : ∃ σ r₁ : ℝ, |σ| = 1 ∧ 0 < r₁ ∧
      ∀ t ∈ ball t₀ r₁, ∀ t' ∈ ball t₀ r₁, σ * t < σ * t' ↔ ν t < ν t' := by
    have hc : Continuous (deriv ν) := hν.continuous_deriv (by simp)
    rcases lt_or_gt_of_ne hν1 with h | h
    · obtain ⟨r₁, hr₁, hd⟩ :=
        eventually_nhds_iff_ball.1 (hc.continuousAt.eventually (gt_mem_nhds h))
      have hm := strictAntiOn_of_deriv_neg (convex_ball t₀ r₁) hν.continuous.continuousOn
        fun x hx => hd x (interior_subset hx)
      exact ⟨-1, r₁, by simp, hr₁, fun t ht t' ht' => by simp [hm.lt_iff_gt ht ht']⟩
    · obtain ⟨r₁, hr₁, hd⟩ :=
        eventually_nhds_iff_ball.1 (hc.continuousAt.eventually (lt_mem_nhds h))
      have hm := strictMonoOn_of_deriv_pos (convex_ball t₀ r₁) hν.continuous.continuousOn
        fun x hx => hd x (interior_subset hx)
      exact ⟨1, r₁, by simp, hr₁, fun t ht t' ht' => by simp [hm.lt_iff_lt ht ht']⟩
  -- the times
  obtain ⟨τ, ε₁, _, hε₁, _, _, hτ, hτ0, hτz⟩ := ParametricMorse.exists_contDiff_implicit
    (Φ := fun q : ℝ × ℝ => ν q.2 - q.1 ^ 2) (by fun_prop) (p₀ := 0) (y₀ := t₀) (by simp [hν0])
    (by simpa using hν1) one_pos
  obtain ⟨r₂, hr₂, hball⟩ := Metric.isOpen_iff.1 e.open_source _ h0e
  obtain ⟨r, hr, hr1, hr2, hr3, hr4⟩ : ∃ r, 0 < r ∧ r < r₁ ∧ r < r₂ ∧ r < r₀ ∧ r < ϱ := by
    obtain ⟨r, h1, h2⟩ := exists_between (lt_min (lt_min hr₁ hr₂) (lt_min hr₀ hϱ))
    simp only [lt_min_iff] at h2
    exact ⟨r, h1, h2.1.1, h2.1.2, h2.2.1, h2.2.2⟩
  have hprod : ∀ {s : ℝ} {t : ℝ} {y : ℝ × ℝ}, (t, y) ∈ ball (t₀, (0 : ℝ × ℝ)) s ↔
      t ∈ ball t₀ s ∧ y ∈ ball 0 s := by
    intro s t y
    rw [← ball_prod_same]
    exact mem_prod
  have hV : IsOpen (e '' ball (t₀, 0) r) :=
    e.isOpen_image_of_subset_source isOpen_ball ((ball_subset_ball hr2.le).trans hball)
  obtain ⟨δ₁, hδ₁, hδV⟩ := Metric.isOpen_iff.1 hV (t₀, 0) ⟨(t₀, 0), mem_ball_self hr, he0⟩
  obtain ⟨δ₂, hδ₂, hτr⟩ := Metric.continuousAt_iff.1 (hτ.continuous.continuousAt (x := 0)) _
    (lt_min hr hδ₁)
  obtain ⟨δ, hδ, hd1, hd2, hd3, hd4⟩ : ∃ δ, 0 < δ ∧ δ < δ₁ ∧ δ < δ₂ ∧ δ < ε₁ ∧ δ < r := by
    obtain ⟨r, h1, h2⟩ := exists_between (lt_min (lt_min hδ₁ hδ₂) (lt_min hε₁ hr))
    simp only [lt_min_iff] at h2
    exact ⟨r, h1, h2.1.1, h2.1.2, h2.2.1, h2.2.2⟩
  have hτa : ∀ a ∈ Ioo (-δ) δ, τ a ∈ ball t₀ r ∧ τ a ∈ ball t₀ δ₁ ∧ ν (τ a) = a ^ 2 := by
    intro a ha
    have ha' : dist a 0 < δ := by rw [Real.dist_0_eq_abs]; exact abs_lt.2 ha
    have h1 := hτr (ha'.trans hd2)
    rw [hτ0] at h1
    exact ⟨h1.trans_le (min_le_left _ _), h1.trans_le (min_le_right _ _),
      sub_eq_zero.1 (hτz a (ha'.trans hd3)).2.1⟩
  have hsrc : ∀ t ∈ ball t₀ r, ∀ y ∈ ball (0 : ℝ × ℝ) r, (t, y) ∈ e.source := fun t ht y hy =>
    hball (ball_subset_ball hr2.le (hprod.2 ⟨ht, hy⟩))
  have hsub : ∀ t ∈ ball t₀ δ₁, ∀ u ∈ ball (0 : ℝ × ℝ) δ, ∃ y ∈ ball (0 : ℝ × ℝ) r, t ∈ ball t₀ r ∧
      (e (t, y)).2 = u := by
    intro t ht u hu
    obtain ⟨z, hz, hzu⟩ := hδV (hprod.2 ⟨ht, ball_subset_ball hd1.le hu⟩)
    have hz1 : z.1 = t := by rw [← (he z (hball (ball_subset_ball hr2.le hz))).1, hzu]
    obtain ⟨h1, h2⟩ := hprod.1 hz
    subst hz1
    exact ⟨z.2, h2, h1, congrArg Prod.snd hzu⟩
  have hpos : ∀ s ∈ Ioo (-r) r, 0 < ϱ ^ 2 - s ^ 2 := fun s hs => by
    nlinarith [hs.1, hs.2]
  refine ⟨σ, ε, r, δ, τ, fun q => (e (τ q.1, q.2)).2,
    fun q => ρ (τ q.1, q.2) * (√(ϱ ^ 2 - q.2 ^ 2) + √(ϱ ^ 2 - q.1 ^ 2)), fun a x => K (τ a, x), hσ,
    hε, hr, hr3, hr4, hδ, hd4, hτ.contDiffOn, hτ0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨h1, -, h2⟩ := hτa a ⟨by linarith [ha.1], ha.2⟩
    obtain ⟨h3, -, h4⟩ := hτa b ⟨by linarith [hb.1], hb.2⟩
    refine (hmono _ (ball_subset_ball hr1.le h1) _ (ball_subset_ball hr1.le h3)).2 ?_
    rw [h2, h4]
    exact pow_lt_pow_left₀ hab ha.1 two_ne_zero
  · refine (hes.comp (((hτ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn) fun q hq => ?_).snd
    exact hsrc _ (hτa _ hq.1).1 _ hq.2
  · show (e (τ 0, 0)).2 = 0
    rw [hτ0, he0]
  · intro a ha
    obtain ⟨h1, h2, h3⟩ := hτa a ha
    refine ⟨fun y hy y' hy' hyy => ?_, fun u hu => ?_, fun y hy => ?_⟩
    · have h4 := e.injOn (hsrc _ h1 _ hy) (hsrc _ h1 _ hy') (Prod.ext
        ((he _ (hsrc _ h1 _ hy)).1.trans (he _ (hsrc _ h1 _ hy')).1.symm) hyy)
      exact congrArg Prod.snd h4
    · obtain ⟨y, hy, -, hyu⟩ := hsub _ h2 u hu
      exact ⟨y, hy, hyu⟩
    · have hz := hsrc _ h1 _ hy
      obtain ⟨h4, h5, h6, h7, h8⟩ := he _ hz
      have heq : e (τ a, y) = (τ a, (e (τ a, y)).2) := Prod.ext h4 rfl
      refine ⟨heq ▸ h5, ?_, h7⟩
      have d1 : HasFDerivAt (fun y => (e (τ a, y)).2) _ y := hasFDerivAt_snd.comp y
        (((hes.contDiffAt (e.open_source.mem_nhds hz)).differentiableAt
          (by simp)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right (τ a) y))
      have ht := e.map_source hz
      rw [heq] at ht
      have d2 : HasFDerivAt (fun u => (e.symm (τ a, u)).2) _ (e (τ a, y)).2 :=
        hasFDerivAt_snd.comp (e (τ a, y)).2 (((het.contDiffAt (e.open_target.mem_nhds
          ht)).differentiableAt (by simp)).hasFDerivAt.comp (e (τ a, y)).2
            (hasFDerivAt_prodMk_right (τ a) (e (τ a, y)).2))
      have hid : (fun y => (e.symm (τ a, (e (τ a, y)).2)).2) =ᶠ[𝓝 y] id := by
        filter_upwards [isOpen_ball.mem_nhds hy] with y' hy'
        have hz' := hsrc _ h1 _ hy'
        exact congrArg Prod.snd ((congrArg e.symm (Prod.ext (he _ hz').1 rfl :
          e (τ a, y') = (τ a, (e (τ a, y')).2))).symm.trans (e.left_inv hz'))
      have hD := ((d2.comp y d1).congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id y)
      rw [d1.fderiv]
      intro u w huw
      have h9 := DFunLike.congr_fun hD u
      rw [ContinuousLinearMap.comp_apply, huw] at h9
      exact h9.symm.trans (DFunLike.congr_fun hD w)
  · refine (hρ.comp ((hτ.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn.mul
      (ContDiffOn.add (ContDiffOn.sqrt (by fun_prop) fun q hq => (hpos _ ?_).ne')
        (ContDiffOn.sqrt (by fun_prop) fun q hq => (hpos _ ?_).ne'))
    · exact hq.2
    · exact ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
  · intro a ha x hx
    obtain ⟨h1, -, h3⟩ := hτa a ha
    have hx' : (x, (0 : ℝ)) ∈ ball (0 : ℝ × ℝ) r := by
      rw [mem_ball_zero_iff, Prod.norm_mk, norm_zero, Real.norm_eq_abs]
      exact max_lt (abs_lt.2 hx) hr
    obtain ⟨-, -, h6, -, h8⟩ := he _ (hsrc _ h1 _ hx')
    have hA := hpos x hx
    have hB := hpos a ⟨by linarith [ha.1], by linarith [ha.2]⟩
    refine ⟨mul_pos h6 (by positivity), h8.congr_deriv ?_⟩
    have hA' := Real.sq_sqrt hA.le
    have hB' := Real.sq_sqrt hB.le
    simp only [arcHeight, h3]
    linear_combination ρ (τ a, x) * (hB' - hA')
  · intro t ht htδ u hu hG0
    have htd : dist t t₀ < δ := by
      rwa [Real.dist_eq, abs_sub_comm, ← one_mul |t₀ - t|, ← hσ, ← abs_mul, abs_of_pos ht]
    obtain ⟨y, hy, htr, rfl⟩ := hsub t (htd.trans hd1) u hu
    have hνt : ν t < 0 := hν0 ▸ (hmono t (ball_subset_ball hr1.le htr) t₀ (mem_ball_self hr₁)).1
      (by linarith)
    have hz := hsrc t htr y hy
    obtain ⟨h4, h5, h6, -, h8⟩ := he _ hz
    have heq : e (t, y) = (t, (e (t, y)).2) := Prod.ext h4 rfl
    have d1 : DifferentiableAt ℝ (G t) (e (t, y)).2 :=
      ((hG.contDiffAt (hO.mem_nhds (heq ▸ h5))).comp (e (t, y)).2
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have d2 : DifferentiableAt ℝ (fun x => (e (t, x, y.2)).2) y.1 :=
      (((hes.contDiffAt (e.open_source.mem_nhds hz)).differentiableAt (by simp)).comp y.1
        (by fun_prop : DifferentiableAt ℝ (fun x => (t, x, y.2)) y.1)).snd
    have hev : (fun x => G t (e (t, x, y.2)).2) =ᶠ[𝓝 y.1] fun x => K (t, x) + ε * y.2 ^ 2 / 2 := by
      have hc : ∀ᶠ x in 𝓝 y.1, (x, y.2) ∈ ball (0 : ℝ × ℝ) r :=
        (by fun_prop : Continuous fun x => (x, y.2)).continuousAt (isOpen_ball.mem_nhds hy)
      filter_upwards [hc] with x hx using (he _ (hsrc t htr _ hx)).2.2.2.1
    have h9 := ((h8.add_const (ε * y.2 ^ 2 / 2)).congr_of_eventuallyEq hev).unique
      (d1.hasFDerivAt.comp_hasDerivAt y.1 d2.hasDerivAt)
    rw [hG0] at h9
    exact mul_ne_zero (by nlinarith [sq_nonneg y.1] : ν t - y.1 ^ 2 < 0).ne h6.ne' h9

end KnotContact

end
