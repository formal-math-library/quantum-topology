/-
Discs of the quadric on one side of a plane, and chords in this plane.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ChordEquations
import Canon.Lemmas.FurtherProofs.KnotContact.Point.BoundaryZeros
import Canon.Lemmas.FurtherProofs.KnotContact.Point.EdgedDisc
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BoundaryPath

/-!
# Discs on one side of a plane

The boundary of a disc of the quadric lies over the origin, and over a knot on one side of a plane
through the origin.  Then the component of the disc across the plane does not meet one half of the
imaginary axis.  If the disc ends at a chord in the plane, between points where the knot crosses the
plane at a right angle, this component vanishes there.  Its arguments on both sides of the end show
that the chord is no saddle of the distance.

## Main definition

* `KnotContact.CrossesPlane K e x s k`: the knot crosses the plane across `e` at a right angle.

## Main result

* `KnotContact.IsEdgedPath.det_hessian_nonneg`: discs on one side of a plane have no saddles in it.
-/

open Filter Set Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

/-- At the parameter `s` the knot `K` crosses the plane through the origin across `e` at a right
angle, at the point of the covector `x`.  Its curvature in the direction of this covector is `k`,
and the point is nearer to the foot of the covector than the points of the knot next to it. -/
structure CrossesPlane (K : SpaceKnot) (e : Space) (x : Phase) (s k : ℝ) : Prop where
  apply_eq : K 0 s = x.1
  inner_eq_zero : ⟪e, x.1⟫ = 0
  exists_deriv : ∃ c : ℝ, deriv (K 0) s = c • e ∧ ⟪x.2, deriv (deriv (K 0)) s⟫ = k * c ^ 2
  pos : 0 < 1 + level x * k

/-- A component of a point of the quadric, turned by a right angle. -/
theorem I_mul_sum_quadricPoint (e : Space) (x : Phase) :
    Complex.I * ∑ i, e i * quadricPoint x i = (-⟪e, x.1⟫ : ℝ) +
      (level x + √(1 + ‖foot x‖ ^ 2) * Complex.I) * (⟪e, direction x⟫ : ℝ) := by
  have h1 : ∑ i, (e i : ℂ) * quadricPoint x i = (√(1 + ‖foot x‖ ^ 2) * ⟪e, direction x⟫ : ℝ) +
      (⟪e, foot x⟫ : ℝ) * Complex.I := by
    simp only [quadricPoint, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  rw [h1, foot, inner_sub_right, real_inner_smul_right]
  push_cast
  linear_combination (⟪e, x.1⟫ - level x * ⟪e, direction x⟫ : ℂ) * Complex.I_sq

variable {K : SpaceKnot} {N : ℝ → Space} {e : Space}

theorem IsSeifertNormal.direction_torusPoint (h : IsSeifertNormal K N) (s θ : ℝ) :
    direction (torusPoint K N s θ) = (torusPoint K N s θ).2 := by
  rw [direction, show ‖(torusPoint K N s θ).2‖ = 1 from
    norm_tangent (isUnitPair_unitTangent h s) θ, inv_one, one_smul]

/-- On one side of the plane the component across it does not meet half of the imaginary axis. -/
theorem side_mem_slitPlane {x : Phase} (hx : ⟪e, x.1⟫ ≤ 0) :
    ⟪e, x.1⟫ = 0 ∧ Complex.I * ∑ i, e i * quadricPoint x i = 0 ∨
      Complex.I * ∑ i, e i * quadricPoint x i ∈ Complex.slitPlane := by
  rw [I_mul_sum_quadricPoint]
  obtain h1 | h1 := eq_or_ne ⟪e, direction x⟫ 0
  · obtain h2 | h2 := hx.eq_or_lt
    · simp [h1, h2]
    · right
      simp [h1, Complex.mem_slitPlane_iff, h2]
  · right
    refine .inr ?_
    have h2 : 0 < √(1 + ‖foot x‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
    simpa using ⟨h2.ne', h1⟩

/-- Near a crossing the component across the plane has nearly one argument while the knot is on one
side of the plane. -/
theorem CrossesPlane.eventually_side {x : Phase} {a : Fin 3 → ℝ} {k : ℝ}
    (h : CrossesPlane K e x (a 0) k) (hN : IsSeifertNormal K N) (he : ‖e‖ = 1)
    (hx : torusPoint K N (a 0) (a 1) = x) {U : Set ℂ}
    (hU : U ∈ 𝓝 (1 + (level x + √(1 + ‖foot x‖ ^ 2) * Complex.I) * k)) :
    ∀ᶠ v in 𝓝 a, ⟪e, K 0 (v 0)⟫ ≤ 0 → ∃ u : ℝ, 0 ≤ u ∧ ∃ z ∈ U,
      Complex.I * ∑ i, e i * quadricPoint (torusPoint K N (v 0) (v 1)) i = u * z := by
  subst hx
  obtain ⟨c, hd, hk⟩ := h.exists_deriv
  have h0 : ⟪e, K 0 (a 0)⟫ = 0 := h.inner_eq_zero
  have hc : c ≠ 0 := fun h0 => K.deriv_ne_zero 0 (a 0) (by rw [hd, h0, zero_smul])
  have h0a : Tendsto (fun v : Fin 3 → ℝ => v 0) (𝓝 a) (𝓝 (a 0)) := (continuous_apply 0).tendsto a
  have h1 := (continuousAt_dslope_same.2 ((K.contDiff 0).differentiable (by simp) _)).tendsto.comp
    h0a
  have h2 := (continuousAt_dslope_same.2 ((show ContDiff ℝ ∞ (deriv (K 0)) from
    (K.contDiff 0).deriv').differentiable (by simp) _)).tendsto.comp h0a
  rw [dslope_same] at h1 h2
  have hT := (hN.continuous_torusPoint.comp (f := fun v : Fin 3 → ℝ => (v 0, v 1))
    (by fun_prop)).tendsto a
  have hG : Tendsto (fun v : Fin 3 → ℝ => (level (torusPoint K N (v 0) (v 1)) +
      √(1 + ‖foot (torusPoint K N (v 0) (v 1))‖ ^ 2) * Complex.I : ℂ)) (𝓝 a)
      (𝓝 (level (torusPoint K N (a 0) (a 1)) +
        √(1 + ‖foot (torusPoint K N (a 0) (a 1))‖ ^ 2) * Complex.I)) := by
    have h3 : Continuous fun x : Phase => ((⟪x.1, x.2⟫ : ℝ) +
      √(1 + ‖x.1 - ⟪x.1, x.2⟫ • x.2‖ ^ 2) * Complex.I : ℂ) := by fun_prop
    simp only [foot, level, hN.direction_torusPoint]
    exact (h3.tendsto _).comp hT
  have h3 := (h1.inner (tendsto_const_nhds (x := e))).div_const c
  have h4 := (hT.snd_nhds.inner h2).div_const (c ^ 2)
  have h5 := ((Complex.continuous_ofReal.tendsto _).comp h3).add
    (hG.mul ((Complex.continuous_ofReal.tendsto _).comp h4))
  change Tendsto _ _ (𝓝 (_ + _ * ((⟪(torusPoint K N (a 0) (a 1)).2, _⟫ / c ^ 2 : ℝ) : ℂ))) at h5
  rw [hk, mul_div_cancel_right₀ _ (pow_ne_zero 2 hc)] at h5
  rw [hd, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one, div_self hc]
    at h3 h5
  rw [Complex.ofReal_one] at h5
  filter_upwards [h5.eventually hU, h3.eventually_const_lt zero_lt_one] with v hv hv0 hv'
  have h6 : ⟪e, K 0 (v 0)⟫ = (v 0 - a 0) * ⟪dslope (K 0) (a 0) (v 0), e⟫ := by
    rw [← real_inner_smul_left, sub_smul_dslope, inner_sub_left, real_inner_comm,
      real_inner_comm e (K 0 (a 0)), h0, sub_zero]
  have h7 : ⟪e, (torusPoint K N (v 0) (v 1)).2⟫ * c =
      -((v 0 - a 0) * ⟪(torusPoint K N (v 0) (v 1)).2, dslope (deriv (K 0)) (a 0) (v 0)⟫) := by
    rw [← real_inner_smul_right, sub_smul_dslope, inner_sub_right, inner_torusPoint_deriv hN, hd,
      real_inner_smul_right, real_inner_comm]
    ring
  refine ⟨-(v 0 - a 0) * c, ?_, _, hv, ?_⟩
  · refine nonneg_of_mul_nonneg_left ?_ hv0
    simp only [Function.comp_apply]
    rw [mul_assoc, mul_div_cancel₀ _ hc, neg_mul, ← h6]
    exact neg_nonneg.2 hv'
  · rw [I_mul_sum_quadricPoint, hN.direction_torusPoint, eq_div_of_mul_eq hc h7]
    change _ = _ * (((_ / c : ℝ) : ℂ) + _ * ((_ / c ^ 2 : ℝ) : ℂ))
    rw [show (torusPoint K N (v 0) (v 1)).1 = K 0 (v 0) from rfl, h6]
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
    simp only [Function.comp_apply]
    push_cast
    field_simp
    ring

/-- The slopes of the two arguments at the ends of a saddle. -/
theorem CrossesPlane.lt_of_det_neg {c : ReebChord K} {s t k₀ k₁ : ℝ}
    (h₀ : CrossesPlane K e c.start s k₀) (h₁ : CrossesPlane K e c.finish t k₁) (he : ‖e‖ = 1)
    (hdet : c.hessian.det < 0) :
    √(1 + ‖foot c.finish‖ ^ 2) * k₁ / (1 + level c.finish * k₁) <
      √(1 + ‖foot c.start‖ ^ 2) * k₀ / (1 + level c.start * k₀) := by
  obtain ⟨-, -, hn, -⟩ := c.start_mem
  have hdir : direction c.start = c.start.2 := by rw [direction, hn, inv_one, one_smul]
  have h2 : level c.finish = level c.start + c.length := by
    change ⟪c.start.1 + c.length • c.start.2, direction c.start⟫ = ⟪_, direction c.start⟫ + _
    rw [hdir, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow,
      mul_one]
  have h3 : foot c.finish = foot c.start := by
    change c.start.1 + c.length • c.start.2 - level c.finish • direction c.start = _
    rw [h2, foot, hdir]
    module
  obtain ⟨α, hα, hk₁⟩ := h₁.exists_deriv
  obtain ⟨β, hβ, hk₀⟩ := h₀.exists_deriv
  rw [c.det_hessian h₀.apply_eq h₁.apply_eq, chordDet, h₀.apply_eq, h₁.apply_eq, hα, hβ] at hdet
  have h4 : c.start.1 - c.finish.1 = -(c.length • c.start.2) := by
    simp [ReebChord.finish, reebFlow]
  rw [h4] at hdet
  change ⟪c.start.2, _⟫ = _ at hk₁
  simp only [inner_neg_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, hk₀, hk₁] at hdet
  rw [div_lt_div_iff₀ h₁.pos h₀.pos, h3, h2]
  have h5 : 0 < √(1 + ‖foot c.start‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h6 : (α * β) ^ 2 * c.length * (k₁ - k₀ - c.length * k₀ * k₁) < 0 := by
    linear_combination hdet
  have h7 : k₁ - k₀ - c.length * k₀ * k₁ < 0 := by
    by_contra! h7
    have := c.length_pos
    exact (mul_nonneg (by positivity) h7).not_gt h6
  linear_combination √(1 + ‖foot c.start‖ ^ 2) * h7

/-- **Discs on one side of a plane have no saddles in it.** -/
theorem IsEdgedPath.det_hessian_nonneg {w : ℂ → Fin 3 → ℂ} {l : ℕ} {x : Fin (l + 1) → ℝ}
    {lift : ℝ → Fin 3 → ℝ} {s t : Fin (l + 1) → Fin 3 → ℝ}
    (h : IsEdgedPath w x (fun v => quadricPoint (torusPoint K N (v 0) (v 1))) lift s t)
    (hN : IsSeifertNormal K N) (he : ‖e‖ = 1)
    (hside : ∀ y < x (Fin.last l), (∀ i, y ≠ x i) → ⟪e, K 0 (lift y 0)⟫ ≤ 0)
    (h0 : ⟪e, K 0 (s 0 0)⟫ ≠ 0) {i : Fin l} {c : ReebChord K} {k₀ k₁ : ℝ}
    (hc₀ : torusPoint K N (s i.succ 0) (s i.succ 1) = c.start)
    (hc₁ : torusPoint K N (t i.castSucc 0) (t i.castSucc 1) = c.finish)
    (h₀ : CrossesPlane K e c.start (s i.succ 0) k₀)
    (h₁ : CrossesPlane K e c.finish (t i.castSucc 0) k₁) : 0 ≤ c.hessian.det := by
  by_contra! hdet
  obtain ⟨k, hk₁, hk₀⟩ := exists_between (h₀.lt_of_det_neg h₁ he hdet)
  have hK : Continuous fun v : Fin 3 → ℝ => ⟪e, K 0 (v 0)⟫ :=
    continuous_const.inner ((K.contDiff 0).continuous.comp (continuous_apply 0))
  have hle (i) : x i ≤ x (Fin.last l) := h.strictMono.monotone (Fin.le_last i)
  have hne (y : ℝ) {S : Set ℝ} (hS : y ∉ S) : ∀ᶠ t in 𝓝[S] y, ∀ i, t ≠ x i := by
    refine eventually_all.2 fun i => ?_
    rcases eq_or_ne y (x i) with rfl | h2
    · filter_upwards [self_mem_nhdsWithin] with t ht using fun e => hS (e ▸ ht)
    · exact nhdsWithin_le_nhds (eventually_ne_nhds h2)
  have hleft (i) : ∀ᶠ y in 𝓝[<] x i, ⟪e, K 0 (lift y 0)⟫ ≤ 0 ∧
      w y = quadricPoint (torusPoint K N (lift y 0) (lift y 1)) := by
    filter_upwards [self_mem_nhdsWithin, hne (x i) self_notMem_Iio] with y hy hy'
    exact ⟨hside y (lt_of_lt_of_le hy (hle i)) hy', h.eq y (lt_of_lt_of_le hy (hle i)) hy'⟩
  have hcut (i) : ⟪e, K 0 (t i 0)⟫ ≤ 0 :=
    le_of_tendsto ((hK.tendsto _).comp (h.tendsto_left i)) ((hleft i).mono fun _ h => h.1)
  have hright : ∀ᶠ y in 𝓝[>] x i.castSucc, ⟪e, K 0 (lift y 0)⟫ ≤ 0 ∧
      w y = quadricPoint (torusPoint K N (lift y 0) (lift y 1)) := by
    filter_upwards [hne (x i.castSucc) self_notMem_Ioi, nhdsWithin_le_nhds
      (eventually_lt_nhds (h.strictMono (Fin.castSucc_lt_last i)))] with y hy hy'
    exact ⟨hside y hy' hy, h.eq y hy' hy⟩
  let g (a : Fin 3 → ℂ) : ℂ := Complex.I * ∑ i, e i * a i
  have hg : Continuous g := by fun_prop
  have hf : IsHalfPlaneFun (fun z => g (w z)) (g (quadricPoint (torusPoint K N (s 0 0) (s 0 1)))) :=
    ⟨hg.comp_continuousOn h.continuousOn,
      (show Differentiable ℂ g by fun_prop).comp_differentiableOn h.differentiableOn,
      (hg.tendsto _).comp h.tendsto⟩
  -- near the end the component has nearly one argument on each side
  have hnear {a : Fin 3 → ℝ} {q : Phase} {k' : ℝ} (ha : torusPoint K N (a 0) (a 1) = q)
      (hq : CrossesPlane K e q (a 0) k') {U : Set ℂ} (hU : IsOpen U)
      (hqU : 1 + (level q + √(1 + ‖foot q‖ ^ 2) * Complex.I) * k' ∈ U) {F : Filter ℝ}
      (hF : Tendsto lift F (𝓝 a)) (hF' : ∀ᶠ y : ℝ in F, ⟪e, K 0 (lift y 0)⟫ ≤ 0 ∧
        w y = quadricPoint (torusPoint K N (lift y 0) (lift y 1))) :
      ∀ᶠ y : ℝ in F, ∃ u : ℝ, 0 ≤ u ∧ ∃ z ∈ U, g (w y) = u * z := by
    filter_upwards [hF.eventually (hq.eventually_side hN he ha (hU.mem_nhds hqU)), hF'] with y h2 h3
    obtain ⟨u, hu, z, hz, h4⟩ := h2 h3.1
    exact ⟨u, hu, z, hz, by rw [h3.2]; exact h4⟩
  refine hf.false_of_slope (x := x i.castSucc) (k := k) (fun y => ?_) ?_ ?_ ?_ ?_
  · obtain h2 | h2 := le_or_gt (x (Fin.last l)) y
    · have h3 : (∑ i, (e i : ℂ) * w y i).im = 0 := by simp [h.im_eq_zero y h2]
      obtain h4 | h4 := eq_or_ne (∑ i, (e i : ℂ) * w y i).re 0
      · exact .inl (mul_eq_zero_of_right _ (Complex.ext h4 h3))
      · exact .inr (.inr (by simpa [g] using h4))
    · by_cases h3 : ∃ i, y = x i
      · obtain ⟨j, rfl⟩ := h3
        rw [h.eq_cut]
        exact (side_mem_slitPlane (x := torusPoint K N _ _) (hcut j)).imp_left And.right
      · push Not at h3
        rw [h.eq y h2 h3]
        exact (side_mem_slitPlane (x := torusPoint K N _ _) (hside y h2 h3)).imp_left And.right
  · refine (side_mem_slitPlane (x := torusPoint K N _ _) ?_).resolve_left fun h2 => h0 h2.1
    refine le_of_tendsto ((hK.tendsto _).comp h.tendsto_atBot) ?_
    filter_upwards [eventually_lt_atBot (x (Fin.last l)),
        eventually_all.2 fun i => eventually_ne_atBot (x i)] with y hy hy' using hside y hy hy'
  · obtain ⟨α, hα, -⟩ := h₁.exists_deriv
    have h2 := inner_torusPoint_deriv hN (t i.castSucc 0) (t i.castSucc 1)
    rw [hα, real_inner_smul_right, mul_eq_zero, or_iff_right fun h3 => K.deriv_ne_zero 0
      (t i.castSucc 0) (by rw [hα, h3, zero_smul]), real_inner_comm] at h2
    rw [h.eq_cut]
    refine (I_mul_sum_quadricPoint _ _).trans ?_
    rw [hN.direction_torusPoint, h2, hc₁, h₁.inner_eq_zero]
    simp
  · filter_upwards [hnear hc₁ h₁ (U := {z | 0 < z.re ∧ z.im < k * z.re})
      ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_im
        (by fun_prop))) ⟨by simpa using h₁.pos, by simpa using (div_lt_iff₀ h₁.pos).1 hk₁⟩
      (h.tendsto_left _) (hleft _)] with y hy
    obtain ⟨u, hu, z, hz, h4⟩ := hy
    rw [h4]
    obtain rfl | hu := hu.eq_or_lt
    · simp
    · right
      rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_left_comm]
      exact ⟨mul_pos hu hz.1, mul_le_mul_of_nonneg_left hz.2.le hu.le⟩
  · filter_upwards [hnear hc₀ h₀ (U := {z | 0 < z.re ∧ k * z.re < z.im})
      ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt (by fun_prop)
        Complex.continuous_im)) ⟨by simpa using h₀.pos, by simpa using (lt_div_iff₀ h₀.pos).1 hk₀⟩
      (h.tendsto_right _) hright] with y hy
    obtain ⟨u, hu, z, hz, h4⟩ := hy
    rw [h4]
    obtain rfl | hu := hu.eq_or_lt
    · simp
    · right
      rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_left_comm]
      exact ⟨mul_pos hu hz.1, mul_le_mul_of_nonneg_left hz.2.le hu.le⟩

end KnotContact
