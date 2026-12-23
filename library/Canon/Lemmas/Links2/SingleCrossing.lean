/-
The sign of a single crossing of two periodic plane curves.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.Links2.PlaneTurns

/-!
# The sign of a single crossing on the torus

Two closed curves on the torus `ℂ / 2π ℤ[i]` lift to curves `P`, `Q` in the plane with periods `m`
and `n`.  If the curves meet only once and `Q` crosses `P` from right to left there, the determinant
of `m` and `n` is not negative.

## Main result

* `Published2.PlaneTurns.det_pos_of_crossing`: the statement in the plane.
* `Published2.PlaneTurns.det_pos_of_torus_crossing`: the statement for loops on the torus.
-/

open Set Filter Metric Topology
open scoped unitInterval

namespace Published2.PlaneTurns

/-- The difference of a curve with period `m` and the line with the same period is bounded. -/
theorem exists_norm_sub_le {P : ℝ → ℂ} (hP : Continuous P) {m : ℂ}
    (hPm : ∀ t, P (t + 2 * Real.pi) = P t + 2 * Real.pi * m) :
    ∃ C, ∀ t : ℝ, ‖P t - t * m‖ ≤ C := by
  have hper : Function.Periodic (fun t : ℝ => P t - t * m) (2 * Real.pi) := fun t => by
    simp only [hPm]
    push_cast
    ring
  obtain ⟨C, hC⟩ := (hper.isBounded_of_continuous (by positivity) (by fun_prop)).exists_norm_le
  exact ⟨C, fun t => hC _ (mem_range_self t)⟩

/-- **The sign of a single crossing.** The curves `P` and `Q` in the plane, with periods `m` and
`n`, meet only at the parameters zero.  Near the meeting point they are the images of curves `u`,
`v` on the two axes, run in the positive direction, under an injective map `h` that preserves
orientation. Then the determinant of `m` and `n` is positive, if it is not zero. -/
theorem det_pos_of_crossing {P Q : ℝ → ℂ} (hP : Continuous P) (hQ : Continuous Q) {m n : ℂ}
    (hPm : ∀ t, P (t + 2 * Real.pi) = P t + 2 * Real.pi * m)
    (hQn : ∀ t, Q (t + 2 * Real.pi) = Q t + 2 * Real.pi * n)
    (hP0 : P 0 = 0) (hQ0 : Q 0 = 0) (h0 : ∀ x y, P x = Q y → x = 0 ∧ y = 0)
    {h : ℂ → ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 (0 : ℂ)) (hc : ContinuousOn h U) (hi : InjOn h U)
    (hh : IsOrientationPreservingAt h 0) {u v : ℝ → ℂ} (hu0 : u 0 = 0) (hv0 : v 0 = 0)
    (hu : ∀ᶠ s in 𝓝 0, ContinuousAt u s) (hv : ∀ᶠ s in 𝓝 0, ContinuousAt v s)
    (huP : ∀ᶠ s in 𝓝 0, h (u s) = P s) (hvQ : ∀ᶠ s in 𝓝 0, h (v s) = Q s)
    (hus : ∀ᶠ s in 𝓝[≠] 0, (u s).im = 0 ∧ 0 < s * (u s).re)
    (hvs : ∀ᶠ s in 𝓝[≠] 0, (v s).re = 0 ∧ 0 < s * (v s).im)
    (hdet : m.re * n.im - m.im * n.re ≠ 0) : 0 < m.re * n.im - m.im * n.re := by
  -- the difference of the two curves, a self-map of the plane
  let F : ℂ → ℂ := fun z => P z.re - Q (-z.im)
  have hF : Continuous F := (hP.comp Complex.continuous_re).sub
    (hQ.comp Complex.continuous_im.neg)
  have hF0 : F 0 = 0 := by simp [F, hP0, hQ0]
  have hFne : ∀ z, z ≠ 0 → F z ≠ 0 := fun z hz h => by
    obtain ⟨h1, h2⟩ := h0 _ _ (sub_eq_zero.1 h)
    exact hz (Complex.ext h1 (neg_eq_zero.1 h2))
  -- the linear map with the same periods
  let L : ℂ →L[ℝ] ℂ := Complex.reCLM.smulRight m + Complex.imCLM.smulRight n
  have hLdet : L.det = m.re * n.im - m.im * n.re := by
    show LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) = _
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, L, Complex.basisOneI]
    ring
  obtain ⟨C, hC⟩ := exists_norm_sub_le hP hPm
  obtain ⟨D, hD⟩ := exists_norm_sub_le hQ hQn
  rw [← hLdet] at hdet ⊢
  refine det_pos_of_norm_sub_le hF hFne hF0 ?_ hdet (C := C + D) fun z => ?_
  · -- near the origin the difference deforms to `h` of the difference of the curves on the axes
    let θ : ℂ → ℂ := fun z => u z.re - v (-z.im)
    have hθ0 : θ 0 = 0 := by simp [θ, hu0, hv0]
    obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 hU
    have hus' : ∀ᶠ s in 𝓝 0, s ≠ 0 → (u s).im = 0 ∧ 0 < s * (u s).re :=
      eventually_nhdsWithin_iff.1 hus
    have hvs' : ∀ᶠ s in 𝓝 0, s ≠ 0 → (v s).re = 0 ∧ 0 < s * (v s).im :=
      eventually_nhdsWithin_iff.1 hvs
    have husm : ∀ᶠ s in 𝓝 0, ‖u s‖ < ρ / 2 := by
      have h1 := hu.self_of_nhds.norm
      rw [ContinuousAt, hu0, norm_zero] at h1
      exact h1.eventually_lt_const (half_pos hρ)
    have hvsm : ∀ᶠ s in 𝓝 0, ‖v s‖ < ρ / 2 := by
      have h1 := hv.self_of_nhds.norm
      rw [ContinuousAt, hv0, norm_zero] at h1
      exact h1.eventually_lt_const (half_pos hρ)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      (hu.and (hv.and (huP.and (hvQ.and (hus'.and (hvs'.and (husm.and hvsm)))))))
    have hx : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) ε → dist z.re 0 < ε := fun {z} hz => by
      rw [dist_zero_right, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm z).trans_lt (by simpa using hz)
    have hy : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) ε → dist (-z.im) 0 < ε := fun {z} hz => by
      rw [dist_zero_right, norm_neg, Real.norm_eq_abs]
      exact (Complex.abs_im_le_norm z).trans_lt (by simpa using hz)
    have huim : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) ε → (u z.re).im = 0 := fun {z} hz => by
      by_cases hz0 : z.re = 0
      · rw [hz0, hu0, Complex.zero_im]
      · exact ((hball (hx hz)).2.2.2.2.1 hz0).1
    have hvre : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) ε → (v (-z.im)).re = 0 := fun {z} hz => by
      by_cases hz0 : -z.im = 0
      · rw [hz0, hv0, Complex.zero_re]
      · exact ((hball (hy hz)).2.2.2.2.2.1 hz0).1
    have hθc : ContinuousOn θ (ball 0 ε) := fun z hz =>
      (((hball (hx hz)).1.comp Complex.continuous_re.continuousAt).sub
        (ContinuousAt.comp (f := fun z : ℂ => -z.im) (hball (hy hz)).2.1
          Complex.continuous_im.neg.continuousAt)).continuousWithinAt
    -- the difference on the axes keeps the quadrants
    have hθ : IsOrientationPreservingAt θ 0 := by
      refine isOrientationPreservingAt_of_segment hε hθc fun t ht z hz h => ?_
      rw [hθ0, sub_zero, sub_zero] at h
      have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      simp only [θ, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul, Complex.sub_re, Complex.sub_im, hvre hz.1, huim hz.1,
        Complex.zero_re, Complex.zero_im, sub_zero, zero_sub] at hre him
      refine hz.2 (Complex.ext ?_ ?_)
      · by_contra hz0
        have h1 := ((hball (hx hz.1)).2.2.2.2.1 hz0).2
        have h2 : 0 < z.re * z.re := mul_self_pos.2 hz0
        have h3 : (1 - t) * (z.re * (u z.re).re) + t * (z.re * z.re) = 0 := by
          linear_combination z.re * hre
        rcases ht.1.eq_or_lt with h4 | h4
        · rw [← h4] at h3
          linarith
        · nlinarith [mul_pos h4 h2, mul_nonneg (sub_nonneg.2 ht.2) h1.le]
      · by_contra hz0
        have h1 := ((hball (hy hz.1)).2.2.2.2.2.1 (neg_ne_zero.2 hz0)).2
        have h2 : 0 < z.im * z.im := mul_self_pos.2 hz0
        have h3 : (1 - t) * (-z.im * (v (-z.im)).im) + t * (z.im * z.im) = 0 := by
          linear_combination z.im * him
        rcases ht.1.eq_or_lt with h4 | h4
        · rw [← h4] at h3
          linarith
        · nlinarith [mul_pos h4 h2, mul_nonneg (sub_nonneg.2 ht.2) h1.le]
    have hhθ : IsOrientationPreservingAt (h ∘ θ) 0 := IsOrientationPreservingAt.comp
      (by rwa [hθ0]) hθ
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) ε,
        u z.re - t * v (-z.im) ∈ U ∧ ((1 - t : ℝ) : ℂ) * v (-z.im) ∈ U := by
      intro t ht z hz
      have h1 := (hball (hx hz)).2.2.2.2.2.2.1
      have h2 := (hball (hy hz)).2.2.2.2.2.2.2
      have h3 : ∀ r ∈ Icc (0 : ℝ) 1, ‖(r : ℂ) * v (-z.im)‖ < ρ / 2 := fun r hr => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans_lt h2
      refine ⟨hρU ?_, hρU ?_⟩
      · rw [mem_ball_zero_iff]
        calc _ ≤ ‖u z.re‖ + ‖(t : ℂ) * v (-z.im)‖ := norm_sub_le _ _
          _ < ρ / 2 + ρ / 2 := add_lt_add h1 (h3 t ht)
          _ = ρ := add_halves ρ
      · rw [mem_ball_zero_iff]
        exact (h3 (1 - t) ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩).trans (half_lt_self hρ)
    refine isOrientationPreservingAt_of_homotopy hF.continuousAt hhθ hε
      (fun t z => h (u z.re - t * v (-z.im)) - h (((1 - t : ℝ) : ℂ) * v (-z.im))) ?_
      (fun z hz => ?_) (fun z hz => ?_) fun t ht z hz h => ?_
    · have hcu : ContinuousOn (fun p : ℝ × ℂ => u p.2.re) (Icc (0 : ℝ) 1 ×ˢ (ball 0 ε \ {0})) :=
        fun p hp => (ContinuousAt.comp (f := fun p : ℝ × ℂ => p.2.re) (hball (hx hp.2.1)).1
          (by fun_prop)).continuousWithinAt
      have hcv : ContinuousOn (fun p : ℝ × ℂ => v (-p.2.im)) (Icc (0 : ℝ) 1 ×ˢ (ball 0 ε \ {0})) :=
        fun p hp => (ContinuousAt.comp (f := fun p : ℝ × ℂ => -p.2.im) (hball (hy hp.2.1)).2.1
          (by fun_prop)).continuousWithinAt
      refine (hc.comp (hcu.sub (ContinuousOn.mul (by fun_prop) hcv)) fun p hp =>
        (hmem p.1 hp.1 p.2 hp.2.1).1).sub (hc.comp (ContinuousOn.mul (by fun_prop) hcv) fun p hp =>
        (hmem p.1 hp.1 p.2 hp.2.1).2)
    · simp [F, hP0, hQ0, (hball (hx hz.1)).2.2.1, (hball (hy hz.1)).2.2.2.1]
    · simp [θ, hu0, hv0]
    · have h1 := hi (hmem t ht z hz.1).1 (hmem t ht z hz.1).2 (sub_eq_zero.1 h)
      have h2 : u z.re = v (-z.im) := by
        push_cast at h1
        linear_combination h1
      refine hz.2 (Complex.ext ?_ ?_)
      · by_contra hz0
        have h3 := ((hball (hx hz.1)).2.2.2.2.1 hz0).2
        rw [h2, hvre hz.1, mul_zero] at h3
        exact lt_irrefl _ h3
      · by_contra hz0
        have h3 := ((hball (hy hz.1)).2.2.2.2.2.1 (neg_ne_zero.2 hz0)).2
        rw [← h2, huim hz.1, mul_zero] at h3
        exact lt_irrefl _ h3
  · have e : F z - L z = (P z.re - z.re * m) - (Q (-z.im) - (-z.im : ℝ) * n) := by
      simp [F, L]
      ring
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add (hC _) (hD _))

/-- The point of the torus with two given angles. -/
noncomputable def ofAngles (z : ℂ) : Circle × Circle := (Circle.exp z.re, Circle.exp z.im)

theorem continuous_ofAngles : Continuous ofAngles :=
  (Circle.exp.continuous.comp Complex.continuous_re).prodMk
    (Circle.exp.continuous.comp Complex.continuous_im)

/-- Two points of the plane at distance less than `2π` with the same angles are equal. -/
theorem eq_of_ofAngles_eq {z w : ℂ} (h : ofAngles z = ofAngles w) (hzw : ‖z - w‖ < 2 * Real.pi) :
    z = w := by
  have key : ∀ {a b : ℝ}, Circle.exp a = Circle.exp b → |a - b| < 2 * Real.pi → a = b := by
    intro a b hab h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hab
    have hpi := Real.two_pi_pos
    have h1 : |(k : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
      rw [hk, add_sub_cancel_left, abs_mul, abs_of_pos hpi] at h
      rwa [one_mul]
    have h2 : |(k : ℝ)| < 1 := lt_of_mul_lt_mul_right h1 hpi.le
    have h3 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    rw [hk, h3, Int.cast_zero, zero_mul, add_zero]
  exact Complex.ext
    (key (congrArg Prod.fst h) ((Complex.abs_re_le_norm (z - w)).trans_lt hzw))
    (key (congrArg Prod.snd h) ((Complex.abs_im_le_norm (z - w)).trans_lt hzw))

/-- A loop on the torus lifts to a curve in the plane, whose period is the class of the loop. -/
theorem exists_lift {p : Path (Circle.exp 0, Circle.exp 0) (Circle.exp 0, Circle.exp 0)} {k l : ℤ}
    (hp : FundamentalGroup.torusEquiv _ _ (FundamentalGroup.fromPath (.mk p)) =
      (Multiplicative.ofAdd k, Multiplicative.ofAdd l)) :
    ∃ P : ℝ → ℂ, Continuous P ∧ P 0 = 0 ∧
      (∀ t, P (t + 2 * Real.pi) = P t + 2 * Real.pi * ⟨k, l⟩) ∧
      ∀ (x : ℝ) (t : I), Circle.exp x = Circle.exp (2 * Real.pi * t) → ofAngles (P x) = p t := by
  obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_circleMap p
  have key : ∀ f : C(Circle, Circle), f 1 = Circle.exp 0 → ∃ F : C(ℝ, ℝ), F 0 = 0 ∧
      ∀ t, Circle.exp (F t) = f (Circle.exp t) := by
    intro f hf
    obtain ⟨F, hF⟩ := Circle.exists_lift f
    refine ⟨⟨fun t => F t - F 0, by fun_prop⟩, sub_self _, fun t => ?_⟩
    have h0 : Circle.exp (F 0) = 1 := by rw [hF, Circle.exp_zero, hf, Circle.exp_zero]
    show Circle.exp (F t - F 0) = _
    rw [Circle.exp_sub, h0, div_one, hF]
  have h1 : ℓ 1 = (Circle.exp 0, Circle.exp 0) := by simpa using hℓ 0
  obtain ⟨F, hF0, hF⟩ := key (ContinuousMap.fst.comp ℓ) (congrArg Prod.fst h1)
  obtain ⟨G, hG0, hG⟩ := key (ContinuousMap.snd.comp ℓ) (congrArg Prod.snd h1)
  have hp' := (FundamentalGroup.torusEquiv_apply_eq_iff p
    ⟨fun t : I => F (2 * Real.pi * t), by fun_prop⟩ ⟨fun t : I => G (2 * Real.pi * t), by fun_prop⟩
    (fun t => (hF _).trans (congrArg Prod.fst (hℓ t)))
    (fun t => (hG _).trans (congrArg Prod.snd (hℓ t))) k l).1 hp
  simp only [ContinuousMap.coe_mk, Icc.coe_one, Icc.coe_zero, mul_one, mul_zero,
    hF0, hG0, zero_add] at hp'
  have hFp := Circle.lift_add_two_pi F.continuous hF
  have hGp := Circle.lift_add_two_pi G.continuous hG
  have hdF := hFp 0
  have hdG := hGp 0
  rw [zero_add, hF0, zero_add, hp'.1] at hdF
  rw [zero_add, hG0, zero_add, hp'.2] at hdG
  refine ⟨fun t => ⟨F t, G t⟩, ?_, Complex.ext hF0 hG0, fun t => Complex.ext ?_ ?_, fun x t h => ?_⟩
  · exact Complex.equivRealProdCLM.symm.continuous.comp (F.continuous.prodMk G.continuous)
  · simp [hFp t, ← hdF]
    ring
  · simp [hGp t, ← hdG]
    ring
  · exact Prod.ext ((hF x).trans (congrArg Prod.fst ((congrArg ℓ h).trans (hℓ t))))
      ((hG x).trans (congrArg Prod.snd ((congrArg ℓ h).trans (hℓ t))))

/-- A parameter of the circle is the image of a point of the unit interval. -/
theorem exists_exp_eq (x : ℝ) : ∃ t : I, Circle.exp x = Circle.exp (2 * Real.pi * t) := by
  have hpi := Real.two_pi_pos
  refine ⟨⟨Int.fract (x / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    Circle.exp_eq_exp.2 ⟨⌊x / (2 * Real.pi)⌋, ?_⟩⟩
  have h := Int.fract_add_floor (x / (2 * Real.pi))
  have h1 : x = x / (2 * Real.pi) * (2 * Real.pi) := by field_simp
  rw [← h] at h1
  show x = 2 * Real.pi * Int.fract (x / (2 * Real.pi)) + _
  linear_combination h1

/-- **The sign of a single crossing on the torus.** Two loops `p`, `q` on the torus meet only at the
base point.  In an open embedding `e` of the plane in the torus, which preserves orientation for the
two angles, `p` runs along the first axis and `q` along the second one, in the positive direction.
Then the determinant of the classes of `p` and `q` is positive, if it is not zero. -/
theorem det_pos_of_torus_crossing
    {p q : Path (Circle.exp 0, Circle.exp 0) (Circle.exp 0, Circle.exp 0)} {k l k' l' : ℤ}
    (hp : FundamentalGroup.torusEquiv _ _ (FundamentalGroup.fromPath (.mk p)) =
      (Multiplicative.ofAdd k, Multiplicative.ofAdd l))
    (hq : FundamentalGroup.torusEquiv _ _ (FundamentalGroup.fromPath (.mk q)) =
      (Multiplicative.ofAdd k', Multiplicative.ofAdd l'))
    (hpq : ∀ s t : I, p s = q t → (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1))
    {e : ℂ → Circle × Circle} (he : IsOpenEmbedding e) {h : ℂ → ℂ} (hh0 : h 0 = 0)
    (hhe : ∀ᶠ w in 𝓝 0, ofAngles (h w) = e w) (hh : IsOrientationPreservingAt h 0)
    (hloc : ∀ᶠ t in 𝓝[>] (0 : I), ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c > (0 : ℝ), ∃ d > (0 : ℝ),
      p t = e ⟨a, 0⟩ ∧ p.symm t = e ⟨-b, 0⟩ ∧ q t = e ⟨0, c⟩ ∧ q.symm t = e ⟨0, -d⟩)
    (hdet : k * l' - l * k' ≠ 0) : 0 < k * l' - l * k' := by
  have hpi := Real.two_pi_pos
  obtain ⟨P, hP, hP0, hPm, hPp⟩ := exists_lift hp
  obtain ⟨Q, hQ, hQ0, hQn, hQq⟩ := exists_lift hq
  -- the inverse of the embedding
  let E := he.toOpenPartialHomeomorph e
  have hEe : ∀ w, E.symm (e w) = w := fun w => E.left_inv (mem_univ w)
  have he0 : e 0 = ofAngles 0 := by rw [← hhe.self_of_nhds, hh0]
  have key : ∀ {R : ℝ → ℂ}, Continuous R → R 0 = 0 →
      E.symm (ofAngles (R 0)) = 0 ∧ (∀ᶠ s in 𝓝 0, ContinuousAt (fun s => E.symm (ofAngles (R s))) s) ∧
        ∀ᶠ s in 𝓝 0, h (E.symm (ofAngles (R s))) = R s := by
    intro R hR hR0
    have h1 : E.symm (ofAngles (R 0)) = 0 := by rw [hR0, ← he0, hEe]
    have h2 : ∀ᶠ s in 𝓝 0, ofAngles (R s) ∈ range e :=
      (continuous_ofAngles.comp hR).continuousAt.eventually_mem
        (he.isOpen_range.mem_nhds (by
          show ofAngles (R 0) ∈ _
          rw [hR0, ← he0]
          exact mem_range_self 0))
    have h3 : ∀ᶠ s in 𝓝 0, ContinuousAt (fun s => E.symm (ofAngles (R s))) s := by
      filter_upwards [h2] with s hs
      refine ContinuousAt.comp (f := fun s => ofAngles (R s)) (E.continuousAt_symm ?_)
        (continuous_ofAngles.comp hR).continuousAt
      show ofAngles (R s) ∈ (he.toOpenPartialHomeomorph e).target
      rwa [IsOpenEmbedding.toOpenPartialHomeomorph_target]
    refine ⟨h1, h3, ?_⟩
    have h4 : ContinuousAt (fun s => h (E.symm (ofAngles (R s))) - R s) 0 :=
      (ContinuousAt.comp (g := h) (f := fun s => E.symm (ofAngles (R s)))
        (by rw [h1]; exact hh.1) h3.self_of_nhds).sub hR.continuousAt
    have h5 : ∀ᶠ s in 𝓝 0, ‖h (E.symm (ofAngles (R s))) - R s‖ < 2 * Real.pi := by
      refine h4.norm.eventually_lt_const ?_
      show ‖h (E.symm (ofAngles (R 0))) - R 0‖ < 2 * Real.pi
      rw [h1, hh0, hR0, sub_zero, norm_zero]
      exact hpi
    have h6 : Tendsto (fun s => E.symm (ofAngles (R s))) (𝓝 0) (𝓝 0) := by
      have h7 : Tendsto (fun s => E.symm (ofAngles (R s))) (𝓝 0)
        (𝓝 (E.symm (ofAngles (R 0)))) := h3.self_of_nhds
      rwa [h1] at h7
    filter_upwards [h2, h5, h6.eventually hhe] with s hs hs5 hs6
    obtain ⟨w, hw⟩ := hs
    refine eq_of_ofAngles_eq ?_ hs5
    rw [hs6, ← hw, hEe]
  obtain ⟨hu0, hu, huP⟩ := key hP hP0
  obtain ⟨hv0, hv, hvQ⟩ := key hQ hQ0
  -- the values at the multiples of the period
  have hmul : ∀ {R : ℝ → ℂ} {m : ℂ}, R 0 = 0 →
      (∀ t, R (t + 2 * Real.pi) = R t + 2 * Real.pi * m) → ∀ i : ℤ,
        R (i * (2 * Real.pi)) = i * (2 * Real.pi) * m := by
    intro R m hR0 hRm i
    have hper : Function.Periodic (fun t : ℝ => R t - t * m) (2 * Real.pi) := fun t => by
      simp only [hRm]
      push_cast
      ring
    have h1 := hper.int_mul_eq i
    simp only [hR0, Complex.ofReal_zero, zero_mul, sub_zero] at h1
    rw [sub_eq_zero.1 h1]
    push_cast
    ring
  -- the curves meet only at the parameters zero
  have h0 : ∀ x y, P x = Q y → x = 0 ∧ y = 0 := by
    intro x y hxy
    obtain ⟨s, hs⟩ := exists_exp_eq x
    obtain ⟨t, ht⟩ := exists_exp_eq y
    obtain ⟨hs1, ht1⟩ := hpq s t (by rw [← hPp x s hs, ← hQq y t ht, hxy])
    have hend : ∀ {z : ℝ} {r : I}, Circle.exp z = Circle.exp (2 * Real.pi * r) → (r = 0 ∨ r = 1) →
        ∃ i : ℤ, z = i * (2 * Real.pi) := by
      rintro z r hz (rfl | rfl) <;> refine Circle.exp_eq_one.1 (hz.trans ?_) <;> simp
    obtain ⟨i, rfl⟩ := hend hs hs1
    obtain ⟨j, rfl⟩ := hend ht ht1
    rw [hmul hP0 hPm, hmul hQ0 hQn] at hxy
    have hre := congrArg Complex.re hxy
    have him := congrArg Complex.im hxy
    have hcast : ∀ i : ℤ, (i * (2 * Real.pi) : ℂ) = ((i * (2 * Real.pi) : ℝ) : ℂ) := fun i => by
      push_cast
      rfl
    rw [hcast, hcast, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hre
    rw [hcast, hcast, Complex.im_ofReal_mul, Complex.im_ofReal_mul] at him
    have h1 : i * k = j * k' := by
      have : ((i * k : ℤ) : ℝ) * (2 * Real.pi) = ((j * k' : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast
        linear_combination hre
      exact_mod_cast mul_right_cancel₀ hpi.ne' this
    have h2 : i * l = j * l' := by
      have : ((i * l : ℤ) : ℝ) * (2 * Real.pi) = ((j * l' : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast
        linear_combination him
      exact_mod_cast mul_right_cancel₀ hpi.ne' this
    have hi : i * (k * l' - l * k') = 0 := by linear_combination l' * h1 - k' * h2
    have hj : j * (k * l' - l * k') = 0 := by linear_combination l * h1 - k * h2
    rw [(mul_eq_zero.1 hi).resolve_right hdet, (mul_eq_zero.1 hj).resolve_right hdet]
    simp
  -- the curves run along the axes of the embedding
  have hU : {w | ofAngles (h w) = e w ∧ ContinuousAt h w} ∈ 𝓝 (0 : ℂ) :=
    hhe.and hh.eventually_continuousAt
  obtain ⟨δ, hδ, hδt⟩ : ∃ δ > (0 : ℝ), ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < δ →
      ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c > (0 : ℝ), ∃ d > (0 : ℝ),
        p t = e ⟨a, 0⟩ ∧ p.symm t = e ⟨-b, 0⟩ ∧ q t = e ⟨0, c⟩ ∧ q.symm t = e ⟨0, -d⟩ := by
    obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hloc)
    refine ⟨δ, hδ, fun t ht htδ => h1 ?_ ht⟩
    rw [Subtype.dist_eq, Icc.coe_zero, dist_zero_right, Real.norm_of_nonneg ht.le]
    exact htδ
  have haxis : ∀ᶠ s : ℝ in 𝓝[≠] 0, ∃ r : ℝ, 0 < s * r ∧ ofAngles (P s) = e ⟨r, 0⟩ ∧
      ∃ r' : ℝ, 0 < s * r' ∧ ofAngles (Q s) = e ⟨0, r'⟩ := by
    have hball : ball (0 : ℝ) (2 * Real.pi * min δ 1) ∈ 𝓝 (0 : ℝ) :=
      ball_mem_nhds _ (mul_pos hpi (lt_min hδ one_pos))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hball] with s hs0 hs
    rw [mem_ball_zero_iff, Real.norm_eq_abs, ← div_lt_iff₀' hpi] at hs
    have ht0 : 0 < |s| / (2 * Real.pi) := div_pos (abs_pos.2 hs0) hpi
    let t : I := ⟨|s| / (2 * Real.pi), ht0.le, (hs.trans_le (min_le_right _ _)).le⟩
    obtain ⟨a, ha, b, hb, c, hc, d, hd, h1, h2, h3, h4⟩ :=
      hδt t ht0 (hs.trans_le (min_le_left _ _))
    have hts : 2 * Real.pi * (t : ℝ) = |s| := mul_div_cancel₀ _ hpi.ne'
    rcases lt_or_gt_of_ne hs0 with hneg | hpos
    · have hexp : Circle.exp s = Circle.exp (2 * Real.pi * (σ t : I)) := by
        refine Circle.exp_eq_exp.2 ⟨-1, ?_⟩
        rw [unitInterval.coe_symm_eq, mul_sub, hts, abs_of_neg hneg]
        push_cast
        ring
      exact ⟨-b, mul_pos_of_neg_of_neg hneg (neg_neg_of_pos hb), (hPp s _ hexp).trans h2, -d,
        mul_pos_of_neg_of_neg hneg (neg_neg_of_pos hd), (hQq s _ hexp).trans h4⟩
    · have hexp : Circle.exp s = Circle.exp (2 * Real.pi * t) := by rw [hts, abs_of_pos hpos]
      exact ⟨a, mul_pos hpos ha, (hPp s _ hexp).trans h1, c, mul_pos hpos hc,
        (hQq s _ hexp).trans h3⟩
  have : (0 : ℝ) < (k : ℝ) * l' - l * k' := det_pos_of_crossing hP hQ hPm hQn hP0 hQ0 h0 hU
    (fun w hw => hw.2.continuousWithinAt)
    (fun w hw w' hw' hww => he.injective (by rw [← hw.1, ← hw'.1, hww])) hh
    (u := fun s => E.symm (ofAngles (P s))) (v := fun s => E.symm (ofAngles (Q s))) hu0 hv0 hu hv huP
    hvQ
    (haxis.mono fun s ⟨r, hr, h1, _⟩ => by
      simp only [h1, hEe]
      exact ⟨trivial, hr⟩)
    (haxis.mono fun s ⟨_, _, _, r, hr, h1⟩ => by
      simp only [h1, hEe]
      exact ⟨trivial, hr⟩)
    (by
      show (k : ℝ) * l' - l * k' ≠ 0
      exact_mod_cast hdet)
  exact_mod_cast this

end Published2.PlaneTurns
