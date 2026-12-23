/-
A uniform bound of the forms of the pairs of edges along a family of pictures of Morse knots.
-/
import Canon.Lemmas.Kontsevich.Invariance.Family

/-!
# A uniform bound of the forms along a family of pictures

Along a family of pictures of Morse knots over a compact interval of times, the form of a pair
of edges is bounded by a constant times the weights of the two edges, plus a constant over the
distance to a critical point that the two edges share.

The proof is local: near every point of the plane of times and heights there is such a bound,
and a compact rectangle contains all heights of an edge.  Near a point inside the heights of
both edges everything is continuous.  Near an end of an edge the chart at the critical point
presents the position as a smooth function of the square root of the distance to the critical
level; this bounds the slope by the weight and shows that the position has a limit, the
critical point.  The limits of two edges differ unless the two edges meet at the critical point,
and there the mean value inequality bounds the distance of the two edges from below by a
multiple of the square root.

## Main results

* `PictureFamily.IsMorseLikeOn.exists_form_bound`: the uniform bound.
-/

open scoped ContDiff Topology

open Set Filter

noncomputable section

namespace Kontsevich

namespace Invariance

/-! ### Analysis: partial derivatives, charts in the square root, compactness -/

/-- A function that is smooth on an open set of the plane has a derivative in its second
variable, the value of its differential on the second basis vector. -/
theorem hasDerivAt_snd_of_contDiffOn {g : ℝ → ℝ → ℂ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2) U) {p : ℝ × ℝ} (hp : p ∈ U) :
    HasDerivAt (g p.1) (fderiv ℝ (fun q : ℝ × ℝ => g q.1 q.2) p (0, 1)) p.2 := by
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => g q.1 q.2) p :=
    (hg.differentiableOn (by simp) p hp).differentiableAt (hU.mem_nhds hp)
  have h1 : HasDerivAt (fun t : ℝ => (p.1, t)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact hd.hasFDerivAt.comp_hasDerivAt p.2 h1

/-- The derivative in the second variable of a function that is smooth on an open set of the
plane is continuous on this set. -/
theorem continuousOn_deriv_snd_of_contDiffOn {g : ℝ → ℝ → ℂ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2) U) :
    ContinuousOn (fun p : ℝ × ℝ => deriv (g p.1) p.2) U := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => g q.1 q.2) p (0, 1)) U :=
    (hg.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  exact h1.congr fun p hp => (hasDerivAt_snd_of_contDiffOn hU hg hp).deriv

/-- On the side of a level given by a sign, the distance to the level is the signed
difference. -/
theorem abs_eq_sign_mul {s x : ℝ} (hs : s = 1 ∨ s = -1) (hx : 0 < s * x) : |x| = s * x := by
  rcases hs with rfl | rfl
  · rw [one_mul] at hx ⊢
    exact abs_of_pos hx
  · rw [neg_one_mul] at hx ⊢
    exact abs_of_neg (neg_pos.1 hx)

/-- A property that grows with a constant and holds near every point of a compact set with some
constant holds on the whole compact set with one positive constant. -/
theorem exists_pos_forall_mem_of_eventually {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {P : ℝ → X → Prop} (hmono : ∀ C C' x, C ≤ C' → P C x → P C' x)
    (hloc : ∀ x ∈ K, ∃ C, ∀ᶠ y in 𝓝 x, P C y) : ∃ C, 0 < C ∧ ∀ x ∈ K, P C x := by
  refine hK.induction_on (p := fun S => ∃ C, 0 < C ∧ ∀ x ∈ S, P C x)
    ⟨1, one_pos, fun x hx => absurd hx (notMem_empty x)⟩ ?_ ?_ ?_
  · rintro s t hst ⟨C, hC, h⟩
    exact ⟨C, hC, fun x hx => h x (hst hx)⟩
  · rintro s t ⟨C₁, hC₁, h₁⟩ ⟨C₂, -, h₂⟩
    refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun x hx => ?_⟩
    rcases hx with hx | hx
    · exact hmono _ _ x (le_max_left _ _) (h₁ x hx)
    · exact hmono _ _ x (le_max_right _ _) (h₂ x hx)
  · intro x hx
    obtain ⟨C, hC⟩ := hloc x hx
    exact ⟨{y | P (max C 1) y},
      mem_nhdsWithin_of_mem_nhds (hC.mono fun y hy => hmono _ _ y (le_max_left _ _) hy),
      max C 1, lt_max_of_lt_right one_pos, fun y hy => hy⟩

section Chart

variable {Λ : Set ℝ} {E : ℝ → ℝ} {s δ u₀ : ℝ} {ζ φ : ℝ → ℝ → ℂ}

/-- The time and the square root of the distance of the height to a level that moves
continuously tend to the time and zero at a point of the level. -/
theorem tendsto_sqrt_abs_sub (hΛ : IsOpen Λ) (hE : ContinuousOn E Λ) (hu₀ : u₀ ∈ Λ) :
    Tendsto (fun y : ℝ × ℝ => (y.1, √|y.2 - E y.1|)) (𝓝 (u₀, E u₀)) (𝓝 (u₀, 0)) := by
  have hEc : ContinuousAt E u₀ := hE.continuousAt (hΛ.mem_nhds hu₀)
  have h1 : ContinuousAt (fun y : ℝ × ℝ => (y.1, √|y.2 - E y.1|)) (u₀, E u₀) := by
    refine continuousAt_fst.prodMk (Real.continuous_sqrt.continuousAt.comp ?_)
    exact continuous_abs.continuousAt.comp (continuousAt_snd.sub (hEc.comp continuousAt_fst))
  have h2 := h1.tendsto
  simpa using h2

/-- A function that a chart presents in the square root of the distance to a level is the chart
at this square root, on the side of the level of the chart and near the level. -/
theorem sqrt_chart_apply (hs : s = 1 ∨ s = -1)
    (hζ : ∀ u ∈ Λ, ∀ v ∈ Ioo (0 : ℝ) δ, ζ u (E u + s * v ^ 2) = φ u v) {u t : ℝ} (hu : u ∈ Λ)
    (ht : 0 < s * (t - E u)) (hv : √(s * (t - E u)) < δ) :
    ζ u t = φ u (√(s * (t - E u))) := by
  have h1 := hζ u hu (√(s * (t - E u))) ⟨Real.sqrt_pos.2 ht, hv⟩
  rw [Real.sq_sqrt ht.le] at h1
  have h2 : E u + s * (s * (t - E u)) = t := by
    rcases hs with rfl | rfl <;> ring
  rwa [h2] at h1

/-- Near a point of the level the times are times of the open set and the square root of the
distance to the level is small. -/
theorem eventually_mem_and_sqrt_lt (hΛ : IsOpen Λ) (hE : ContinuousOn E Λ) (hu₀ : u₀ ∈ Λ)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ y : ℝ × ℝ in 𝓝 (u₀, E u₀), y.1 ∈ Λ ∧ |y.1 - u₀| < r ∧ √|y.2 - E y.1| < r := by
  have h1 : (Λ ∩ Metric.ball u₀ r) ×ˢ Iio r ∈ 𝓝 ((u₀, 0) : ℝ × ℝ) :=
    prod_mem_nhds (inter_mem (hΛ.mem_nhds hu₀) (Metric.ball_mem_nhds u₀ hr)) (Iio_mem_nhds hr)
  filter_upwards [(tendsto_sqrt_abs_sub hΛ hE hu₀).eventually h1] with y hy
  exact ⟨hy.1.1, by simpa [Real.dist_eq] using hy.1.2, hy.2⟩

/-- The slope of a function that a smooth chart presents in the square root of the distance to a
level is bounded by a constant over this square root, near a point of the level. -/
theorem exists_deriv_le_of_chart (hΛ : IsOpen Λ) (hE : ContinuousOn E Λ) (hs : s = 1 ∨ s = -1)
    (hφ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => φ p.1 p.2) (Λ ×ˢ univ)) (hδ : 0 < δ)
    (hζ : ∀ u ∈ Λ, ∀ v ∈ Ioo (0 : ℝ) δ, ζ u (E u + s * v ^ 2) = φ u v) (hu₀ : u₀ ∈ Λ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ y : ℝ × ℝ in 𝓝 (u₀, E u₀), 0 < s * (y.2 - E y.1) →
      ‖deriv (ζ y.1) y.2‖ ≤ D * (√|y.2 - E y.1|)⁻¹ := by
  have hU : IsOpen (Λ ×ˢ (univ : Set ℝ)) := hΛ.prod isOpen_univ
  have hdc : ContinuousAt (fun p : ℝ × ℝ => deriv (φ p.1) p.2) (u₀, 0) :=
    (continuousOn_deriv_snd_of_contDiffOn hU hφ).continuousAt (hU.mem_nhds ⟨hu₀, mem_univ _⟩)
  have h1 : ∀ᶠ y : ℝ × ℝ in 𝓝 (u₀, E u₀),
      ‖deriv (φ y.1) (√|y.2 - E y.1|)‖ < ‖deriv (φ u₀) 0‖ + 1 :=
    (hdc.norm.tendsto.comp (tendsto_sqrt_abs_sub hΛ hE hu₀)).eventually_lt_const (lt_add_one _)
  refine ⟨‖deriv (φ u₀) 0‖ + 1, by positivity, ?_⟩
  filter_upwards [h1, eventually_mem_and_sqrt_lt hΛ hE hu₀ hδ] with y hy1 hy2 hpos
  obtain ⟨u, t⟩ := y
  simp only at hy1 hy2 hpos ⊢
  rw [abs_eq_sign_mul hs hpos] at hy1 hy2 ⊢
  have hv0 : 0 < √(s * (t - E u)) := Real.sqrt_pos.2 hpos
  have heq : ζ u =ᶠ[𝓝 t] fun t' => φ u (√(s * (t' - E u))) := by
    have hc : ContinuousAt (fun t' : ℝ => s * (t' - E u)) t := by fun_prop
    have e1 : ∀ᶠ t' in 𝓝 t, 0 < s * (t' - E u) := hc.eventually (Ioi_mem_nhds hpos)
    have e2 : ∀ᶠ t' in 𝓝 t, √(s * (t' - E u)) < δ :=
      (Real.continuous_sqrt.continuousAt.comp hc).eventually (Iio_mem_nhds hy2.2.2)
    filter_upwards [e1, e2] with t' h1' h2'
    exact sqrt_chart_apply hs hζ hy2.1 h1' h2'
  have hder : HasDerivAt (fun t' => φ u (√(s * (t' - E u))))
      ((s * 1 / (2 * √(s * (t - E u)))) • deriv (φ u) (√(s * (t - E u)))) t := by
    have hin : HasDerivAt (fun t' : ℝ => √(s * (t' - E u))) (s * 1 / (2 * √(s * (t - E u)))) t :=
      (((hasDerivAt_id' t).sub_const (E u)).const_mul s).sqrt hpos.ne'
    have hout : HasDerivAt (φ u) (deriv (φ u) (√(s * (t - E u)))) (√(s * (t - E u))) :=
      (hasDerivAt_snd_of_contDiffOn hU hφ (p := (u, √(s * (t - E u))))
        ⟨hy2.1, mem_univ _⟩).differentiableAt.hasDerivAt
    exact hout.scomp t hin
  have hs1 : |s| = 1 := by
    rcases hs with rfl | rfl <;> simp
  have h3 : |s * 1 / (2 * √(s * (t - E u)))| ≤ (√(s * (t - E u)))⁻¹ := by
    rw [mul_one, abs_div, hs1, abs_of_pos (by positivity), one_div]
    exact inv_anti₀ hv0 (by linarith)
  rw [heq.deriv_eq, hder.deriv, norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul hy1.le h3 (abs_nonneg _) (by positivity)

/-- A function that a smooth chart presents in the square root of the distance to a level tends
to the value of the chart at zero, at a point of the level and from the side of the chart. -/
theorem tendsto_of_chart (hΛ : IsOpen Λ) (hE : ContinuousOn E Λ) (hs : s = 1 ∨ s = -1)
    (hφ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => φ p.1 p.2) (Λ ×ˢ univ)) (hδ : 0 < δ)
    (hζ : ∀ u ∈ Λ, ∀ v ∈ Ioo (0 : ℝ) δ, ζ u (E u + s * v ^ 2) = φ u v) (hu₀ : u₀ ∈ Λ) :
    Tendsto (fun y : ℝ × ℝ => ζ y.1 y.2) (𝓝[{y | 0 < s * (y.2 - E y.1)}] (u₀, E u₀))
      (𝓝 (φ u₀ 0)) := by
  have hU : IsOpen (Λ ×ˢ (univ : Set ℝ)) := hΛ.prod isOpen_univ
  have hc : ContinuousAt (fun p : ℝ × ℝ => φ p.1 p.2) (u₀, 0) :=
    hφ.continuousOn.continuousAt (hU.mem_nhds ⟨hu₀, mem_univ _⟩)
  have h1 : Tendsto (fun y : ℝ × ℝ => φ y.1 (√|y.2 - E y.1|)) (𝓝 (u₀, E u₀)) (𝓝 (φ u₀ 0)) :=
    hc.tendsto.comp (tendsto_sqrt_abs_sub hΛ hE hu₀)
  refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
  rw [EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [eventually_mem_and_sqrt_lt hΛ hE hu₀ hδ] with y hy hpos
  rw [abs_eq_sign_mul hs hpos] at hy ⊢
  exact (sqrt_chart_apply hs hζ hy.1 hpos hy.2.2).symm

/-- Two functions that one smooth chart with nonzero velocity presents in the two square roots
of the distance to a level are apart by at least a constant times the square root, near a point
of the level. -/
theorem exists_le_norm_sub_of_chart (hΛ : IsOpen Λ) (hE : ContinuousOn E Λ)
    (hs : s = 1 ∨ s = -1) {g : ℝ → ℝ → ℂ}
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2) (Λ ×ˢ univ)) (hδ : 0 < δ)
    {ζ₁ ζ₂ : ℝ → ℝ → ℂ}
    (hζ : ∀ u ∈ Λ, ∀ v ∈ Ioo (0 : ℝ) δ,
      ζ₁ u (E u + s * v ^ 2) = g u (-v) ∧ ζ₂ u (E u + s * v ^ 2) = g u v)
    (hu₀ : u₀ ∈ Λ) (hd : deriv (g u₀) 0 ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℝ × ℝ in 𝓝 (u₀, E u₀), 0 < s * (y.2 - E y.1) →
      c * √|y.2 - E y.1| ≤ ‖ζ₁ y.1 y.2 - ζ₂ y.1 y.2‖ := by
  have hU : IsOpen (Λ ×ˢ (univ : Set ℝ)) := hΛ.prod isOpen_univ
  have hA0 : 0 < ‖deriv (g u₀) 0‖ := norm_pos_iff.2 hd
  have hdc : ContinuousAt (fun p : ℝ × ℝ => deriv (g p.1) p.2) (u₀, 0) :=
    (continuousOn_deriv_snd_of_contDiffOn hU hg).continuousAt (hU.mem_nhds ⟨hu₀, mem_univ _⟩)
  have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, 0),
      p.1 ∈ Λ ∧ dist (deriv (g p.1) p.2) (deriv (g u₀) 0) < ‖deriv (g u₀) 0‖ / 2 :=
    (continuousAt_fst.eventually (hΛ.mem_nhds hu₀)).and
      (hdc.eventually (Metric.ball_mem_nhds _ (half_pos hA0)))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h1
  have key : ∀ u v : ℝ, |u - u₀| < r → 0 < v → v < r →
      ‖deriv (g u₀) 0‖ * v ≤ ‖g u v - g u (-v)‖ := by
    intro u v hu hv0 hvr
    have hmem : ∀ x ∈ Ioo (-r) r,
        u ∈ Λ ∧ dist (deriv (g u) x) (deriv (g u₀) 0) < ‖deriv (g u₀) 0‖ / 2 := by
      intro x hx
      refine hball (y := (u, x)) ?_
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt hu (abs_lt.2 hx)
    have huΛ : u ∈ Λ := (hmem 0 ⟨by linarith, by linarith⟩).1
    have hψ : ∀ x : ℝ, HasDerivAt (fun x : ℝ => g u x - x • deriv (g u₀) 0)
        (deriv (g u) x - deriv (g u₀) 0) x := by
      intro x
      have hdx : HasDerivAt (g u) (deriv (g u) x) x :=
        (hasDerivAt_snd_of_contDiffOn hU hg (p := (u, x))
          ⟨huΛ, mem_univ _⟩).differentiableAt.hasDerivAt
      have h := hdx.sub ((hasDerivAt_id' x).smul_const (deriv (g u₀) 0))
      rw [one_smul] at h
      exact h
    have hmv := (convex_Ioo (-r) r).norm_image_sub_le_of_norm_deriv_le
      (f := fun x : ℝ => g u x - x • deriv (g u₀) 0) (C := ‖deriv (g u₀) 0‖ / 2)
      (fun x _ => (hψ x).differentiableAt)
      (fun x hx => by rw [(hψ x).deriv, ← dist_eq_norm]; exact (hmem x hx).2.le)
      (x := -v) (y := v) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    have h2 : g u v - v • deriv (g u₀) 0 - (g u (-v) - -v • deriv (g u₀) 0) =
        g u v - g u (-v) - (2 * v) • deriv (g u₀) 0 := by
      rw [neg_smul, two_mul, add_smul]
      abel
    have h3 : ‖v - -v‖ = 2 * v := by
      rw [sub_neg_eq_add, Real.norm_eq_abs, abs_of_pos (by linarith)]
      ring
    have h4 : ‖(2 * v) • deriv (g u₀) 0‖ = 2 * v * ‖deriv (g u₀) 0‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have h5 := norm_sub_norm_le ((2 * v) • deriv (g u₀) 0) (g u v - g u (-v))
    rw [h2, h3] at hmv
    rw [norm_sub_rev ((2 * v) • deriv (g u₀) 0) (g u v - g u (-v)), h4] at h5
    linarith
  refine ⟨‖deriv (g u₀) 0‖, hA0, ?_⟩
  filter_upwards [eventually_mem_and_sqrt_lt hΛ hE hu₀ (lt_min hδ hr)] with y hy hpos
  obtain ⟨hyΛ, hyr, hyv⟩ := hy
  rw [abs_eq_sign_mul hs hpos] at hyv ⊢
  have hvδ : √(s * (y.2 - E y.1)) < δ := lt_of_lt_of_le hyv (min_le_left _ _)
  rw [sqrt_chart_apply (φ := fun u v => g u (-v)) hs (fun u hu v hv => (hζ u hu v hv).1) hyΛ
      hpos hvδ,
    sqrt_chart_apply (φ := g) hs (fun u hu v hv => (hζ u hu v hv).2) hyΛ hpos hvδ, norm_sub_rev]
  exact key _ _ (lt_of_lt_of_le hyr (min_le_right _ _)) (Real.sqrt_pos.2 hpos)
    (lt_of_lt_of_le hyv (min_le_right _ _))

end Chart

/-! ### The two edges at a critical point -/

section Tip

variable {F : PictureFamily} {Λ : Set ℝ}

/-- The height at the distance `v ^ 2` from a critical point is its level plus or minus
`v ^ 2`. -/
theorem PictureFamily.tipHeight_eq (F : PictureFamily) (p : Fin F.c) (u v : ℝ) :
    (F.pic u).tipHeight p v =
      (F.pic u).tipLevel p + (if F.up p then (-1 : ℝ) else 1) * v ^ 2 := by
  cases hup : F.up p
  · simp only [Picture.tipHeight, Picture.tipLevel, PictureFamily.pic, hup, Bool.false_eq_true,
      if_false]
    ring
  · simp only [Picture.tipHeight, Picture.tipLevel, PictureFamily.pic, hup, if_true]
    ring

/-- The level of a critical point is the upper end of each of its two edges at a maximum and
the lower end at a minimum. -/
theorem PictureFamily.IsMorseLikeOn.tipLevel_eq (h : F.IsMorseLikeOn Λ) {p e : Fin F.c}
    (he : e = p ∨ e = finRotate F.c p) {u : ℝ} (hu : u ∈ Λ) :
    (F.pic u).tipLevel p = if F.up p then F.hi e u else F.lo e u := by
  rcases he with rfl | rfl
  · rfl
  · cases hup : F.up p
    · simp only [Picture.tipLevel, PictureFamily.pic, hup, Bool.false_eq_true, if_false]
      exact (h.lo_succ u hu p hup).symm
    · simp only [Picture.tipLevel, PictureFamily.pic, hup, if_true]
      exact (h.hi_succ u hu p hup).symm

/-- Every edge has a maximum at one end and a minimum at the other. -/
theorem PictureFamily.IsMorseLikeOn.exists_tip (h : F.IsMorseLikeOn Λ) (e : Fin F.c) (b : Bool) :
    ∃ p, (e = p ∨ e = finRotate F.c p) ∧ F.up p = b := by
  by_cases hb : F.up e = b
  · exact ⟨e, Or.inl rfl, hb⟩
  · refine ⟨(finRotate F.c).symm e, Or.inr (Equiv.apply_symm_apply _ _).symm, ?_⟩
    have h1 := h.up_succ ((finRotate F.c).symm e)
    rw [Equiv.apply_symm_apply] at h1
    cases hq : F.up ((finRotate F.c).symm e) <;> cases b <;> simp_all

/-- The levels of the critical points move continuously. -/
theorem PictureFamily.IsMorseLikeOn.continuousOn_tipLevel (h : F.IsMorseLikeOn Λ)
    (p : Fin F.c) : ContinuousOn (fun u => (F.pic u).tipLevel p) Λ := by
  cases hup : F.up p
  · simpa only [Picture.tipLevel, PictureFamily.pic, hup, Bool.false_eq_true, if_false] using
      (h.smooth_lo p).continuousOn
  · simpa only [Picture.tipLevel, PictureFamily.pic, hup, if_true] using
      (h.smooth_hi p).continuousOn

/-- The heights of an edge are on the side of its critical points on which the charts live. -/
theorem PictureFamily.IsMorseLikeOn.tip_side (h : F.IsMorseLikeOn Λ) {p e : Fin F.c}
    (he : e = p ∨ e = finRotate F.c p) {u t : ℝ} (hu : u ∈ Λ) (ht : (F.pic u).Alive e t) :
    0 < (if F.up p then (-1 : ℝ) else 1) * (t - (F.pic u).tipLevel p) := by
  rw [h.tipLevel_eq he hu]
  change F.lo e u < t ∧ t < F.hi e u at ht
  cases hup : F.up p
  · simp only [Bool.false_eq_true, if_false]
    linarith [ht.1]
  · simp only [if_true]
    linarith [ht.2]

/-- The level of a critical point is not a height of its two edges. -/
theorem PictureFamily.IsMorseLikeOn.not_alive_tipLevel (h : F.IsMorseLikeOn Λ) {p e : Fin F.c}
    (he : e = p ∨ e = finRotate F.c p) {u : ℝ} (hu : u ∈ Λ) :
    ¬(F.pic u).Alive e ((F.pic u).tipLevel p) := by
  intro ha
  have h1 := h.tip_side he hu ha
  rw [sub_self, mul_zero] at h1
  exact lt_irrefl _ h1

/-- The inverse square root of the distance to a critical point of an edge is at most the
weight of the edge. -/
theorem PictureFamily.IsMorseLikeOn.inv_sqrt_le_edgeWeight (h : F.IsMorseLikeOn Λ)
    {p e : Fin F.c} (he : e = p ∨ e = finRotate F.c p) {u t : ℝ} (hu : u ∈ Λ)
    (ht : (F.pic u).Alive e t) :
    (√|t - (F.pic u).tipLevel p|)⁻¹ ≤ (F.pic u).edgeWeight e t := by
  rw [h.tipLevel_eq he hu]
  change F.lo e u < t ∧ t < F.hi e u at ht
  change _ ≤ (√(t - F.lo e u))⁻¹ + (√(F.hi e u - t))⁻¹
  cases hup : F.up p
  · rw [if_neg Bool.false_ne_true, abs_of_pos (by linarith [ht.1])]
    exact le_add_of_nonneg_right (inv_nonneg.2 (Real.sqrt_nonneg _))
  · rw [if_pos rfl, abs_of_neg (by linarith [ht.2]), neg_sub]
    exact le_add_of_nonneg_left (inv_nonneg.2 (Real.sqrt_nonneg _))

/-- The chart at a critical point presents each of its two edges in the square root of the
distance to the critical level, up to the sign of the variable of the chart. -/
theorem PictureFamily.exists_chart_sign {p e : Fin F.c} (he : e = p ∨ e = finRotate F.c p)
    {g : ℝ → ℝ → ℂ} {δ : ℝ}
    (hch : ∀ u ∈ Λ, ∀ v ∈ Ioo (0 : ℝ) δ, F.pos p u ((F.pic u).tipHeight p v) = g u (-v) ∧
      F.pos (finRotate F.c p) u ((F.pic u).tipHeight p v) = g u v) :
    ∃ σ : ℝ, ∀ u ∈ Λ, ∀ v ∈ Ioo (0 : ℝ) δ,
      F.pos e u ((F.pic u).tipLevel p + (if F.up p then (-1 : ℝ) else 1) * v ^ 2) =
        g u (σ * v) := by
  rcases he with rfl | rfl
  · exact ⟨-1, fun u hu v hv => by rw [← F.tipHeight_eq, (hch u hu v hv).1, neg_one_mul]⟩
  · exact ⟨1, fun u hu v hv => by rw [← F.tipHeight_eq, (hch u hu v hv).2, one_mul]⟩

/-- Near its critical point an edge tends to the critical point, and its slope is at most a
constant over the square root of the distance to the critical level. -/
theorem PictureFamily.IsMorseLikeOn.exists_end_data (hΛ : IsOpen Λ) (h : F.IsMorseLikeOn Λ)
    {p e : Fin F.c} (he : e = p ∨ e = finRotate F.c p) {g : ℝ → ℝ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hg : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => g q.1 q.2) (Λ ×ˢ univ))
    (hch : ∀ u ∈ Λ, ∀ v ∈ Ioo (0 : ℝ) δ, F.pos p u ((F.pic u).tipHeight p v) = g u (-v) ∧
      F.pos (finRotate F.c p) u ((F.pic u).tipHeight p v) = g u v)
    {u₀ : ℝ} (hu₀ : u₀ ∈ Λ) :
    Tendsto (fun y : ℝ × ℝ => F.pos e y.1 y.2)
        (𝓝[{y | (F.pic y.1).Alive e y.2}] (u₀, (F.pic u₀).tipLevel p)) (𝓝 (g u₀ 0)) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ y : ℝ × ℝ in 𝓝 (u₀, (F.pic u₀).tipLevel p),
        (F.pic y.1).Alive e y.2 →
        ‖deriv (F.pos e y.1) y.2‖ ≤ D * (√|y.2 - (F.pic y.1).tipLevel p|)⁻¹ := by
  obtain ⟨σ, hσ⟩ := PictureFamily.exists_chart_sign he hch
  have hs : (if F.up p then (-1 : ℝ) else 1) = 1 ∨ (if F.up p then (-1 : ℝ) else 1) = -1 := by
    split <;> simp
  have hE := h.continuousOn_tipLevel p
  have hφ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => g q.1 (σ * q.2)) (Λ ×ˢ univ) :=
    hg.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contDiffOn
      fun q hq => ⟨hq.1, mem_univ _⟩
  have hΛev : ∀ᶠ y : ℝ × ℝ in 𝓝 (u₀, (F.pic u₀).tipLevel p), y.1 ∈ Λ :=
    continuousAt_fst.eventually (hΛ.mem_nhds hu₀)
  constructor
  · have h1 := tendsto_of_chart hΛ hE hs hφ hδ hσ hu₀
    rw [mul_zero] at h1
    refine h1.mono_left (nhdsWithin_le_iff.2 (eventually_nhdsWithin_iff.2 ?_))
    filter_upwards [hΛev] with y hy hya
    exact h.tip_side he hy hya
  · obtain ⟨D, hD, hev⟩ := exists_deriv_le_of_chart hΛ hE hs hφ hδ hσ hu₀
    refine ⟨D, hD, ?_⟩
    filter_upwards [hev, hΛev] with y hy hyΛ hya
    exact hy (h.tip_side he hyΛ hya)

/-- Near their critical point the sum of the slopes of the two edges at a critical point is at
most a constant over the distance to the critical level times the distance of the two edges. -/
theorem PictureFamily.IsMorseLikeOn.exists_tip_bound (hΛ : IsOpen Λ) (h : F.IsMorseLikeOn Λ)
    (p : Fin F.c) {u₀ : ℝ} (hu₀ : u₀ ∈ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y : ℝ × ℝ in 𝓝 (u₀, (F.pic u₀).tipLevel p),
      (F.pic y.1).Alive p y.2 → (F.pic y.1).Alive (finRotate F.c p) y.2 →
      ‖deriv (F.pos p y.1) y.2‖ + ‖deriv (F.pos (finRotate F.c p) y.1) y.2‖ ≤
        C / |y.2 - (F.pic y.1).tipLevel p| *
          ‖F.pos p y.1 y.2 - F.pos (finRotate F.c p) y.1 y.2‖ := by
  obtain ⟨f, δ, hδ, hf, -, -⟩ := h.tips
  have hch := fun u hu => ((hf p).2 u hu).2.2
  obtain ⟨-, D₁, hD₁, hev₁⟩ := h.exists_end_data hΛ (Or.inl rfl) hδ (hf p).1 hch hu₀
  obtain ⟨-, D₂, hD₂, hev₂⟩ := h.exists_end_data hΛ (Or.inr rfl) hδ (hf p).1 hch hu₀
  have hs : (if F.up p then (-1 : ℝ) else 1) = 1 ∨ (if F.up p then (-1 : ℝ) else 1) = -1 := by
    split <;> simp
  obtain ⟨c, hc, hev₃⟩ := exists_le_norm_sub_of_chart hΛ (h.continuousOn_tipLevel p) hs
    (hf p).1 hδ (fun u hu v hv => by rw [← F.tipHeight_eq]; exact hch u hu v hv) hu₀
    ((hf p).2 u₀ hu₀).1
  have hΛev : ∀ᶠ y : ℝ × ℝ in 𝓝 (u₀, (F.pic u₀).tipLevel p), y.1 ∈ Λ :=
    continuousAt_fst.eventually (hΛ.mem_nhds hu₀)
  refine ⟨(D₁ + D₂) / c, by positivity, ?_⟩
  filter_upwards [hev₁, hev₂, hev₃, hΛev] with y h1 h2 h3 hyΛ ha₁ ha₂
  have hpos := h.tip_side (Or.inl rfl) hyΛ ha₁
  have hd : 0 < |y.2 - (F.pic y.1).tipLevel p| := by
    rw [abs_eq_sign_mul hs hpos]
    exact hpos
  have hv : 0 < √|y.2 - (F.pic y.1).tipLevel p| := Real.sqrt_pos.2 hd
  have key : D₁ * (√|y.2 - (F.pic y.1).tipLevel p|)⁻¹ +
      D₂ * (√|y.2 - (F.pic y.1).tipLevel p|)⁻¹ =
      (D₁ + D₂) / c / (√|y.2 - (F.pic y.1).tipLevel p| * √|y.2 - (F.pic y.1).tipLevel p|) *
        (c * √|y.2 - (F.pic y.1).tipLevel p|) := by
    field_simp
  rw [Real.mul_self_sqrt hd.le] at key
  calc ‖deriv (F.pos p y.1) y.2‖ + ‖deriv (F.pos (finRotate F.c p) y.1) y.2‖
      ≤ D₁ * (√|y.2 - (F.pic y.1).tipLevel p|)⁻¹ +
        D₂ * (√|y.2 - (F.pic y.1).tipLevel p|)⁻¹ := add_le_add (h1 ha₁) (h2 ha₂)
    _ = (D₁ + D₂) / c / |y.2 - (F.pic y.1).tipLevel p| *
        (c * √|y.2 - (F.pic y.1).tipLevel p|) := key
    _ ≤ (D₁ + D₂) / c / |y.2 - (F.pic y.1).tipLevel p| *
        ‖F.pos p y.1 y.2 - F.pos (finRotate F.c p) y.1 y.2‖ :=
      mul_le_mul_of_nonneg_left (h3 hpos) (by positivity)

/-! ### The local bound and the uniform bound -/

/-- The times of the open set and the heights of an edge form an open set of the plane. -/
theorem PictureFamily.IsMorseLikeOn.isOpen_alive (hΛ : IsOpen Λ) (h : F.IsMorseLikeOn Λ)
    (e : Fin F.c) : IsOpen {p : ℝ × ℝ | p.1 ∈ Λ ∧ F.lo e p.1 < p.2 ∧ p.2 < F.hi e p.1} := by
  have hU : IsOpen (Λ ×ˢ (univ : Set ℝ)) := hΛ.prod isOpen_univ
  have h1 : ContinuousOn (fun p : ℝ × ℝ => p.2 - F.lo e p.1) (Λ ×ˢ univ) :=
    continuousOn_snd.sub ((h.smooth_lo e).continuousOn.comp continuousOn_fst fun p hp => hp.1)
  have h2 : ContinuousOn (fun p : ℝ × ℝ => F.hi e p.1 - p.2) (Λ ×ˢ univ) :=
    ((h.smooth_hi e).continuousOn.comp continuousOn_fst fun p hp => hp.1).sub continuousOn_snd
  convert (h1.isOpen_inter_preimage hU (isOpen_Ioi (a := 0))).inter
    (h2.isOpen_inter_preimage hU (isOpen_Ioi (a := 0))) using 1
  ext p
  simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true, mem_preimage, mem_Ioi,
    sub_pos]
  tauto

/-- Near a point outside the closed interval of the heights of an edge, no height is a height
of the edge. -/
theorem PictureFamily.IsMorseLikeOn.eventually_not_alive (hΛ : IsOpen Λ)
    (h : F.IsMorseLikeOn Λ) (e : Fin F.c) {u₀ t₀ : ℝ} (hu₀ : u₀ ∈ Λ)
    (ht₀ : ¬(F.lo e u₀ ≤ t₀ ∧ t₀ ≤ F.hi e u₀)) :
    ∀ᶠ y : ℝ × ℝ in 𝓝 (u₀, t₀), ¬(F.pic y.1).Alive e y.2 := by
  have hlo : ContinuousAt (fun y : ℝ × ℝ => F.lo e y.1) (u₀, t₀) :=
    ((h.smooth_lo e).continuousOn.continuousAt (hΛ.mem_nhds hu₀)).comp continuousAt_fst
  have hhi : ContinuousAt (fun y : ℝ × ℝ => F.hi e y.1) (u₀, t₀) :=
    ((h.smooth_hi e).continuousOn.continuousAt (hΛ.mem_nhds hu₀)).comp continuousAt_fst
  rcases not_and_or.1 ht₀ with h1 | h1
  · exact (continuousAt_snd.eventually_lt hlo (not_le.1 h1)).mono fun y hy ha =>
      lt_asymm hy ha.1
  · exact (hhi.eventually_lt continuousAt_snd (not_le.1 h1)).mono fun y hy ha =>
      lt_asymm hy ha.2

/-- Near a point inside its heights an edge is continuous and its slope is at most a constant
times its weight. -/
theorem PictureFamily.IsMorseLikeOn.exists_interior_data (hΛ : IsOpen Λ)
    (h : F.IsMorseLikeOn Λ) (e : Fin F.c) {u₀ t₀ : ℝ} (hu₀ : u₀ ∈ Λ)
    (ha : (F.pic u₀).Alive e t₀) :
    Tendsto (fun y : ℝ × ℝ => F.pos e y.1 y.2) (𝓝 (u₀, t₀)) (𝓝 (F.pos e u₀ t₀)) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ y : ℝ × ℝ in 𝓝 (u₀, t₀), (F.pic y.1).Alive e y.2 →
        ‖deriv (F.pos e y.1) y.2‖ ≤ D * (F.pic y.1).edgeWeight e y.2 := by
  have hU := h.isOpen_alive hΛ e
  have hx : ((u₀, t₀) : ℝ × ℝ) ∈ {p : ℝ × ℝ | p.1 ∈ Λ ∧ F.lo e p.1 < p.2 ∧ p.2 < F.hi e p.1} :=
    ⟨hu₀, ha.1, ha.2⟩
  refine ⟨((h.smooth e).continuousOn.continuousAt (hU.mem_nhds hx)).tendsto, ?_⟩
  have hdc : ContinuousAt (fun y : ℝ × ℝ => deriv (F.pos e y.1) y.2) (u₀, t₀) :=
    (continuousOn_deriv_snd_of_contDiffOn hU (h.smooth e)).continuousAt (hU.mem_nhds hx)
  have h1 : ∀ᶠ y : ℝ × ℝ in 𝓝 (u₀, t₀),
      ‖deriv (F.pos e y.1) y.2‖ < ‖deriv (F.pos e u₀) t₀‖ + 1 :=
    hdc.norm.tendsto.eventually_lt_const (lt_add_one _)
  have hc : ContinuousAt (fun y : ℝ × ℝ => y.2 - F.lo e y.1) (u₀, t₀) :=
    continuousAt_snd.sub
      (((h.smooth_lo e).continuousOn.continuousAt (hΛ.mem_nhds hu₀)).comp continuousAt_fst)
  have h2 : ∀ᶠ y : ℝ × ℝ in 𝓝 (u₀, t₀), y.2 - F.lo e y.1 < t₀ - F.lo e u₀ + 1 :=
    hc.tendsto.eventually_lt_const (lt_add_one _)
  have hR : 0 < t₀ - F.lo e u₀ + 1 := by
    have h3 : F.lo e u₀ < t₀ := ha.1
    linarith
  refine ⟨(‖deriv (F.pos e u₀) t₀‖ + 1) * √(t₀ - F.lo e u₀ + 1), by positivity, ?_⟩
  filter_upwards [h1, h2] with y hy1 hy2 hya
  change F.lo e y.1 < y.2 ∧ y.2 < F.hi e y.1 at hya
  change _ ≤ _ * ((√(y.2 - F.lo e y.1))⁻¹ + (√(F.hi e y.1 - y.2))⁻¹)
  have h3 : (√(t₀ - F.lo e u₀ + 1))⁻¹ ≤ (√(y.2 - F.lo e y.1))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.2 (by linarith [hya.1])) (Real.sqrt_le_sqrt hy2.le)
  have h4 : 0 ≤ (√(F.hi e y.1 - y.2))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have h5 : √(t₀ - F.lo e u₀ + 1) * (√(t₀ - F.lo e u₀ + 1))⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.2 hR).ne'
  calc ‖deriv (F.pos e y.1) y.2‖ ≤ ‖deriv (F.pos e u₀) t₀‖ + 1 := hy1.le
    _ = (‖deriv (F.pos e u₀) t₀‖ + 1) * √(t₀ - F.lo e u₀ + 1) *
        (√(t₀ - F.lo e u₀ + 1))⁻¹ := by rw [mul_assoc, h5, mul_one]
    _ ≤ (‖deriv (F.pos e u₀) t₀‖ + 1) * √(t₀ - F.lo e u₀ + 1) *
        ((√(y.2 - F.lo e y.1))⁻¹ + (√(F.hi e y.1 - y.2))⁻¹) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Near a point of the closed interval of its heights an edge has a limit, and its slope is at
most a constant times its weight.  The limit is the position of the edge at a point inside its
heights, and the critical point at an end. -/
theorem PictureFamily.IsMorseLikeOn.exists_edge_data (hΛ : IsOpen Λ) (h : F.IsMorseLikeOn Λ)
    {f : Fin F.c → ℝ → ℝ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ e, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f e p.1 p.2) (Λ ×ˢ univ) ∧
      ∀ u ∈ Λ, deriv (f e u) 0 ≠ 0 ∧ δ ^ 2 < F.hi e u - F.lo e u ∧
        ∀ v ∈ Ioo (0 : ℝ) δ, F.pos e u ((F.pic u).tipHeight e v) = f e u (-v) ∧
          F.pos (finRotate F.c e) u ((F.pic u).tipHeight e v) = f e u v)
    (e : Fin F.c) {u₀ t₀ : ℝ} (hu₀ : u₀ ∈ Λ) (ht₀ : F.lo e u₀ ≤ t₀ ∧ t₀ ≤ F.hi e u₀) :
    ∃ (z : ℂ) (D : ℝ), 0 ≤ D ∧
      Tendsto (fun y : ℝ × ℝ => F.pos e y.1 y.2)
        (𝓝[{y | (F.pic y.1).Alive e y.2}] (u₀, t₀)) (𝓝 z) ∧
      (∀ᶠ y : ℝ × ℝ in 𝓝 (u₀, t₀), (F.pic y.1).Alive e y.2 →
        ‖deriv (F.pos e y.1) y.2‖ ≤ D * (F.pic y.1).edgeWeight e y.2) ∧
      (((F.pic u₀).Alive e t₀ ∧ z = F.pos e u₀ t₀) ∨
        ∃ p, (e = p ∨ e = finRotate F.c p) ∧ (F.pic u₀).tipLevel p = t₀ ∧ z = f p u₀ 0) := by
  have hΛev : ∀ᶠ y : ℝ × ℝ in 𝓝 (u₀, t₀), y.1 ∈ Λ :=
    continuousAt_fst.eventually (hΛ.mem_nhds hu₀)
  have hend : ∀ p, (e = p ∨ e = finRotate F.c p) → (F.pic u₀).tipLevel p = t₀ →
      ∃ (z : ℂ) (D : ℝ), 0 ≤ D ∧
        Tendsto (fun y : ℝ × ℝ => F.pos e y.1 y.2)
          (𝓝[{y | (F.pic y.1).Alive e y.2}] (u₀, t₀)) (𝓝 z) ∧
        (∀ᶠ y : ℝ × ℝ in 𝓝 (u₀, t₀), (F.pic y.1).Alive e y.2 →
          ‖deriv (F.pos e y.1) y.2‖ ≤ D * (F.pic y.1).edgeWeight e y.2) ∧
        (((F.pic u₀).Alive e t₀ ∧ z = F.pos e u₀ t₀) ∨
          ∃ p, (e = p ∨ e = finRotate F.c p) ∧ (F.pic u₀).tipLevel p = t₀ ∧ z = f p u₀ 0) := by
    intro p hep hpt
    obtain ⟨hlim, D, hD, hev⟩ := h.exists_end_data hΛ hep hδ (hf p).1
      (fun u hu => ((hf p).2 u hu).2.2) hu₀
    rw [hpt] at hlim hev
    refine ⟨f p u₀ 0, D, hD, hlim, ?_, Or.inr ⟨p, hep, hpt, rfl⟩⟩
    filter_upwards [hev, hΛev] with y hy hyΛ hya
    exact (hy hya).trans
      (mul_le_mul_of_nonneg_left (h.inv_sqrt_le_edgeWeight hep hyΛ hya) hD)
  rcases ht₀.1.eq_or_lt with hlo | hlo
  · obtain ⟨p, hep, hup⟩ := h.exists_tip e false
    refine hend p hep ?_
    rw [h.tipLevel_eq hep hu₀, hup, if_neg Bool.false_ne_true, hlo]
  rcases ht₀.2.eq_or_lt with hhi | hhi
  · obtain ⟨p, hep, hup⟩ := h.exists_tip e true
    refine hend p hep ?_
    rw [h.tipLevel_eq hep hu₀, hup, if_pos rfl, hhi]
  · obtain ⟨hlim, D, hD, hev⟩ := h.exists_interior_data hΛ e hu₀ ⟨hlo, hhi⟩
    exact ⟨_, D, hD, hlim.mono_left nhdsWithin_le_nhds, hev, Or.inl ⟨⟨hlo, hhi⟩, rfl⟩⟩

/-- The bound of the form of a pair of edges grows with the constant. -/
theorem PictureFamily.form_bound_mono (F : PictureFamily) (e f : Fin F.c) (u t : ℝ) {C C' : ℝ}
    (hC : C ≤ C') :
    C * ((F.pic u).edgeWeight e t + (F.pic u).edgeWeight f t)
        + (if f = finRotate F.c e then C / |t - (F.pic u).tipLevel e| else 0)
        + (if e = finRotate F.c f then C / |t - (F.pic u).tipLevel f| else 0) ≤
      C' * ((F.pic u).edgeWeight e t + (F.pic u).edgeWeight f t)
        + (if f = finRotate F.c e then C' / |t - (F.pic u).tipLevel e| else 0)
        + (if e = finRotate F.c f then C' / |t - (F.pic u).tipLevel f| else 0) := by
  have hw : ∀ g : Fin F.c, 0 ≤ (F.pic u).edgeWeight g t := fun g =>
    add_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (inv_nonneg.2 (Real.sqrt_nonneg _))
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right hC (add_nonneg (hw e) (hw f))) ?_) ?_
  · split_ifs
    · exact div_le_div_of_nonneg_right hC (abs_nonneg _)
    · exact le_rfl
  · split_ifs
    · exact div_le_div_of_nonneg_right hC (abs_nonneg _)
    · exact le_rfl

/-- Near every point of the plane of times and heights the form of a pair of edges is bounded
by a constant times the weights of the two edges, plus the constant over the distance to a
critical point that the two edges share. -/
theorem PictureFamily.IsMorseLikeOn.exists_local_form_bound (hΛ : IsOpen Λ)
    (h : F.IsMorseLikeOn Λ) {e f : Fin F.c} (hef : e ≠ f) {u₀ : ℝ} (hu₀ : u₀ ∈ Λ) (t₀ : ℝ) :
    ∃ C : ℝ, ∀ᶠ y : ℝ × ℝ in 𝓝 (u₀, t₀),
      (F.pic y.1).Alive e y.2 → (F.pic y.1).Alive f y.2 →
      ‖(F.pic y.1).form (e, f) y.2‖ ≤
        C * ((F.pic y.1).edgeWeight e y.2 + (F.pic y.1).edgeWeight f y.2)
        + (if f = finRotate F.c e then C / |y.2 - (F.pic y.1).tipLevel e| else 0)
        + (if e = finRotate F.c f then C / |y.2 - (F.pic y.1).tipLevel f| else 0) := by
  by_cases he : F.lo e u₀ ≤ t₀ ∧ t₀ ≤ F.hi e u₀
  swap
  · exact ⟨0, (h.eventually_not_alive hΛ e hu₀ he).mono fun y hy ha => absurd ha hy⟩
  by_cases hf : F.lo f u₀ ≤ t₀ ∧ t₀ ≤ F.hi f u₀
  swap
  · exact ⟨0, (h.eventually_not_alive hΛ f hu₀ hf).mono fun y hy _ ha => absurd ha hy⟩
  have hw : ∀ (y : ℝ × ℝ) (g : Fin F.c), 0 ≤ (F.pic y.1).edgeWeight g y.2 := fun y g =>
    add_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (inv_nonneg.2 (Real.sqrt_nonneg _))
  obtain ⟨g, δ, hδ, hg, hsep, htip⟩ := h.tips
  obtain ⟨ze, De, hDe, hze, hse, hce⟩ := h.exists_edge_data hΛ hδ hg e hu₀ he
  obtain ⟨zf, Df, hDf, hzf, hsf, hcf⟩ := h.exists_edge_data hΛ hδ hg f hu₀ hf
  by_cases hsh : ∃ p, (e = p ∨ e = finRotate F.c p) ∧ (f = p ∨ f = finRotate F.c p) ∧
      (F.pic u₀).tipLevel p = t₀
  · -- the two edges meet at a critical point on the level `t₀`
    obtain ⟨p, hep, hfp, rfl⟩ := hsh
    obtain ⟨C, hC, hev⟩ := h.exists_tip_bound hΛ p hu₀
    refine ⟨C, ?_⟩
    have hform : ∀ (y : ℝ × ℝ) (e' f' : Fin F.c) (B : ℝ), 0 ≤ B →
        ‖deriv (F.pos e' y.1) y.2‖ + ‖deriv (F.pos f' y.1) y.2‖ ≤
          B * ‖F.pos e' y.1 y.2 - F.pos f' y.1 y.2‖ →
        ‖(F.pic y.1).form (e', f') y.2‖ ≤ B := by
      intro y e' f' B hB hle
      change ‖(deriv (F.pos e' y.1) y.2 - deriv (F.pos f' y.1) y.2) /
        (F.pos e' y.1 y.2 - F.pos f' y.1 y.2)‖ ≤ B
      rcases eq_or_lt_of_le (norm_nonneg (F.pos e' y.1 y.2 - F.pos f' y.1 y.2)) with h0 | h0
      · rw [norm_div, ← h0, div_zero]
        exact hB
      · rw [norm_div, div_le_iff₀ h0]
        exact (norm_sub_le _ _).trans hle
    rcases hep with rfl | rfl
    · rcases hfp with rfl | rfl
      · exact absurd rfl hef
      · filter_upwards [hev] with y hy hae haf
        have h1 := hform y e (finRotate F.c e) _ (by positivity) (hy hae haf)
        rw [if_pos rfl]
        have h2 : 0 ≤ (if e = finRotate F.c (finRotate F.c e) then
            C / |y.2 - (F.pic y.1).tipLevel (finRotate F.c e)| else 0) := by
          split_ifs <;> positivity
        have h3 := mul_nonneg hC (add_nonneg (hw y e) (hw y (finRotate F.c e)))
        linarith
    · rcases hfp with rfl | hfp
      · filter_upwards [hev] with y hy hae haf
        have h0 := hy haf hae
        rw [add_comm, norm_sub_rev] at h0
        have h1 := hform y (finRotate F.c f) f _ (by positivity) h0
        rw [if_pos rfl]
        have h2 : 0 ≤ (if f = finRotate F.c (finRotate F.c f) then
            C / |y.2 - (F.pic y.1).tipLevel (finRotate F.c f)| else 0) := by
          split_ifs <;> positivity
        have h3 := mul_nonneg hC (add_nonneg (hw y (finRotate F.c f)) (hw y f))
        linarith
      · exact absurd hfp.symm hef
  · -- the limits of the two edges differ
    have hne : ze ≠ zf := by
      rcases hce with ⟨hae, rfl⟩ | ⟨p, hep, hpt, rfl⟩ <;>
        rcases hcf with ⟨haf, rfl⟩ | ⟨p', hfp', hpt', rfl⟩
      · exact h.pos_ne u₀ hu₀ e f t₀ hef hae haf
      · subst hpt'
        refine hsep u₀ hu₀ p' e ?_ ?_ hae
        · rintro rfl
          exact h.not_alive_tipLevel (Or.inl rfl) hu₀ hae
        · rintro rfl
          exact h.not_alive_tipLevel (Or.inr rfl) hu₀ hae
      · subst hpt
        refine (hsep u₀ hu₀ p f ?_ ?_ haf).symm
        · rintro rfl
          exact h.not_alive_tipLevel (Or.inl rfl) hu₀ haf
        · rintro rfl
          exact h.not_alive_tipLevel (Or.inr rfl) hu₀ haf
      · by_cases hpp : p = p'
        · subst hpp
          exact absurd ⟨p, hep, hfp', hpt⟩ hsh
        · exact htip u₀ hu₀ p p' hpp (hpt.trans hpt'.symm)
    have hsub : Tendsto (fun y : ℝ × ℝ => ‖F.pos e y.1 y.2 - F.pos f y.1 y.2‖)
        (𝓝[{y | (F.pic y.1).Alive e y.2} ∩ {y | (F.pic y.1).Alive f y.2}] (u₀, t₀))
        (𝓝 ‖ze - zf‖) :=
      ((hze.mono_left (nhdsWithin_mono _ inter_subset_left)).sub
        (hzf.mono_left (nhdsWithin_mono _ inter_subset_right))).norm
    have hc : 0 < ‖ze - zf‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hden := hsub.eventually_const_lt (half_lt_self hc)
    rw [eventually_nhdsWithin_iff] at hden
    refine ⟨(De + Df) / (‖ze - zf‖ / 2), ?_⟩
    filter_upwards [hden, hse, hsf] with y hy1 hy2 hy3 hae haf
    have h1 : ‖ze - zf‖ / 2 < ‖F.pos e y.1 y.2 - F.pos f y.1 y.2‖ := hy1 ⟨hae, haf⟩
    have h2 := hy2 hae
    have h3 := hy3 haf
    have hform : ‖(F.pic y.1).form (e, f) y.2‖ ≤ (De + Df) / (‖ze - zf‖ / 2) *
        ((F.pic y.1).edgeWeight e y.2 + (F.pic y.1).edgeWeight f y.2) := by
      change ‖(deriv (F.pos e y.1) y.2 - deriv (F.pos f y.1) y.2) /
        (F.pos e y.1 y.2 - F.pos f y.1 y.2)‖ ≤ _
      rw [norm_div, div_le_iff₀ (lt_trans (half_pos hc) h1)]
      calc ‖deriv (F.pos e y.1) y.2 - deriv (F.pos f y.1) y.2‖
          ≤ ‖deriv (F.pos e y.1) y.2‖ + ‖deriv (F.pos f y.1) y.2‖ := norm_sub_le _ _
        _ ≤ De * (F.pic y.1).edgeWeight e y.2 + Df * (F.pic y.1).edgeWeight f y.2 :=
          add_le_add h2 h3
        _ ≤ (De + Df) * ((F.pic y.1).edgeWeight e y.2 + (F.pic y.1).edgeWeight f y.2) := by
          nlinarith [mul_nonneg hDe (hw y f), mul_nonneg hDf (hw y e)]
        _ = (De + Df) / (‖ze - zf‖ / 2) *
            ((F.pic y.1).edgeWeight e y.2 + (F.pic y.1).edgeWeight f y.2) *
            (‖ze - zf‖ / 2) := by
          field_simp
        _ ≤ (De + Df) / (‖ze - zf‖ / 2) *
            ((F.pic y.1).edgeWeight e y.2 + (F.pic y.1).edgeWeight f y.2) *
            ‖F.pos e y.1 y.2 - F.pos f y.1 y.2‖ :=
          mul_le_mul_of_nonneg_left h1.le
            (mul_nonneg (by positivity) (add_nonneg (hw y e) (hw y f)))
    have h4 : 0 ≤ (if f = finRotate F.c e then
        (De + Df) / (‖ze - zf‖ / 2) / |y.2 - (F.pic y.1).tipLevel e| else 0) := by
      split_ifs <;> positivity
    have h5 : 0 ≤ (if e = finRotate F.c f then
        (De + Df) / (‖ze - zf‖ / 2) / |y.2 - (F.pic y.1).tipLevel f| else 0) := by
      split_ifs <;> positivity
    linarith

end Tip

/-- Along a family of pictures of Morse knots over a compact interval of times, the form
of a pair of edges is bounded by the weights of the two edges, plus the inverse distance to a
critical point that the two edges share. -/
theorem PictureFamily.IsMorseLikeOn.exists_form_bound {F : PictureFamily} {Λ : Set ℝ}
    (hΛ : IsOpen Λ) (h : F.IsMorseLikeOn Λ) {a b : ℝ} (hab : Icc a b ⊆ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ Icc a b, ∀ (e f : Fin F.c) (t : ℝ), e ≠ f →
      (F.pic u).Alive e t → (F.pic u).Alive f t →
      ‖(F.pic u).form (e, f) t‖ ≤ C * ((F.pic u).edgeWeight e t + (F.pic u).edgeWeight f t)
        + (if f = finRotate F.c e then C / |t - (F.pic u).tipLevel e| else 0)
        + (if e = finRotate F.c f then C / |t - (F.pic u).tipLevel f| else 0) := by
  have hpair : ∀ e f : Fin F.c, ∃ C : ℝ, 0 < C ∧ (e ≠ f → ∀ y ∈ Icc a b ×ˢ (univ : Set ℝ),
      (F.pic y.1).Alive e y.2 → (F.pic y.1).Alive f y.2 →
      ‖(F.pic y.1).form (e, f) y.2‖ ≤
        C * ((F.pic y.1).edgeWeight e y.2 + (F.pic y.1).edgeWeight f y.2)
        + (if f = finRotate F.c e then C / |y.2 - (F.pic y.1).tipLevel e| else 0)
        + (if e = finRotate F.c f then C / |y.2 - (F.pic y.1).tipLevel f| else 0)) := by
    intro e f
    by_cases hef : e = f
    · exact ⟨1, one_pos, fun hne => absurd hef hne⟩
    obtain ⟨m, hm⟩ :=
      (isCompact_Icc.image_of_continuousOn ((h.smooth_lo e).continuousOn.mono hab)).bddBelow
    obtain ⟨M, hM⟩ :=
      (isCompact_Icc.image_of_continuousOn ((h.smooth_hi e).continuousOn.mono hab)).bddAbove
    obtain ⟨C, hC, hCb⟩ := exists_pos_forall_mem_of_eventually
      (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc a b ×ˢ Icc m M))
      (P := fun C y => (F.pic y.1).Alive e y.2 → (F.pic y.1).Alive f y.2 →
        ‖(F.pic y.1).form (e, f) y.2‖ ≤
          C * ((F.pic y.1).edgeWeight e y.2 + (F.pic y.1).edgeWeight f y.2)
          + (if f = finRotate F.c e then C / |y.2 - (F.pic y.1).tipLevel e| else 0)
          + (if e = finRotate F.c f then C / |y.2 - (F.pic y.1).tipLevel f| else 0))
      (fun C C' y hCC' hP hae haf => (hP hae haf).trans (F.form_bound_mono e f y.1 y.2 hCC'))
      (fun x hx => h.exists_local_form_bound hΛ hef (hab hx.1) x.2)
    refine ⟨C, hC, fun _ y hy hae haf => hCb y ⟨hy.1, ?_, ?_⟩ hae haf⟩
    · exact (hm (mem_image_of_mem _ hy.1)).trans hae.1.le
    · exact hae.2.le.trans (hM (mem_image_of_mem _ hy.1))
  choose C hC hCb using hpair
  have hle : ∀ e f : Fin F.c, C e f ≤ 1 + ∑ e', ∑ f', C e' f' := by
    intro e f
    have h1 : C e f ≤ ∑ f', C e f' :=
      Finset.single_le_sum (fun i _ => (hC e i).le) (Finset.mem_univ f)
    have h2 : ∑ f', C e f' ≤ ∑ e', ∑ f', C e' f' :=
      Finset.single_le_sum (f := fun e' => ∑ f', C e' f')
        (fun i _ => Finset.sum_nonneg fun j _ => (hC i j).le) (Finset.mem_univ e)
    linarith
  refine ⟨1 + ∑ e', ∑ f', C e' f', ?_, fun u hu e f t hef hae haf => ?_⟩
  · have h0 : 0 ≤ ∑ e', ∑ f', C e' f' :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hC i j).le
    linarith
  · exact (hCb e f hef (u, t) ⟨hu, mem_univ _⟩ hae haf).trans
      (F.form_bound_mono e f u t (hle e f))

end Invariance

end Kontsevich

end
