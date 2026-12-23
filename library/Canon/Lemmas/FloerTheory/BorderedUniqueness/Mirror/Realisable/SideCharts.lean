/-
Charts with the left side of a curve above the real axis.
-/
import Canon.Lemmas.BorderedFloer.IndexAdditivity.Sides

/-!
# Left charts

Along a regular stretch of an embedded closed curve, away from a closed set, there are charts onto
the disc in which the curve is the real axis and its left side the upper half.  Two of them agree
on the upper half wherever both are defined on the curve, since each sends the points to the left
of the curve there up.

## Main results

* `FloerTheory.BorderedUniqueness.exists_leftChart`: the charts.
* `FloerTheory.BorderedUniqueness.IsLeftChart.eventually_iff`: they agree on the upper half.
-/

noncomputable section

open Set Filter Topology Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  BorderedFloer.IndexAdditivity
open scoped Manifold ContDiff ComplexConjugate

namespace FloerTheory.BorderedUniqueness

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The chart `Ψ` is positive, runs along the curve `c` from the angle `θ` and shows it as the real
axis. -/
structure IsLeftChart (c : Circle → X) (θ : ℝ)
    (Ψ : OpenPartialHomeomorph X ℂ) : Prop where
  /-- It is a positive chart at the point of the angle. -/
  straightening : IsStraightening 1 (c (Circle.exp θ)) Ψ
  /-- The curve runs to the right along the real axis. -/
  line : ∃ r > 0, ∀ u : ℝ, |u| < 1 → Ψ.symm u = c (Circle.exp (θ + r * u))
  /-- The curve is the real axis. -/
  axis : ∀ x ∈ Ψ.source, x ∈ range c ↔ (Ψ x).im = 0

variable [RiemannSurface X] {c : Circle → X} {T : Set X} {W : Set Circle}

/-- A point of an open stretch of regular points is on a branch of the curve. -/
theorem isBranch_of_contMDiffAt (hc : IsEmbedding c) (hW : IsOpen W)
    (hsm : ∀ u ∈ W, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c u) {θ : ℝ} (hθ : Circle.exp θ ∈ W)
    (hv : velocity c (Circle.exp θ) ≠ 0) : IsBranch (range c) c θ where
  smooth := (Circle.exp.continuous.continuousAt.eventually (hW.mem_nhds hθ)).mono fun a ha =>
    (((hsm _ ha).of_le (by exact_mod_cast le_top)).comp a
      (contMDiff_circleExp.contMDiffAt.of_le le_top))
  velocity_ne := hv
  subset := Subset.rfl
  near ρ hρ := by
    have ho : IsOpen (Circle.exp '' Ioo (θ - ρ) (θ + ρ)) :=
      isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo
    have hK : IsClosed (c '' (Circle.exp '' Ioo (θ - ρ) (θ + ρ))ᶜ) :=
      (ho.isClosed_compl.isCompact.image hc.continuous).isClosed
    filter_upwards [hK.isOpen_compl.mem_nhds (by
      rintro ⟨u, hu, he⟩
      exact hu ⟨θ, ⟨by linarith, by linarith⟩, (hc.injective he).symm⟩)] with x hx hxc
    obtain ⟨u, rfl⟩ := hxc
    by_cases hu : u ∈ Circle.exp '' Ioo (θ - ρ) (θ + ρ)
    · obtain ⟨a, ha, rfl⟩ := hu
      exact ⟨a, abs_sub_lt_iff.2 ⟨by linarith [ha.2], by linarith [ha.1]⟩, rfl⟩
    · exact absurd ⟨u, hu, rfl⟩ hx

/-- **Two left charts agree on the upper half along the curve.** -/
theorem IsLeftChart.eventually_iff (hsm : ∀ u ∈ W, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c u) {θ θ' : ℝ}
    {Ψ Ψ' : OpenPartialHomeomorph X ℂ} (h : IsLeftChart c θ Ψ)
    (h' : IsLeftChart c θ' Ψ') (hmem : c (Circle.exp θ') ∈ Ψ.source) (hc : IsEmbedding c)
    (hW' : Circle.exp θ' ∈ W) :
    ∀ᶠ x in 𝓝 (c (Circle.exp θ')), 0 < (Ψ' x).im ↔ 0 < (Ψ x).im := by
  set y := c (Circle.exp θ')
  obtain ⟨r, hr, hl⟩ := h.line
  obtain ⟨r', hr', hl'⟩ := h'.line
  set u := (Ψ y).re
  have hΨy : Ψ y ∈ ball (0 : ℂ) 1 := h.straightening.target_eq ▸ Ψ.map_source hmem
  have hu : |u| < 1 := (Complex.abs_re_le_norm _).trans_lt (mem_ball_zero_iff.1 hΨy)
  have hre : Ψ y = (u : ℂ) :=
    Complex.ext rfl (by simpa using (h.axis y hmem).1 (mem_range_self _))
  have hexp : Circle.exp (θ + r * u) = Circle.exp θ' := hc.injective (by
    rw [← hl u hu, ← hre, Ψ.left_inv hmem])
  have hsm' : ∀ {a}, Circle.exp a ∈ W →
      ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (fun t : ℝ => c (Circle.exp t)) a := fun {a} ha =>
    (((hsm _ ha).of_le (by exact_mod_cast le_top)).comp a
      (contMDiff_circleExp.contMDiffAt.of_le le_top))
  obtain ⟨-, hs⟩ := eventually_sidePoint_side h.straightening (θ := θ + r * u)
    (hsm' (hexp.symm ▸ hW')) (u := (u : ℂ)) (w := 1) hr one_ne_zero
    (mem_ball_zero_iff.2 (by simpa using hu)) (by
      have : ∀ᶠ s : ℝ in 𝓝 0, |u + s| < 1 :=
        ((continuous_const.add continuous_id).abs.tendsto' 0 |u| (by simp [u])).eventually
          (eventually_lt_nhds hu)
      filter_upwards [this] with s hs
      rw [mul_one, ← Complex.ofReal_add, hl _ hs, mul_add, add_assoc])
  obtain ⟨hlim', hs'⟩ := eventually_sidePoint_side h'.straightening (θ := θ') (hsm' hW') (u := 0)
    (w := 1) hr' one_ne_zero (mem_ball_self one_pos) (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with s hs
      rw [mul_one, zero_add, hl' s (by simpa using hs)])
  have hside : sidePoint c (θ + r * u) = sidePoint c θ' :=
    funext fun ε => by simp only [sidePoint, hexp]
  rw [hside] at hs
  -- the change of coordinates
  obtain ⟨hy', hy0⟩ : y ∈ Ψ'.source ∧ Ψ' y = 0 :=
    ⟨h'.straightening.mem_source, h'.straightening.map_self⟩
  have hsy : Ψ'.symm 0 = y := by rw [← hy0, Ψ'.left_inv hy']
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem (ball_mem_nhds (0 : ℂ) one_pos)
    ((Ψ'.continuousAt_symm (h'.straightening.target_eq ▸ mem_ball_self one_pos)).preimage_mem_nhds
      (Ψ.open_source.mem_nhds (hsy.symm ▸ hmem))))
  set F : ℂ → ℂ := fun w => Ψ (Ψ'.symm w) - u
  have hdata : ∀ w ∈ ball (0 : ℂ) ρ, w ∈ Ψ'.target ∧ Ψ'.symm w ∈ Ψ.source := fun w hw =>
    ⟨h'.straightening.target_eq ▸ (hsub hw).1, (hsub hw).2⟩
  have hF : ContinuousOn F (ball 0 ρ) := (Ψ.continuousOn.comp (Ψ'.continuousOn_symm.mono
    fun w hw => (hdata w hw).1) fun w hw => (hdata w hw).2).sub continuousOn_const
  have hopen : F '' ball 0 ρ ∈ 𝓝 0 := by
    have h1 : IsOpen (Ψ'.symm '' ball 0 ρ) :=
      Ψ'.symm.isOpen_image_of_subset_source isOpen_ball fun w hw => (hdata w hw).1
    have h2 : IsOpen (Ψ '' (Ψ'.symm '' ball 0 ρ)) := Ψ.isOpen_image_of_subset_source h1
      (by rintro _ ⟨w, hw, rfl⟩; exact (hdata w hw).2)
    rw [show F '' ball 0 ρ = (fun z => z - (u : ℂ)) '' (Ψ '' (Ψ'.symm '' ball 0 ρ)) by
      simp only [image_image]; rfl]
    refine ((Homeomorph.subRight (u : ℂ)).isOpenMap _ h2).mem_nhds ?_
    exact ⟨Ψ y, ⟨y, ⟨0, mem_ball_self hρ, hsy⟩, rfl⟩, by simp [hre]⟩
  have haxis : ∀ w ∈ ball (0 : ℂ) ρ, (F w).im = 0 ↔ w.im = 0 := fun w hw => by
    obtain ⟨h1, h2⟩ := hdata w hw
    have e := h'.axis _ (Ψ'.map_target h1)
    rw [Ψ'.right_inv h1] at e
    simp only [F, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact (h.axis _ h2).symm.trans e
  obtain ⟨e, he, hsign⟩ := FloerAnalysis.CornerChart.exists_sign_of_axis hρ hF hopen
    Complex.imCLM (v := Complex.I) Complex.I_im haxis
  have he1 : e = 1 := by
    have hne : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun ε hε => ne_of_gt hε
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Ψ' (sidePoint c θ' ε) ∈ ball (0 : ℂ) ρ :=
      (hlim'.eventually (ball_mem_nhds (0 : ℂ) hρ)).filter_mono nhdsWithin_le_nhds
    obtain ⟨ε, ⟨hε1, hε2⟩, ⟨hε1', hε2'⟩, hball, hεpos⟩ :=
      ((hs.filter_mono (nhdsWithin_mono _ hne)).and ((hs'.filter_mono
        (nhdsWithin_mono _ hne)).and (hev.and self_mem_nhdsWithin))).exists
    simp only [map_one, one_mul, sub_zero, Complex.sub_im, Complex.ofReal_im] at hε2 hε2'
    have h1 := pos_of_mul_pos_right hε2 (le_of_lt hεpos)
    have h2 := pos_of_mul_pos_right hε2' (le_of_lt hεpos)
    have := hsign _ hball h2.ne'
    simp only [Complex.imCLM_apply, F, Ψ'.left_inv hε1', Complex.sub_im, Complex.ofReal_im,
      sub_zero] at this
    rcases he with rfl | rfl
    · rfl
    · push_cast at this
      nlinarith [mul_pos h2 h1]
  filter_upwards [Ψ'.open_source.eventually_mem hy',
    (hy0 ▸ Ψ'.continuousAt hy' : Tendsto Ψ' (𝓝 y) (𝓝 0)).eventually (ball_mem_nhds (0 : ℂ) hρ)]
    with x hx hxb
  by_cases h0 : (Ψ' x).im = 0
  · have := (haxis _ hxb).2 h0
    simp only [F, Ψ'.left_inv hx, Complex.sub_im, Complex.ofReal_im, sub_zero] at this
    simp [h0, this]
  · have := hsign _ hxb h0
    simp only [he1, Int.cast_one, one_mul, Complex.imCLM_apply, F, Ψ'.left_inv hx, Complex.sub_im,
      Complex.ofReal_im, sub_zero] at this
    exact pos_iff_pos_of_mul_pos this

/-- **There is a left chart at each regular point off the closed set.** -/
theorem exists_leftChart (hc : IsEmbedding c) (hW : IsOpen W)
    (hsm : ∀ u ∈ W, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c u) (hv : ∀ u ∈ W, velocity c u ≠ 0)
    (hT : IsClosed T) {θ : ℝ} (hθ : Circle.exp θ ∈ W) (hp : c (Circle.exp θ) ∉ T) :
    ∃ Ψ, IsLeftChart c θ Ψ ∧ ∃ ρ ∈ Ioc (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) ρ, Ψ.symm z ∉ T := by
  obtain ⟨r, Ψ, hr, hΨ, hline, haxis⟩ :=
    exists_chart_of_branch hT (isBranch_of_contMDiffAt hc hW hsm hθ (hv _ hθ)) hp
  refine ⟨Ψ, ⟨hΨ, ⟨r, hr, hline⟩, fun x hx => ⟨fun hm => haxis x hx (Or.inl hm),
    fun h0 => ⟨Circle.exp (θ + r * (Ψ x).re), ?_⟩⟩⟩, ?_⟩
  · have hu : |(Ψ x).re| < 1 := (Complex.abs_re_le_norm _).trans_lt
      (mem_ball_zero_iff.1 (hΨ.target_eq ▸ Ψ.map_source hx))
    rw [← hline _ hu, show ((Ψ x).re : ℂ) = Ψ x from Complex.ext rfl (by simp [h0]),
      Ψ.left_inv hx]
  obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.1
    ((Ψ.continuousAt_symm (hΨ.target_eq ▸ mem_ball_self one_pos)).preimage_mem_nhds
      (hT.isOpen_compl.mem_nhds (show Ψ.symm 0 ∉ T by
        rw [← hΨ.map_self, Ψ.left_inv hΨ.mem_source]; exact hp)))
  exact ⟨min ρ 1, ⟨lt_min hρ one_pos, min_le_right _ _⟩,
    fun z hz => hρs (ball_subset_ball (min_le_left _ _) hz)⟩

end FloerTheory.BorderedUniqueness

end
