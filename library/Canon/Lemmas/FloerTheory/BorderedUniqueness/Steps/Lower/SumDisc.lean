/-
The band sum bounds a disc of the chart between the two circles.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.SumChart
import Canon.Lemmas.FloerAnalysis.BP.BandPants
import Canon.Lemmas.Jordan.SmoothDisc

/-!
# The disc of a band sum

In the annular coordinates of the chart the slid circle is a smooth Jordan curve that misses the
ray of angle zero, and its inside is the part between the heights `0` and `1 - η` outside the
band: the outside of it is swept out by arcs about the origin that end on this ray.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.isCurveAt_preimage`: circles in charts are plane curves.
* `FloerTheory.BorderedUniqueness.Lower.exists_sumDisc`: the disc.
-/

open Set Function Filter Topology Metric Manifold FloerAnalysis
open FloerAnalysis.Isotopy (IsBand IsBandFamily)
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- The point of the plane with radius `r` and angle `θ`. -/
private def polar (r θ : ℝ) : ℂ := (r : ℂ) * Complex.exp (θ * Complex.I)

private theorem norm_polar {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖polar r θ‖ = r := by
  rw [polar, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr]

private theorem arg_polar {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc (-π) π) :
    (polar r θ).arg = θ := by
  rw [polar, Complex.exp_mul_I]
  exact Complex.arg_mul_cos_add_sin_mul_I hr hθ

private theorem polar_sub_two_pi (r θ : ℝ) : polar r (θ - 2 * π) = polar r θ := by
  rw [polar, polar, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, div_one]

private theorem polar_norm_arg (z : ℂ) : polar ‖z‖ z.arg = z :=
  Complex.norm_mul_exp_arg_mul_I z

private theorem continuous_polar : Continuous fun p : ℝ × ℝ => polar p.1 p.2 :=
  (Complex.continuous_ofReal.comp continuous_fst).mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
      continuous_const))

/-- The absolute angle over one period. -/
private theorem abs_arg_polar {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Icc 0 (2 * π)) :
    |(polar r θ).arg| = min θ (2 * π - θ) := by
  have := Real.pi_pos
  rcases le_or_gt θ π with h | h
  · rw [arg_polar hr ⟨by linarith [hθ.1], h⟩, abs_of_nonneg hθ.1, min_eq_left (by linarith)]
  · rw [← polar_sub_two_pi, arg_polar hr ⟨by linarith, by linarith [hθ.2]⟩,
      abs_of_nonpos (by linarith [hθ.2]), min_eq_right (by linarith), neg_sub]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]

/-- **A circle in a chart is a smooth curve of the plane.** -/
theorem isCurveAt_preimage {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {Γ : ℂ → S} {V : Set ℂ} (hV : IsOpen V)
    (hΓ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Γ V)
    (hd : ∀ z ∈ V, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Γ z)) {z₀ : ℂ} (hz₀ : z₀ ∈ V)
    (h : Γ z₀ ∈ range c) : PlaneCurve.IsCurveAt (V ∩ Γ ⁻¹' range c) z₀ := by
  obtain ⟨hγ, hper, hne, hinj⟩ := hc.comp_circleExp (by simp)
  obtain ⟨G, hG, hG0, -, -⟩ := Isotopy.exists_isBand (n := Unit)
    (γ := fun _ θ => c (Circle.exp θ)) (fun _ => hγ) (fun _ => hper)
    (fun _ t h => hne t (by ext; exact h))
    (fun _ => hinj) (fun a b hab => absurd (Subsingleton.elim a b) hab) isClosed_empty
    fun _ => disjoint_empty _
  set g := G () with hgdef
  have hg := hG ()
  obtain ⟨u, hu⟩ := h
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  obtain ⟨Φ, hΦp, hΦ⟩ := hg.isLocalDiffeomorphAt (θ, 0) (by simp)
  set W : Set (ℝ × ℝ) := Φ.source ∩ {p | |p.2| < 1}
  have hW : IsOpen W :=
    Φ.open_source.inter (isOpen_lt continuous_snd.abs continuous_const)
  have hWo : IsOpen (Φ '' W) :=
    Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hW inter_subset_left
  have hbase : Φ (θ, 0) = Γ z₀ := by
    rw [← hΦ hΦp, ← hu]; exact hG0 () θ
  set U : Set ℂ := V ∩ Γ ⁻¹' (Φ '' W)
  have hU : IsOpen U := hΓ.continuousOn.isOpen_inter_preimage hV hWo
  have hz₀U : z₀ ∈ U := ⟨hz₀, (θ, 0), ⟨hΦp, by simp⟩, hbase⟩
  have hUt : MapsTo Γ U Φ.target := fun z ⟨_, p, hp, e⟩ => e ▸ Φ.map_source hp.1
  set h' : ℂ → ℝ × ℝ := fun z => Φ.symm (Γ z)
  have hh' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ h' U :=
    Φ.symm.contMDiffOn.comp (hΓ.mono inter_subset_left) hUt
  have hh'd : DifferentiableAt ℝ h' z₀ :=
    (hh'.contDiffOn.contDiffAt (hU.mem_nhds hz₀U)).differentiableAt (by simp)
  refine ⟨U, fun z => (h' z).2, hU, hz₀U, contDiff_snd.comp_contDiffOn hh'.contDiffOn, ?_, ?_⟩
  · have hfac : (fun z => Φ (h' z)) =ᶠ[𝓝 z₀] Γ := by
      filter_upwards [hU.mem_nhds hz₀U] with z hz
      exact Φ.right_inv (hUt hz)
    have hΦd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) Φ (h' z₀) :=
      Φ.mdifferentiableAt (by simp) (Φ.map_target (hUt hz₀U))
    have hinj' : Injective (fderiv ℝ h' z₀) := by
      intro v w hvw
      apply hd z₀ hz₀
      rw [← hfac.mfderiv_eq, show (fun z => Φ (h' z)) = Φ ∘ h' from rfl,
        mfderiv_comp z₀ hΦd hh'd.mdifferentiableAt, mfderiv_eq_fderiv]
      exact congrArg (fun x => mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) Φ (h' z₀) x) hvw
    have hsurj : Surjective (fderiv ℝ h' z₀) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (fderiv ℝ h' z₀ : ℂ →ₗ[ℝ] ℝ × ℝ)) (by simp [Complex.finrank_real_complex])).1 hinj'
    intro h0
    obtain ⟨v, hv⟩ := hsurj (0, 1)
    have h1 := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) h0
    simp only [fderiv.snd hh'd, ContinuousLinearMap.comp_apply, hv] at h1
    simp at h1
  · ext z
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, and_congr_left_iff]
    rintro ⟨hzV, p, ⟨hp, hp1⟩, e⟩
    have hp' : h' z = p := by simp only [h', ← e]; exact Φ.left_inv hp
    rw [hp', ← e, ← hΦ hp]
    constructor
    · rintro ⟨-, v, hv⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective v
      exact (hg.injective (t, 0) p (by simp) hp1 ((hG0 () t).trans hv)).1.symm
    · intro h2
      refine ⟨hzV, Circle.exp p.1, ?_⟩
      rw [← hG0 ()]
      exact congrArg g (Prod.ext rfl h2.symm)

variable {n : Type*} {K B : Set S} {G : n → ℝ × ℝ → S} {s j : n} {ψ : ℝ × ℝ → S}
  {u₀ w₀ δ ε η : ℝ} {c : n → Circle → S}

/-- **The disc of a band sum**: in the chart the slid circle bounds a disc between the radii
`5` and `6 - η`, and outside its interior the closed annulus up to the radius `6` lies in the
domain of the chart. -/
theorem exists_sumDisc (hG : IsBandFamily K G) (hψ : IsBandPath G B s j ψ u₀ w₀ δ)
    (hc : IsBandSum G s j ψ u₀ w₀ ε η c) (hε : ε < δ) (hη : η < δ) :
    ∃ (β : ℂ → ℂ) (O : Set ℂ), BP.IsDisc β O ∧ closedBall 0 1 ⊆ O ∧
      β '' closedBall 0 1 ⊆ {z | ‖z‖ ∈ Icc 5 (6 - η)} ∧
      {z | ‖z‖ ∈ Icc (5 - δ / 2) 6} \ β '' ball 0 1 ⊆ sumDomain δ ∧
      sumChart G ψ s j u₀ w₀ δ '' (β '' sphere 0 1) = range (c s) := by
  obtain ⟨hε0, hη0⟩ := hc.pos
  obtain ⟨g, hgc, hg0, hg1, hg, -, hslid⟩ := hc.range_slid
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hδ3 := hψ.lt
  have hδ0 := hψ.pos
  set Γ := sumChart G ψ s j u₀ w₀ δ with hΓdef
  set J : Set ℂ := (fun x => polar 5 x) '' Icc ε (2 * π - ε) ∪
    (fun x => polar (6 - η) x) '' Icc ε (2 * π - ε) ∪
    ((fun y => polar (5 + y) (g y)) '' Icc 0 (1 - η) ∪
      (fun y => polar (5 + y) (-g y)) '' Icc 0 (1 - η)) with hJ
  have hJc : IsCompact J := by
    have h1 : ∀ r : ℝ, IsCompact ((fun x => polar r x) '' Icc ε (2 * π - ε)) := fun r =>
      isCompact_Icc.image (continuous_polar.comp (continuous_const.prodMk continuous_id))
    refine ((h1 _).union (h1 _)).union (IsCompact.union ?_ ?_)
    · exact isCompact_Icc.image_of_continuousOn (continuous_polar.comp_continuousOn
        ((continuous_const.add continuous_id).continuousOn.prodMk hgc))
    · exact isCompact_Icc.image_of_continuousOn (continuous_polar.comp_continuousOn
        ((continuous_const.add continuous_id).continuousOn.prodMk hgc.neg))
  -- the curve in polar coordinates
  have hJmem : ∀ z : ℂ, z ∈ J ↔ ((‖z‖ = 5 ∨ ‖z‖ = 6 - η) ∧ ε ≤ |z.arg|) ∨
      (‖z‖ - 5 ∈ Icc 0 (1 - η) ∧ |z.arg| = g (‖z‖ - 5)) := fun z => by
    constructor
    · rintro ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · left
        rw [norm_polar (by norm_num), abs_arg_polar (by norm_num) ⟨by linarith [hx.1],
          by linarith [hx.2]⟩]
        exact ⟨.inl rfl, le_min hx.1 (by linarith [hx.2])⟩
      · left
        rw [norm_polar (by linarith), abs_arg_polar (by linarith) ⟨by linarith [hx.1],
          by linarith [hx.2]⟩]
        exact ⟨.inr rfl, le_min hx.1 (by linarith [hx.2])⟩
      · right
        obtain ⟨h1, h2⟩ := hg y hy
        rw [norm_polar (by linarith [hy.1]), arg_polar (by linarith [hy.1]) ⟨by linarith,
          by linarith⟩, abs_of_pos h1, add_sub_cancel_left]
        exact ⟨hy, rfl⟩
      · right
        obtain ⟨h1, h2⟩ := hg y hy
        rw [norm_polar (by linarith [hy.1]), arg_polar (by linarith [hy.1]) ⟨by linarith,
          by linarith⟩, abs_neg, abs_of_pos h1, add_sub_cancel_left]
        exact ⟨hy, rfl⟩
    · rintro (⟨hr, hx⟩ | ⟨hy, hx⟩)
      · have hmem : ∀ r, ‖z‖ = r → z ∈ (fun x => polar r x) '' Icc ε (2 * π - ε) := by
          rintro r rfl
          rcases le_or_gt 0 z.arg with h | h
          · rw [abs_of_nonneg h] at hx
            exact ⟨z.arg, ⟨hx, by linarith [Complex.arg_le_pi z]⟩, polar_norm_arg z⟩
          · rw [abs_of_neg h] at hx
            refine ⟨z.arg + 2 * π, ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩, ?_⟩
            show polar ‖z‖ _ = z
            rw [← polar_sub_two_pi, add_sub_cancel_right, polar_norm_arg]
        rcases hr with hr | hr
        · exact .inl (.inl (hmem 5 hr))
        · exact .inl (.inr (hmem _ hr))
      · rcases abs_cases z.arg with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hx
        · refine .inr (.inl ⟨_, hy, ?_⟩)
          show polar (5 + (‖z‖ - 5)) (g (‖z‖ - 5)) = z
          rw [← hx, add_sub_cancel, polar_norm_arg]
        · refine .inr (.inr ⟨_, hy, ?_⟩)
          show polar (5 + (‖z‖ - 5)) (-g (‖z‖ - 5)) = z
          rw [← hx, neg_neg, add_sub_cancel, polar_norm_arg]
  have hstrand : ∀ z : ℂ, ‖z‖ - 5 ∈ Icc (0 : ℝ) (1 - η) → |z.arg| ≤ ε → z ∈ sumDomain δ := by
    intro z hy hx
    rcases lt_or_ge (‖z‖ - 5) δ with h1 | h1
    · exact .inl (.inl (abs_lt.2 ⟨by linarith [hy.1], h1⟩))
    refine .inr ⟨Complex.mem_slitPlane_iff_arg.2 ⟨fun e => ?_, fun e => ?_⟩, hx.trans_lt hε,
      by linarith, by linarith [hy.2]⟩
    · rw [e, abs_of_pos hπ] at hx
      linarith
    · rw [e, norm_zero] at h1
      linarith
  have hJdom : J ⊆ sumDomain δ := fun z hz => by
    rcases (hJmem z).1 hz with ⟨hr | hr, -⟩ | ⟨hy, hx⟩
    · exact .inl (.inl (show |‖z‖ - 5| < δ by rw [hr]; simpa))
    · refine .inl (.inr (show |‖z‖ - 6| < δ by rw [hr, abs_lt]; constructor <;> linarith))
    · exact hstrand z hy (hx ▸ (hg _ hy).2)
  -- its image is the slid circle
  have hper : ∀ (k : n) (y : ℝ) {t t' : ℝ}, Circle.exp t = Circle.exp t' →
      G k (t, y) = G k (t', y) := fun k y _ _ h =>
    Manifold.eq_of_circleExp_eq (γ := fun u => G k (u, y)) (fun u => (hG.isBand k).periodic u y) h
  have hargexp : ∀ (r x : ℝ), 0 < r → Circle.exp (polar r x).arg = Circle.exp x := fun r x hr => by
    rw [← mul_left_cancel_iff (a := Circle.exp 0)]
    refine congrArg _ (Circle.ext ?_)
    have h := Complex.norm_mul_exp_arg_mul_I (polar r x)
    rw [norm_polar hr.le] at h
    simp only [Circle.coe_exp]
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h
  have hbot : ∀ x, Γ (polar 5 x) = G s (u₀ + x, 0) := fun x => by
    rw [hΓdef, sumChart_inner (by rw [norm_polar (by norm_num), sub_self]; exact hδ0.le),
      norm_polar (by norm_num), sub_self]
    exact hper s 0 (by rw [Circle.exp_add, Circle.exp_add, hargexp 5 x (by norm_num)])
  have htop : ∀ x, Γ (polar (6 - η) x) = G j (w₀ - x, η) := fun x => by
    have hn : ‖polar (6 - η) x‖ = 6 - η := norm_polar (by linarith) x
    rw [hΓdef, sumChart_outer hψ (by rw [hn, sub_sub_cancel, abs_of_pos hη0]; exact hη.le), hn,
      sub_sub_cancel]
    exact hper j η (by rw [Circle.exp_sub, Circle.exp_sub, hargexp (6 - η) x (by linarith)])
  have hside : ∀ (y v : ℝ), y ∈ Icc 0 (1 - η) → |v| ≤ ε → Γ (polar (5 + y) v) = ψ (v, y) := by
    intro y v hy hv
    have hn : ‖polar (5 + y) v‖ = 5 + y := norm_polar (by linarith [hy.1]) v
    have ha : (polar (5 + y) v).arg = v := arg_polar (by linarith [hy.1])
      ⟨by linarith [(abs_le.1 hv).1], by linarith [(abs_le.1 hv).2]⟩
    rw [hΓdef, sumChart_path hψ (by rw [ha]; linarith)
      (by rw [hn, add_sub_cancel_left]; exact ⟨hy.1, by linarith [hy.2]⟩), ha, hn,
      add_sub_cancel_left]
  have himage : Γ '' J = range (c s) := by
    rw [hslid, hJ]
    simp only [image_union, image_image, hbot, htop]
    refine congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) ?_ ?_) (congrArg₂ (· ∪ ·) ?_ ?_)
    · rw [← image_image (fun u => G s (u, 0)) (fun x => u₀ + x), image_const_add_Icc,
        add_sub_assoc]
    · rw [← image_image (fun u => G j (u, η)) (fun x => w₀ - x), image_const_sub_Icc]
      have hp : Periodic (fun u => G j (u, η)) (2 * π) := fun u => (hG.isBand j).periodic u η
      apply Subset.antisymm <;> rintro _ ⟨u, hu, rfl⟩
      · exact ⟨u + 2 * π, ⟨by linarith [hu.1], by linarith [hu.2]⟩, hp u⟩
      · exact ⟨u - 2 * π, ⟨by linarith [hu.1], by linarith [hu.2]⟩, hp.sub_eq u⟩
    · exact EqOn.image_eq fun y hy => hside y _ hy
        (by rw [abs_of_pos (hg y hy).1]; exact (hg y hy).2)
    · exact EqOn.image_eq fun y hy => hside y _ hy
        (by rw [abs_neg, abs_of_pos (hg y hy).1]; exact (hg y hy).2)
  -- the curve is a smooth Jordan curve
  obtain ⟨hΓs, hΓd⟩ := sumChart_smooth hψ hG
  have hΓi := injOn_sumChart hψ hG
  have hJeq : sumDomain δ ∩ Γ ⁻¹' range (c s) = J := by
    refine Subset.antisymm (fun z ⟨hz, hzc⟩ => ?_) fun z hz =>
      ⟨hJdom hz, himage.le (mem_image_of_mem _ hz)⟩
    obtain ⟨z', hz', e⟩ := himage.ge hzc
    rwa [← hΓi (hJdom hz') hz e]
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJc
  set ι : J → S := fun z => Γ z
  have hιc : Continuous ι :=
    (hΓs.continuousOn.mono hJdom).comp_continuous continuous_subtype_val fun z => z.2
  have hιi : Injective ι := fun a b e => Subtype.ext (hΓi (hJdom a.2) (hJdom b.2) e)
  choose γ₀ hγ₀ using fun u : Circle =>
    (himage.ge (mem_range_self u) : c s u ∈ Γ '' J)
  set γ : Circle → ℂ := fun u => γ₀ u
  have hγ : Continuous γ := by
    have h : Continuous fun u => (⟨γ₀ u, (hγ₀ u).1⟩ : J) := by
      rw [(hιc.isClosedEmbedding hιi).isEmbedding.continuous_iff]
      exact (hc.isSmoothEmbedding s).isEmbedding.continuous.congr fun u => (hγ₀ u).2.symm
    exact continuous_subtype_val.comp h
  have hγi : Injective γ := fun a b e => (hc.isSmoothEmbedding s).isEmbedding.injective (by
    rw [← (hγ₀ a).2, ← (hγ₀ b).2]; exact congrArg Γ e)
  have hγr : range γ = J := by
    refine Subset.antisymm (range_subset_iff.2 fun u => (hγ₀ u).1) fun z hz => ?_
    obtain ⟨u, hu⟩ := himage.le (mem_image_of_mem Γ hz)
    exact ⟨u, hΓi (hJdom (hγ₀ u).1) (hJdom hz) ((hγ₀ u).2.trans hu)⟩
  obtain ⟨β₀, O₀, hβ₀, hO₀, hball, hβi, hβd, hβs, hβb, -⟩ :=
    PlaneCurve.exists_smoothDisc hγ hγi fun p hp => by
      rw [hγr] at hp ⊢
      rw [← hJeq] at hp ⊢
      exact isCurveAt_preimage (hc.isSmoothEmbedding s) isOpen_sumDomain hΓs hΓd hp.1 hp.2
  rw [hγr] at hβs hβb
  -- the inside
  set P : Set ℂ := {z | ‖z‖ - 5 ∈ Ioo 0 (1 - η) ∧ g (‖z‖ - 5) < |z.arg|} with hP
  have hPJ : Disjoint P J := disjoint_left.2 fun z hz hzJ => by
    rcases (hJmem z).1 hzJ with ⟨hr | hr, -⟩ | ⟨-, hx⟩
    · linarith [hz.1.1]
    · linarith [hz.1.2]
    · exact hz.2.ne' hx
  set ray : Set ℂ := (fun r : ℝ => polar r 0) '' Ici 0 with hray
  have hrayJ : Disjoint ray J := disjoint_left.2 fun z ⟨r, hr, e⟩ hzJ => by
    subst e
    have hn : ‖polar r 0‖ = r := norm_polar hr 0
    rcases (hJmem _).1 hzJ with ⟨h, hx⟩ | ⟨hy, hx⟩
    · rcases eq_or_lt_of_le (show (0 : ℝ) ≤ r from hr) with rfl | hr'
      · rw [hn] at h
        rcases h with h | h <;> linarith
      · rw [arg_polar hr' ⟨by linarith, hπ.le⟩, abs_zero] at hx
        linarith
    · rcases eq_or_lt_of_le (show (0 : ℝ) ≤ r from hr) with rfl | hr'
      · rw [hn] at hy
        linarith [hy.1]
      · rw [arg_polar hr' ⟨by linarith, hπ.le⟩, abs_zero] at hx
        linarith [(hg _ hy).1]
  have harc : ∀ z ∉ J, z ∉ P →
      ∀ t ∈ Icc (0 : ℝ) 1, polar ‖z‖ (t * z.arg) ∉ J := by
    intro z hzJ hzP t ht hm
    rcases eq_or_ne z 0 with rfl | hz0
    · exact hzJ (by simpa [polar] using hm)
    have hr := norm_pos_iff.2 hz0
    have hb : |t * z.arg| ≤ |z.arg| := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2
    have ha : (polar ‖z‖ (t * z.arg)).arg = t * z.arg := by
      refine arg_polar hr ?_
      rcases le_or_gt 0 z.arg with h | h
      · exact ⟨by nlinarith [ht.1], (mul_le_of_le_one_left h ht.2).trans (Complex.arg_le_pi z)⟩
      · exact ⟨by nlinarith [ht.2, Complex.neg_pi_lt_arg z], by nlinarith [ht.1]⟩
    have hm' := (hJmem _).1 hm
    rw [norm_polar hr.le, ha] at hm'
    have hnot := fun h => hzJ ((hJmem z).2 h)
    rcases hm' with ⟨hr', hx⟩ | ⟨hy, hx⟩
    · exact hnot (.inl ⟨hr', hx.trans hb⟩)
    · rcases eq_or_lt_of_le hy.1 with h | h
      · exact hnot (.inl ⟨.inl (by linarith), by rw [← hg0]; rw [← h] at hx; linarith⟩)
      rcases eq_or_lt_of_le hy.2 with h' | h'
      · exact hnot (.inl ⟨.inr (by linarith), by rw [← hg1]; rw [h'] at hx; linarith⟩)
      have h2 : ¬ g (‖z‖ - 5) < |z.arg| := fun h2 => hzP ⟨⟨h, h'⟩, h2⟩
      exact hnot (.inr ⟨hy, le_antisymm (not_lt.1 h2) (hx ▸ hb)⟩)
  have hrayc : IsPreconnected ray :=
    isPreconnected_Ici.image _ (continuous_polar.comp
      (continuous_id.prodMk continuous_const)).continuousOn
  have hext : IsPreconnected (J ∪ P)ᶜ := by
    refine isPreconnected_of_forall 0 fun z hz => ?_
    rw [mem_compl_iff, mem_union, not_or] at hz
    refine ⟨ray ∪ (fun t => polar ‖z‖ (t * z.arg)) '' Icc 0 1, union_subset ?_ ?_,
      .inl ⟨0, self_mem_Ici, by simp [polar]⟩,
      .inr ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [polar_norm_arg]⟩, ?_⟩
    · rintro w hw (hwJ | ⟨hy, hx⟩)
      · exact disjoint_left.1 hrayJ hw hwJ
      · obtain ⟨r, hr, rfl⟩ := hw
        rcases eq_or_lt_of_le (α := ℝ) hr with rfl | hr'
        · simp [polar] at hy; linarith [hy.1]
        · rw [arg_polar hr' ⟨by linarith, hπ.le⟩, abs_zero] at hx
          linarith [(hg _ (Ioo_subset_Icc_self hy)).1]
    · rintro _ ⟨t, ht, rfl⟩ (hm | ⟨hy, hx⟩)
      · exact harc z hz.1 hz.2 t ht hm
      · rcases eq_or_ne z 0 with rfl | hz0
        · simp [polar] at hy; linarith [hy.1]
        have hr := norm_pos_iff.2 hz0
        rw [norm_polar hr.le] at hy hx
        have : |t * z.arg| ≤ |z.arg| := by
          rw [abs_mul, abs_of_nonneg ht.1]
          exact mul_le_of_le_one_left (abs_nonneg _) ht.2
        refine hz.2 ⟨hy, hx.trans_le ?_⟩
        rw [arg_polar hr (by
          rcases le_or_gt 0 z.arg with h | h
          · exact ⟨by nlinarith [ht.1], (mul_le_of_le_one_left h ht.2).trans (Complex.arg_le_pi z)⟩
          · exact ⟨by nlinarith [ht.2, Complex.neg_pi_lt_arg z], by nlinarith [ht.1]⟩)]
        exact this
    · exact hrayc.union _ (⟨‖z‖, norm_nonneg z, rfl⟩ : polar ‖z‖ 0 ∈ ray)
        ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
        (isPreconnected_Icc.image _ (continuous_polar.comp (continuous_const.prodMk
          (continuous_id.mul continuous_const))).continuousOn)
  have hJ6 : J ⊆ closedBall (0 : ℂ) 7 := fun z hz => by
    rw [mem_closedBall_zero_iff]
    rcases (hJmem z).1 hz with ⟨h | h, -⟩ | ⟨hy, -⟩
    · linarith
    · linarith
    · linarith [hy.2]
  have hfar : ((8 : ℝ) : ℂ) ∈ (J ∪ P)ᶜ ∧ ((8 : ℝ) : ℂ) ∈ Jordan.outside J := by
    have h8 : ‖((8 : ℝ) : ℂ)‖ = 8 := by simp
    have h9 : ((8 : ℝ) : ℂ) ∈ (closedBall (0 : ℂ) 7)ᶜ := by
      rw [mem_compl_iff, mem_closedBall_zero_iff, h8]; norm_num
    refine ⟨?_, Jordan.compl_closedBall_subset_outside hJ6 h9⟩
    rintro (h | ⟨h, -⟩)
    · exact h9 (hJ6 h)
    · rw [h8] at h; linarith [h.2]
  have hout : (J ∪ P)ᶜ ⊆ Jordan.outside J :=
    Jordan.subset_outside_of_isPreconnected hext
      (disjoint_left.2 fun z hz h => hz (.inl h)) hfar.1 hfar.2
  have hinP : Jordan.inside J ⊆ P := fun z hz => by
    by_contra hzP
    exact disjoint_left.1 (Jordan.disjoint_inside_outside J) hz
      (hout fun h => h.elim (disjoint_left.1 (Jordan.disjoint_inside J) hz) hzP)
  have hPc : IsPreconnected P := by
    set m : ℂ := polar (5 + (1 - η) / 2) π
    have hmid : ∀ r ∈ Ioo (5 : ℝ) (6 - η), polar r π ∈ P := fun r hr => by
      have h1 : r - 5 ∈ Ioo 0 (1 - η) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      rw [hP]
      refine ⟨by rwa [norm_polar (by linarith [hr.1])], ?_⟩
      rw [norm_polar (by linarith [hr.1]), arg_polar (by linarith [hr.1]) ⟨by linarith, le_rfl⟩,
        abs_of_pos hπ]
      linarith [(hg _ (Ioo_subset_Icc_self h1)).2]
    refine isPreconnected_of_forall m fun z ⟨hy, hx⟩ => ?_
    have hr : 0 < ‖z‖ := by linarith [hy.1]
    obtain ⟨x, hxI, hxz⟩ : ∃ x ∈ Ioo (g (‖z‖ - 5)) (2 * π - g (‖z‖ - 5)), polar ‖z‖ x = z := by
      have hgp := (hg _ (Ioo_subset_Icc_self hy)).1
      rcases le_or_gt 0 z.arg with h | h
      · rw [abs_of_nonneg h] at hx
        exact ⟨z.arg, ⟨hx, by linarith [Complex.arg_le_pi z, (hg _ (Ioo_subset_Icc_self hy)).2]⟩,
          polar_norm_arg z⟩
      · rw [abs_of_neg h] at hx
        exact ⟨z.arg + 2 * π, ⟨by linarith [Complex.neg_pi_lt_arg z,
          (hg _ (Ioo_subset_Icc_self hy)).2], by linarith⟩, by
          rw [← polar_sub_two_pi, add_sub_cancel_right, polar_norm_arg]⟩
    refine ⟨(fun v => polar ‖z‖ v) '' uIcc x π ∪
        (fun r => polar r π) '' Ioo 5 (6 - η), union_subset ?_ ?_,
      .inr ⟨_, ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩, rfl⟩,
      .inl ⟨x, left_mem_uIcc, hxz⟩, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      have hgp := hg _ (Ioo_subset_Icc_self hy)
      have hv' : v ∈ Ioo (g (‖z‖ - 5)) (2 * π - g (‖z‖ - 5)) :=
        ordConnected_Ioo.uIcc_subset hxI ⟨by linarith [hgp.2], by linarith [hgp.2]⟩ hv
      show polar ‖z‖ v ∈ P
      refine ⟨by rwa [norm_polar hr.le], ?_⟩
      rw [norm_polar hr.le, abs_arg_polar hr ⟨by linarith [hv'.1], by linarith [hv'.2]⟩]
      exact lt_min hv'.1 (by linarith [hv'.2])
    · rintro _ ⟨r, hr', rfl⟩
      exact hmid r hr'
    · exact (isPreconnected_uIcc.image _ (continuous_polar.comp
        (continuous_const.prodMk continuous_id)).continuousOn).union (polar ‖z‖ π)
        ⟨π, right_mem_uIcc, rfl⟩ ⟨‖z‖, ⟨by linarith [hy.1], by linarith [hy.2]⟩, rfl⟩
        (isPreconnected_Ioo.image _ (continuous_polar.comp
          (continuous_id.prodMk continuous_const)).continuousOn)
  have hin : Jordan.inside J = P := by
    have h0 : β₀ 0 ∈ Jordan.inside J := hβb ▸ mem_image_of_mem _ (mem_ball_self one_pos)
    exact Subset.antisymm hinP
      (Jordan.subset_inside_of_isPreconnected hPc hPJ (hinP h0) h0)
  -- the disc, with positive orientation
  obtain ⟨r, hr, hrO⟩ : ∃ r, 1 < r ∧ ball (0 : ℂ) r ⊆ O₀ := by
    obtain ⟨e, he, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hO₀ hball
    exact ⟨1 + e, by linarith, by
      rwa [thickening_closedBall he zero_le_one, add_comm] at hsub⟩
  have hβm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ β₀ (ball 0 r) := hβ₀.contMDiff.contMDiffOn
  obtain ⟨β, hβB, hβS, hβC, hdisc⟩ : ∃ β : ℂ → ℂ, β '' ball 0 1 = β₀ '' ball 0 1 ∧
      β '' sphere 0 1 = β₀ '' sphere 0 1 ∧ β '' closedBall 0 1 = β₀ '' closedBall 0 1 ∧
      BP.IsDisc β (ball 0 r) := by
    rcases BP.isDisc_or_isDisc_conj isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected hβm
      (hβi.mono hrO) (fun z hz => by rw [mfderiv_eq_fderiv]; exact hβd z (hrO hz)) with h | h
    · exact ⟨β₀, rfl, rfl, rfl, h⟩
    · have hB : conj ⁻¹' ball (0 : ℂ) r = ball 0 r := by ext z; simp
      refine ⟨β₀ ∘ conj, ?_, ?_, ?_, hB ▸ h⟩ <;>
      · rw [image_comp]
        congr 1
        ext z
        exact ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw,
          fun hz => ⟨conj z, by simpa using hz, by simp⟩⟩
  have hcell : β '' closedBall 0 1 = P ∪ J := by
    rw [hβC, ← ball_union_sphere, image_union, hβb, hβs, hin]
  refine ⟨β, ball 0 r, hdisc, closedBall_subset_ball hr, ?_, ?_, ?_⟩
  · rw [hcell]
    rintro z (⟨hy, -⟩ | hz)
    · exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · rcases (hJmem z).1 hz with ⟨h | h, -⟩ | ⟨hy, -⟩
      · exact ⟨h.ge, by linarith⟩
      · exact ⟨by linarith, h.le⟩
      · exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · rintro z ⟨hz, hzb⟩
    rcases lt_or_ge ‖z‖ (5 + δ) with h1 | h1
    · exact .inl (.inl (show |‖z‖ - 5| < δ from abs_lt.2 ⟨by linarith [hz.1], by linarith⟩))
    rcases lt_or_ge (6 - δ) ‖z‖ with h2 | h2
    · exact .inl (.inr (show |‖z‖ - 6| < δ from abs_lt.2 ⟨by linarith, by linarith [hz.2]⟩))
    by_cases hzJ : z ∈ J
    · exact hJdom hzJ
    have hy : ‖z‖ - 5 ∈ Ioo 0 (1 - η) := ⟨by linarith, by linarith⟩
    refine hstrand z (Ioo_subset_Icc_self hy) ((not_lt.1 fun h => hzb ?_).trans
      (hg _ (Ioo_subset_Icc_self hy)).2)
    rw [hβB, hβb, hin]
    exact ⟨hy, h⟩
  · rw [hβS, hβs]; exact himage

end FloerTheory.BorderedUniqueness.Lower

end
