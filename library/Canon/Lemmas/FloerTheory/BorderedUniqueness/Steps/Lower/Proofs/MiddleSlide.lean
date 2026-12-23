/-
Lemmas only: a band sum is a handleslide of circles isotopic to the cores.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Isotopy
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.SumDisc
import Canon.Lemmas.FloerAnalysis.ISO.BandModel
import Canon.Lemmas.FloerAnalysis.MOV.IsotopyTrans

/-!
# A band sum is a handleslide

The translate of the core of `s` a little to the negative side, the core of `j` and the band sum
bound a pair of pants in the chart of the band sum, so the band sum is one handleslide away from
circles that are isotopic to the waves of the bands.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_slide_bandSum`: the handleslide.
-/

open Set Function Filter Topology Metric Manifold Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsBand IsBandFamily bandCurve)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- The band of the plane about the circle of radius `5 - κ`. -/
private def planeBand (κ : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((4 * p.2 + (5 - κ) : ℝ) : ℂ) * Complex.exp (p.1 * Complex.I)

private theorem norm_planeBand {κ : ℝ} {p : ℝ × ℝ} (h : 0 ≤ 4 * p.2 + (5 - κ)) :
    ‖planeBand κ p‖ = 4 * p.2 + (5 - κ) := by
  rw [planeBand, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg h]

private theorem planeBand_norm_arg (κ : ℝ) (z : ℂ) :
    planeBand κ (z.arg, (‖z‖ - (5 - κ)) / 4) = z := by
  rw [planeBand, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0), sub_add_cancel]
  exact Complex.norm_mul_exp_arg_mul_I z

private theorem isBand_planeBand {κ : ℝ} (hκ : κ < 1) : IsBand (planeBand κ) := by
  have hC : ContDiff ℝ ∞ (planeBand κ) :=
    (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_snd).add contDiff_const)).mul
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp
  have hpos : ∀ {p : ℝ × ℝ}, |p.2| < 1 → 0 < 4 * p.2 + (5 - κ) := fun hp => by
    linarith [(abs_lt.1 hp).1]
  refine ⟨hC.contMDiff, fun s t => ?_, fun p hp => ?_, fun p q hp hq he => ?_⟩
  · simp only [planeBand, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      add_mul (s : ℂ)]
    rw [Complex.exp_periodic (s * Complex.I)]
  · -- a smooth local section makes the differential surjective
    set z₀ := planeBand κ p
    have hn : ‖z₀‖ = 4 * p.2 + (5 - κ) := norm_planeBand (hpos hp).le
    have hz₀ : z₀ ≠ 0 := norm_pos_iff.1 (hn ▸ hpos hp)
    have hexp : Circle.exp z₀.arg = Circle.exp p.1 := Circle.ext <| by
      have h := Complex.norm_mul_exp_arg_mul_I z₀
      rw [hn] at h
      simp only [Circle.coe_exp]
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hpos hp).ne') h
    obtain ⟨A, hA, hA0, -, hev, -⟩ := exists_polarLift hz₀ (p.1 - z₀.arg) (-(5 - κ) / 4)
      one_ne_zero (σ := 1) (σ' := 1 / 4) (by norm_num)
    have hA0' : A z₀ = p := by
      rw [hA0, hn]
      exact Prod.ext (by simp) (by simp only; ring)
    have hsec : planeBand κ ∘ A =ᶠ[𝓝 z₀] id := by
      filter_upwards [hev] with z ⟨t, ht, hAz⟩
      have he' : Circle.exp (p.1 - z₀.arg + t) = Circle.exp z.arg := by
        rw [Circle.exp_add, Circle.exp_sub, hexp, div_self', one_mul, ht]
      have hc := congrArg (fun u : Circle => (u : ℂ)) he'
      simp only [Circle.coe_exp] at hc
      simp only [comp_apply, hAz, one_mul, planeBand, id, hc]
      rw [show 4 * (-(5 - κ) / 4 + 1 / 4 * ‖z‖) + (5 - κ) = ‖z‖ by ring]
      exact Complex.norm_mul_exp_arg_mul_I z
    have hd : (fderiv ℝ (planeBand κ) p).comp (fderiv ℝ A z₀) = ContinuousLinearMap.id ℝ ℂ := by
      rw [← fderiv_id (𝕜 := ℝ) (x := z₀), ← hsec.fderiv_eq,
        fderiv_comp z₀ (hC.differentiable (by simp) _) (hA.differentiableAt (by simp)), hA0']
    have hsurj : Surjective (fderiv ℝ (planeBand κ) p) := fun v =>
      ⟨fderiv ℝ A z₀ v, DFunLike.congr_fun hd v⟩
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ × ℝ)))
      (Eventually.of_forall fun q => hC.contMDiff.contMDiffAt) ?_
    rw [mfderiv_eq_fderiv]
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (planeBand κ) p : ℝ × ℝ →ₗ[ℝ] ℂ))
      (by simp [Complex.finrank_real_complex])).2 hsurj, hsurj⟩
  · have hn := congrArg norm he
    rw [norm_planeBand (hpos hp).le, norm_planeBand (hpos hq).le] at hn
    have h2 : p.2 = q.2 := by linarith
    refine ⟨h2, ?_⟩
    rw [planeBand, planeBand, h2] at he
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hpos hq).ne') he)
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simp at this
    linarith

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {K B : Set S} {G : Fin d → ℝ × ℝ → S} {s j : Fin d} {ψ : ℝ × ℝ → S}
  {u₀ w₀ δ ε η : ℝ} {c : Fin d → Circle → S}

/-- **A band sum is a handleslide** of circles isotopic to any small waves of the bands. -/
theorem exists_slide_bandSum (hG : IsBandFamily K G) (hψ : IsBandPath G B s j ψ u₀ w₀ δ)
    (hψK : Disjoint (pathRect ψ δ 1) K) (hc : IsBandSum G s j ψ u₀ w₀ ε η c) (hε : ε < δ)
    (hη : η < δ) {v : ℝ × ℝ} (hv : |v.1| + |v.2| < 1) :
    ∃ a : Fin d → Circle → S, IsSmoothCircleIsotopy K (bandCurve G v) a ∧
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i)) ∧
      (Pairwise fun i l => Disjoint (range (a i)) (range (a l))) ∧
      IsSmoothHandleslide K a c := by
  obtain ⟨hε0, hη0⟩ := hc.pos
  have hδ := hψ.pos
  have hδ3 := hψ.lt
  set κ := δ / 2 with hκ
  -- the circles before the slide
  set h : Fin d → ℝ → ℝ := fun k _ => if k = s then 1 else 0 with hh
  set a : Fin d → Circle → S :=
      fun k => Manifold.circleDescent (FarFloer.Signs.bandGraph G h (-κ) k) with ha
  have hrange : ∀ k, range (a k) = range fun t => G k (t, if k = s then -κ else 0) := fun k => by
    rw [ha]
    refine (Manifold.range_circleDescent fun t => ?_).trans (congrArg range (funext fun t => ?_))
    · simp only [FarFloer.Signs.bandGraph, hh]
      exact (hG.isBand k).periodic t _
    · simp only [FarFloer.Signs.bandGraph, hh]
      split_ifs <;> simp
  have hsys : Isotopy.IsCircleSystem K (FarFloer.Signs.bandGraph G h (-κ)) :=
    hG.isCircleSystem le_rfl fun k => ⟨id, fun t => -κ * h k t, contDiff_id, fun t => by simp,
      fun t => rfl, contDiff_const.mul contDiff_const, fun t => rfl, fun t => by
        simp only [hh, neg_mul, abs_neg]
        split_ifs <;> simp [hκ, abs_of_pos (half_pos hδ)]
        linarith,
      fun t => by simp [hh], fun t => rfl⟩
  refine ⟨a, ?_, hsys.isSmoothEmbedding_circleDescent, fun i l hil => ?_, ?_⟩
  rotate_left
  · simpa only [ha, Manifold.range_circleDescent (hsys.periodic _)] using hsys.disjoint hil
  rotate_left
  · have h0 : (fun k => Manifold.circleDescent (FarFloer.Signs.bandGraph G h 0 k)) =
        bandCurve G 0 :=
      
      funext fun k => congrArg Manifold.circleDescent (funext fun t => by
        simp [FarFloer.Signs.bandGraph, Isotopy.waveGraph, Isotopy.wave])
    refine MOV.isSmoothCircleIsotopy_trans (hG.isSmoothCircleIsotopy_bandCurve hv
      (v' := 0) (by simp)) (h0 ▸ FarFloer.Signs.isSmoothCircleIsotopy_bandGraph hG
        (h := h) (fun _ => contDiff_const) (fun _ _ => rfl) (a := 0) (b := -κ) ?_)
    intro t ht i u
    have : |t * κ| < 1 := by
      rw [abs_mul, abs_of_nonneg ht.1, abs_of_pos (by rw [hκ]; linarith)]
      nlinarith [ht.2, hκ]
    simp only [hh, deriv_const, mul_zero, abs_zero, zero_lt_one, and_true, zero_add, sub_zero,
      mul_neg, neg_mul, abs_neg]
    split_ifs <;> simp_all
  -- the pair of pants
  obtain ⟨β, O, hβ, hO, hann, hsec, hJim⟩ := exists_sumDisc hG hψ hc hε hη
  obtain ⟨hΓ, hΓd⟩ := sumChart_smooth hψ hG
  set Γ := sumChart G ψ s j u₀ w₀ δ with hΓdef
  set σ := (1 + κ) / 4 with hσ
  have hband := isBand_planeBand (κ := κ) (by rw [hκ]; linarith)
  obtain ⟨U, P₀, hU, hUsub, hP₀i, hP₀, hP₀d, hP3, hP0, hP1, hPimg⟩ :=
    BP.exists_band_pants hband (σ := σ) (by rw [hσ, hκ]; linarith) (by rw [hσ, hκ]; linarith)
      hβ hO (by
        intro z hz
        obtain ⟨h1, h2⟩ := hann hz
        refine ⟨(z.arg, (‖z‖ - (5 - κ)) / 4), ⟨mem_univ _, ?_, ?_⟩, planeBand_norm_arg κ z⟩
        · linarith
        · rw [hσ]; linarith)
  -- the pants lie in the domain
  have hdom : ∀ ζ ∈ discWithHoles 2, P₀ ζ ∈ sumDomain δ := fun ζ hζ => by
    obtain ⟨⟨p, ⟨-, hp⟩, he⟩, hball⟩ := hPimg (mem_image_of_mem _ hζ)
    have hn : ‖P₀ ζ‖ = 4 * p.2 + (5 - κ) := by
      rw [← he, norm_planeBand (by linarith [hp.1])]
    rw [hσ] at hp
    exact hsec ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩, hball⟩
  set U' := U ∩ P₀ ⁻¹' sumDomain δ
  have hU' : IsOpen U' := hP₀.continuousOn.isOpen_inter_preimage hU isOpen_sumDomain
  refine ⟨Equiv.refl _, j, s, hψ.ne.symm, fun l hl => ?_, U', Γ ∘ P₀, hU',
    fun ζ hζ => ⟨hUsub hζ, hdom ζ hζ⟩, ?_, ?_, fun ζ hζ => ?_, ?_, fun l hlj hls => ?_, ?_⟩
  · rw [Equiv.refl_apply, hc.range_other l hl, hrange l, if_neg hl]
  · exact (injOn_sumChart hψ hG).comp (hP₀i.mono inter_subset_left) fun ζ hζ => hζ.2
  · exact hΓ.comp (hP₀.mono inter_subset_left) fun ζ hζ => hζ.2
  · rw [mfderiv_comp ζ ((hΓ.contMDiffAt (isOpen_sumDomain.mem_nhds hζ.2)).mdifferentiableAt
      (by simp)) ((hP₀.contMDiffAt (hU.mem_nhds hζ.1)).mdifferentiableAt (by simp))]
    exact (hΓd _ hζ.2).comp (hP₀d ζ hζ.1)
  · rw [disjoint_left]
    rintro _ ⟨ζ, hζ, rfl⟩
    exact sumChart_notMem hψ hG hψK (hdom ζ hζ)
  · rw [disjoint_left, hrange l, if_neg hls]
    rintro _ ⟨ζ, hζ, rfl⟩ ⟨t, ht⟩
    rcases sumChart_band hψ hG (hdom ζ hζ) (p := (t, 0)) (by simpa using hδ.le) ht.symm with
      ⟨h, -⟩ | ⟨h, -⟩
    exacts [hls h, hlj h]
  · -- the boundary
    have hper : ∀ (k : Fin d) (y : ℝ) {t t' : ℝ}, Circle.exp t = Circle.exp t' →
        G k (t, y) = G k (t', y) := fun k y _ _ h =>
      Manifold.eq_of_circleExp_eq (γ := fun u => G k (u, y))
        (fun u => (hG.isBand k).periodic u y) h
    have hexp : ∀ {r : ℝ} (t : ℝ), 0 < r →
        Circle.exp ((r : ℂ) * Complex.exp (t * Complex.I)).arg = Circle.exp t := fun t hr => by
      rw [Complex.arg_real_mul _ hr, ← Circle.coe_exp, Circle.exp_arg]
    have h3 : (Γ ∘ P₀) '' sphere 0 3 = range (a j) := by
      rw [image_comp, hP3, hrange j, if_neg hψ.ne.symm, ← range_comp]
      have he : ∀ t, Γ (planeBand κ (t, σ)) = G j (w₀ - t, 0) := fun t => by
        have hn : ‖planeBand κ (t, σ)‖ = 6 := by
          rw [norm_planeBand (by rw [hσ]; simp only; linarith), hσ]; simp only; ring
        rw [hΓdef, sumChart_outer hψ (by rw [hn, sub_self, abs_zero]; exact hδ.le), hn, sub_self]
        exact hper j 0 (by
          rw [Circle.exp_sub, Circle.exp_sub, planeBand,
            hexp t (by rw [hσ]; simp only; linarith)])
      exact Subset.antisymm (range_subset_iff.2 fun t => ⟨w₀ - t, (he t).symm⟩)
        (range_subset_iff.2 fun t => ⟨w₀ - t, (he _).trans (by simp)⟩)
    have h0 : (Γ ∘ P₀) '' sphere 0 (1 / 4) = range (a s) := by
      rw [image_comp, hP0, hrange s, if_pos rfl, ← range_comp]
      have he : ∀ t, Γ (planeBand κ (t, 0)) = G s (u₀ + t, -κ) := fun t => by
        have hn : ‖planeBand κ (t, (0 : ℝ))‖ = 5 - κ := by
          rw [norm_planeBand (by simp only; linarith)]; simp
        rw [hΓdef, sumChart_inner (by rw [hn]; linarith), hn, sub_sub_cancel_left]
        exact hper s _ (by
          rw [Circle.exp_add, Circle.exp_add, planeBand, hexp t (by simp only; linarith)])
      exact Subset.antisymm (range_subset_iff.2 fun t => ⟨u₀ + t, (he t).symm⟩)
        (range_subset_iff.2 fun t => ⟨t - u₀, (he _).trans (by simp)⟩)
    have h1 : (Γ ∘ P₀) '' sphere 1 (1 / 4) = range (c s) := by
      rw [image_comp, hP1]
      exact hJim
    rw [h3, h0, h1]
    rfl

end FloerTheory.BorderedUniqueness.Lower

end
