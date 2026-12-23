/-
The derivative of a mean along the translates of a holomorphic disc.
-/
import Canon.Lemmas.FloerApplications.Signs.Transport.ChartVelocity
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.OrbitSetting
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.RegularValues

/-!
# Means along the translates of a disc

The velocity of the translates of a holomorphic disc solves the linearised equation, and the mean of
conditions moves along the translates by its derivative on the velocity.  So regular conditions that
do not change along the translates stay regular with one more condition that does.

## Main results

* `SeidelSmith.MeanCondition.exists_velocity`: the velocity.
* `SeidelSmith.MeanCondition.isRegularAt_map_of_translate`: one more condition.
-/

open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf linearisation)
open scoped Manifold ContDiff Topology ENNReal BoundedContinuousFunction

noncomputable section

namespace SeidelSmith.MeanCondition

variable {d k l : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  (h : MeanCondition d X k) {Tα Tβ : Set X} {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- **The mean along the translates** of a map of the strip changes by its derivative on the
velocity. -/
theorem hasDerivAt_value_translate (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {f : ℝ × ℝ → X}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ f (Ioo 0 1 ×ˢ univ))
    (hW : ∀ q ∈ h.support, (q, f q) ∈ W) (hdef : h.IsDefinedAt f) :
    HasDerivAt (fun t : ℝ => h.value fun q => f (q.1, q.2 + t))
      (h.slope f fun q => GLUB.fibreDeriv Φ (q, Ψ (q, f q)) (GLUB.chartVelocity Ψ f q)) 0 := by
  have : IsFiniteMeasure h.weight := ⟨h.weight_univ_lt_top⟩
  let j : ℝ →L[ℝ] (ℝ × ℝ) →ᵇ ℝ :=
    ContinuousLinearMap.toSpanSingleton ℝ (BoundedContinuousFunction.const (ℝ × ℝ) (1 : ℝ))
  have hj : ∀ t q, j t q = t := fun t q => by simp [j]
  set S : Set ((ℝ × ℝ) × ℝ) := (fun a => a.1.1) ⁻¹' Ioo (0 : ℝ) 1
  have hS : IsOpen S := isOpen_Ioo.preimage (by fun_prop)
  have h1 : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) ∞
      (fun a : (ℝ × ℝ) × ℝ => (a.1, f (a.1.1, a.1.2 + a.2))) S :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk (hf.comp (ContDiff.contMDiff (by fun_prop :
      ContDiff ℝ ∞ fun a : (ℝ × ℝ) × ℝ => (a.1.1, a.1.2 + a.2))).contMDiffOn
        fun a ha => ⟨ha, mem_univ _⟩)
  obtain ⟨hO, hs, hd⟩ := contDiffOn_integral h.isCompact_support h.weight_compl_support
    h.continuous_coeff (h1.continuousOn.isOpen_inter_preimage hS h.isOpen_source)
    (contMDiffOn_iff_contDiffOn.1 (h.contMDiffOn_toFun.comp (h1.mono inter_subset_left)
      fun a ha => ha.2)) j
  have h0 : ∀ q ∈ h.support, (q, j 0 q) ∈ S ∩ (fun a : (ℝ × ℝ) × ℝ =>
      (a.1, f (a.1.1, a.1.2 + a.2))) ⁻¹' h.source := fun q hq => by
    refine ⟨(h.support_subset hq).1, ?_⟩
    simpa [hj] using hdef q hq
  have h2 := ((hs.contDiffAt (hO.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt.hasDerivAt
  rw [hd 0 h0 1] at h2
  simp only [hj] at h2
  refine h2.congr_deriv (integral_congr_ae (h.ae_mem_support.mono fun q hq =>
    congrArg (h.coeff q) ?_))
  obtain ⟨hbV, hb⟩ := hΦ.right_inv _ (hW q hq)
  have h3 := hasFDerivAt_fibre (h := h) hΦ hbV (by rw [hb]; exact hdef q hq)
  rw [hb] at h3
  have h4 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (fun t => f (q.1, t)) q.2 :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × ℝ)) (f := fun t : ℝ => (q.1, t)) q.2
      (hf.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds (h.support_subset hq)))
        (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
  have h5 : HasDerivAt (fun t => Ψ (q, f (q.1, t))) (GLUB.chartVelocity Ψ f q) q.2 :=
    (contMDiffAt_iff_contDiffAt.1 ((hΦ.contMDiffOn_inverse.contMDiffAt (x := (q, f (q.1, q.2)))
      (hΦ.isOpen_target.mem_nhds (hW q hq))).comp q.2 (contMDiffAt_const.prodMk h4))
        |>.differentiableAt (by simp)).hasDerivAt
  have h6 : HasDerivAt (fun t => h.toFun (q, f (q.1, t))) (h.form q (f q)
      (GLUB.fibreDeriv Φ (q, Ψ (q, f q)) (GLUB.chartVelocity Ψ f q))) q.2 := by
    refine (HasFDerivAt.comp_hasDerivAt (f := fun t => Ψ (q, f (q.1, t))) q.2 h3
      h5).congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_const.prodMk h4.continuousAt).preimage_mem_nhds
      (hΦ.isOpen_target.mem_nhds (show (q, f (q.1, q.2)) ∈ W from hW q hq))] with t ht
    exact congrArg (fun a => h.toFun (q, a)) (hΦ.right_inv _ ht).2.symm
  have h7 := HasDerivAt.scomp (0 : ℝ) (by simpa using h6) ((hasDerivAt_id (0 : ℝ)).const_add q.2)
  exact h7.deriv.trans (one_smul _ _)

variable {u : C(closedBall (0 : ℂ) 1, X)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- **The velocity.**  A holomorphic disc is a section of a chart family in which the velocity of
the translates solves the linearised equation, and the mean of conditions moves along the translates
by its derivative on the velocity. -/
theorem exists_velocity [T2Space X] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hu : IsDiscBetween Tα Tβ J x y u) :
    ∃ Φ Ψ V W ρ R, IsDiscChart Tα Tβ x y Φ Ψ V W ρ R ∧ ∃ ξ v : StripSections d p,
      IsSectionOf Φ ρ ξ u ∧ linearisation Φ J ξ v = 0 ∧
        ∀ {k : ℕ} {h : MeanCondition d X k}, h.IsDefinedAt (stripForm u) →
          HasDerivAt (fun t : ℝ => h.value (stripForm (translate t u)))
            (h.slope (stripForm u) fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q)) 0 := by
  obtain ⟨Φ₀, Ψ₀, V₀, W₀, ρ₀, R₀, hD₀, ξ₀, hξ₀⟩ :=
    hT.exists_sectionChart hJ p hu.left_mem hu.right_mem hu.isWhitneyDisk hu.isHolomorphicDisk
  obtain ⟨hsm, hends⟩ :=
    hT.smooth_disc hJ hu.left_mem hu.right_mem hu.isWhitneyDisk hu.isHolomorphicDisk
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, r, hr, hsmall⟩ :=
    GLUB.exists_small_chart hD₀ hu.isWhitneyDisk hsm hends hξ₀
  obtain ⟨v, hv, hvr⟩ := FarFloer.Signs.exists_velocity_kernel hp hp' (hT.isStraightJoining hJ 0) hc
    hu.isWhitneyDisk hu.isHolomorphicDisk hsm hends hξ hr hsmall
  rw [hT.fderiv_equation hJ hp hp' hc hξ] at hv
  refine ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, v, hξ, hv, fun {k h} hdef => ?_⟩
  have hin : ∀ q ∈ h.support, _ := fun q hq => hξ.eq_inverse hc (h.support_subset_strip hq)
  refine ((h.hasDerivAt_value_translate hc (StripDisc.contMDiffOn_stripForm hu.isHolomorphicDisk.1)
    (fun q hq => (hin q hq).1) hdef).congr_deriv (h.slope_congr (fun _ _ => rfl) fun q hq => ?_)
      ).congr_of_eventuallyEq (.of_forall fun t => h.value_congr fun q hq => ?_)
  · rw [(hin q hq).2, hvr (h.support_subset hq)]
  · exact NICE.stripForm_translate t u (h.support_subset_strip hq)

/-- **One more condition.**  Regular linear functions of a mean that do not change along the
translates of a disc stay regular with one more that does. -/
theorem isRegularAt_map_of_translate [T2Space X] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hu : IsDiscBetween Tα Tβ J x y u) (hdef : h.IsDefinedAt (stripForm u))
    {L : (Fin k → ℝ) →L[ℝ] (Fin l → ℝ)} (hL : (h.map L).IsRegularAt p Tα Tβ J x y u)
    {e : Fin k → ℝ} (he : HasDerivAt (fun t : ℝ => h.value (stripForm (translate t u))) e 0)
    (hLe : L e = 0) {L' : (Fin k → ℝ) →L[ℝ] (Fin (l + 1) → ℝ)} {ℓ : (Fin k → ℝ) →L[ℝ] ℝ}
    (hL' : ∀ z, L' z = Fin.append (L z) fun _ => ℓ z) (hℓ : ℓ e ≠ 0) :
    (h.map L').IsRegularAt p Tα Tβ J x y u := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, v, hξ, hv, hve⟩ := exists_velocity hp hp' hT hJ hu
  replace hve := hve hdef
  obtain ⟨Λ, -, hΛ⟩ := exists_slopeForm hp hp' hc hξ hdef
  rw [← hΛ v] at hve
  replace hve := hve.unique he
  refine (h.map L').isRegularAt_of_chart hT hJ hp hp' hu hc hξ fun ⟨f, z⟩ => ?_
  obtain ⟨η, hη⟩ := hL Φ Ψ V W ρ R hc ξ hξ (f, fun i => z (Fin.castAdd 1 i))
  have h1 : linearisation Φ J ξ η = f := congrArg Prod.fst hη
  have h2 := congrArg Prod.snd hη
  simp only [h.slope_map hc hξ hdef, ← hΛ] at h2
  refine ⟨η + ((z (Fin.natAdd l 0) - ℓ (Λ η)) / ℓ e) • v, Prod.ext ?_ ?_⟩
  · simp [h1, hv]
  · simp only [h.slope_map hc hξ hdef, ← hΛ]
    rw [hL', map_add, map_add, map_smul, map_smul, hve, hLe, smul_zero, add_zero, h2, map_add,
      map_smul, smul_eq_mul, div_mul_cancel₀ _ hℓ, add_sub_cancel]
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp
    · simp [Subsingleton.elim i 0]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Linear functions of a function that is a mean near a disc. -/
theorem IsGermAt.map {h : MeanCondition d X k} {M : Set C(closedBall (0 : ℂ) 1, X)}
    {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} (hh : h.IsGermAt M G u)
    (L : (Fin k → ℝ) →L[ℝ] (Fin l → ℝ)) : (h.map L).IsGermAt M (fun w => L (G w)) u := by
  refine ⟨hh.1, ?_⟩
  filter_upwards [hh.2, eventually_nhdsWithin_of_eventually_nhds (eventually_isDefinedAt hh.1)]
    with w h1 h2
  rw [h1, h.value_map L h2]

end SeidelSmith.MeanCondition
