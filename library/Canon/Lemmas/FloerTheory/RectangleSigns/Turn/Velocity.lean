/-
The velocity of a value read in a chart family along a rectangle.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Shift
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Transition
import Canon.Lemmas.FloerTheory.RectangleSigns.Setting
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTransition
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedClassical
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedEnds
import Canon.Lemmas.FloerAnalysis.TRI.DiagramRectangleCharts

/-!
# The velocity of the read value

The value of a section at points that move with velocity `μ`, read in the chart family over the
point where they start, moves with the differential of the section at `μ` plus the term of the
base.  It is of class `C¹` on the strip without the punctures and real on the edges.  For the
displacement that decays in the ends it is dominated in `L⁴` there: far in the strip and near both
punctures only the abscissa enters, and the displacement of the abscissa decays.

## Main definitions

* `FloerTheory.RectangleSigns.readVelocity`: the velocity.

## Main results

* `FloerTheory.RectangleSigns.readVelocity_eq`: the velocity in two terms.
* `FloerTheory.RectangleSigns.contDiffOn_readVelocity`: it is of class `C¹`.
* `FloerTheory.RectangleSigns.readVelocity_mem_realSubspace`: it is real on the edges.
* `FloerTheory.RectangleSigns.exists_tail_readVelocity_of_decay`: the tail for a displacement that
  decays in the ends.
* `FloerTheory.RectangleSigns.exists_tail_readVelocity`: **the tail for the turn**.
-/

open Complex Set Metric MeasureTheory Filter HeegaardFloer FloerAnalysis
open FloerAnalysis.Punctured (puncturedStrip scale unscale scale_spec)
open scoped Real ENNReal Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*}

/-- The velocity at `x` of the value of the section `ξ` at points moving with velocity `μ`, read in
the chart over `x`. -/
def readVelocity (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
    (ξ : ℝ × ℝ → Fin d → ℂ) (μ : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) : Fin d → ℂ :=
  fderivWithin ℝ (fun z => Ψ (x, Φ (z, ξ z))) strip x (μ x)

section Chart

variable [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ξ : ℝ × ℝ → Fin d → ℂ} {μ : ℝ × ℝ → ℝ × ℝ}

/-- Over one point the change is defined on the family. -/
theorem diag_mem_turnDomain (hf : GLUA.IsChartFamily Φ Ψ V W) {x : ℝ × ℝ} {v : Fin d → ℂ}
    (hv : (x, v) ∈ V) : ((x, x), v) ∈ turnDomain Φ V W :=
  ⟨hv, (hf.left_inv _ hv).1⟩

/-- **The velocity in two terms.** -/
theorem readVelocity_eq (hf : GLUA.IsChartFamily Φ Ψ V W) {x : ℝ × ℝ} (hx : x ∈ strip)
    (hξ : DifferentiableWithinAt ℝ ξ strip x) (hV : (x, ξ x) ∈ V) :
    readVelocity Φ Ψ ξ μ x = fderivWithin ℝ ξ strip x (μ x) +
      fderiv ℝ (turnTransition Φ Ψ) ((x, x), ξ x) ((0, μ x), 0) := by
  obtain ⟨hD, hτ, -⟩ := contDiffOn_pairChange hf hf
  have hm := diag_mem_turnDomain hf hV
  have hτd := ((hτ.contDiffAt (hD.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt
  have hin : HasFDerivWithinAt (fun z : ℝ × ℝ => ((x, z), ξ z))
      (((0 : ℝ × ℝ →L[ℝ] ℝ × ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ))).prod
        (fderivWithin ℝ ξ strip x)) strip x :=
    ((hasFDerivWithinAt_const x x _).prodMk (hasFDerivWithinAt_id x _)).prodMk
      hξ.hasFDerivWithinAt
  have hc : HasFDerivWithinAt (fun z => Ψ (x, Φ (z, ξ z))) _ strip x :=
    HasFDerivAt.comp_hasFDerivWithinAt (g := turnTransition Φ Ψ) (f := fun z => ((x, z), ξ z)) x
      hτd hin
  have hid : turnField Φ Ψ ((x, x), ξ x) = ContinuousLinearMap.id ℝ (Fin d → ℂ) := by
    refine (hasFDerivAt_pairChange hf hf hm).unique ((hasFDerivAt_id _).congr_of_eventuallyEq ?_)
    filter_upwards [(hf.isOpen_source.preimage
      (Continuous.prodMk continuous_const continuous_id)).mem_nhds (x := ξ x) hV] with w hw
    exact (hf.left_inv _ hw).2
  rw [readVelocity, hc.fderivWithin (TR.uniqueDiffOn_strip x hx)]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply]
  rw [show (((0 : ℝ × ℝ), μ x), fderivWithin ℝ ξ strip x (μ x)) =
      (((0 : ℝ × ℝ), (0 : ℝ × ℝ)), fderivWithin ℝ ξ strip x (μ x)) +
        (((0 : ℝ × ℝ), μ x), (0 : Fin d → ℂ)) by simp, map_add]
  exact congrArg (· + _) (congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) =>
    L (fderivWithin ℝ ξ strip x (μ x))) hid)

/-- **It is of class `C¹`.** -/
theorem contDiffOn_readVelocity (hf : GLUA.IsChartFamily Φ Ψ V W) {C : Finset ℝ}
    (hξ : ContDiffOn ℝ ∞ ξ (puncturedStrip C)) (hμ : ContDiffOn ℝ ∞ μ (puncturedStrip C))
    (hV : ∀ x ∈ puncturedStrip C, (x, ξ x) ∈ V) :
    ContDiffOn ℝ 1 (readVelocity Φ Ψ ξ μ) (puncturedStrip C) := by
  obtain ⟨hD, hτ, -⟩ := contDiffOn_pairChange hf hf
  have hm : ∀ x ∈ puncturedStrip C, ((x, x), ξ x) ∈ turnDomain Φ V W :=
    fun x hx => diag_mem_turnDomain hf (hV x hx)
  have hu : UniqueDiffOn ℝ (puncturedStrip C) := fun x hx =>
    (TR.uniqueDiffOn_strip x hx.1).mono_nhds (nhdsWithin_le_of_mem
      (Punctured.puncturedStrip_mem_nhdsWithin hx))
  have hd : ∀ x ∈ puncturedStrip C,
      fderivWithin ℝ ξ strip x = fderivWithin ℝ ξ (puncturedStrip C) x := fun x hx =>
    (((hξ x hx).differentiableWithinAt (by simp)).hasFDerivWithinAt.mono_of_mem_nhdsWithin
      (Punctured.puncturedStrip_mem_nhdsWithin hx)).fderivWithin (TR.uniqueDiffOn_strip x hx.1)
  have hμ1 : ContDiffOn ℝ 1 μ (puncturedStrip C) := hμ.of_le (by simp)
  have h₁ := ((hξ.fderivWithin hu (m := 1) (WithTop.coe_le_coe.2 le_top)).clm_apply hμ1)
  have h₂ := ((hτ.fderiv_of_isOpen hD (m := 1) (WithTop.coe_le_coe.2 le_top)).comp
    ((contDiffOn_id.prodMk contDiffOn_id).prodMk (hξ.of_le (by simp))) hm).clm_apply
      (((contDiffOn_const (c := (0 : ℝ × ℝ))).prodMk hμ1).prodMk
        (contDiffOn_const (c := (0 : Fin d → ℂ))))
  refine (h₁.add h₂).congr fun x hx => ?_
  rw [readVelocity_eq hf hx.1 (((hξ x hx).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
    (Punctured.puncturedStrip_mem_nhdsWithin hx)) (hV x hx), hd x hx]
  rfl

end Chart

/-- The distance of the point of the half plane from a puncture, cut off near it, is in `L⁴`. -/
theorem memLp_indicator_cornerExp {C : Finset ℝ} (hC : IsSpaced C) {c : ℝ} (hc : c ∈ C) {ε : ℝ}
    (hε : ε ≤ 1 / 24) :
    MemLp ({x : ℝ × ℝ | cornerSize c (equivRealProdCLM.symm x) ≤ ε}.indicator fun x =>
      ‖cornerExp c (equivRealProdCLM.symm x) - 1‖) 4 (puncturedMeasure C) := by
  set S := {x : ℝ × ℝ | cornerSize c (equivRealProdCLM.symm x) ≤ ε}
  set G := S.indicator fun x : ℝ × ℝ => ‖cornerExp c (equivRealProdCLM.symm x) - 1‖
  have hS : MeasurableSet S :=
    (isClosed_le (contDiff_cornerSize c).continuous continuous_const).measurableSet
  have hcont : Continuous fun x : ℝ × ℝ => ‖cornerExp c (equivRealProdCLM.symm x) - 1‖ := by
    unfold cornerExp
    fun_prop
  have hG : Measurable G := hcont.measurable.indicator hS
  obtain ⟨M, hM⟩ := exists_density_le_mul_corner hC
  refine ⟨hG.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num), puncturedMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_puncturedDensity C).ennreal_ofReal
      (hG.enorm.pow_const _)]
  set B := Icc (0 : ℝ) 1 ×ˢ Icc (c - 1) (c + 1)
  refine lt_of_le_of_lt
    (b := ∫⁻ x, B.indicator (fun _ => ENNReal.ofReal (4 * M)) x ∂volume.restrict strip)
    ?_ ?_
  · refine lintegral_mono_ae ((ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono
      fun x hx => ?_)
    simp only [Pi.mul_apply, ENNReal.toReal_ofNat]
    by_cases h : x ∈ S
    · set e := cornerExp c (equivRealProdCLM.symm x) with he
      have hsz : ‖e - 1‖ ^ 2 = cornerSize c (equivRealProdCLM.symm x) :=
        (normSq_eq_norm_sq _).symm
      have hn : ‖e - 1‖ ≤ 1 / 2 := by nlinarith [norm_nonneg (e - 1), h.out]
      have hy : x ∈ B := by
        refine ⟨hx.1, ?_⟩
        have := abs_lt.1 (abs_sub_lt_of_cornerSize_lt (c := c) (z := equivRealProdCLM.symm x)
          (h.out.trans_lt (by linarith)))
        simp [equivRealProdCLM_symm_apply] at this
        exact ⟨by linarith, by linarith⟩
      rw [indicator_of_mem hy, show G x = ‖e - 1‖ from indicator_of_mem h _, enorm_norm,
        ← ofReal_norm, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (zero_le_one.trans (one_le_puncturedDensity C x))]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases eq_or_ne (cornerSize c (equivRealProdCLM.symm x)) 0 with h' | h'
      · rw [show ‖e - 1‖ = 0 by rw [h'] at hsz; simpa using hsz]
        have := M.coe_nonneg
        simp
      have hd := hM c hc x (h.out.trans_lt (by linarith)) h'
      have hne : 0 < ‖e - 1‖ := (norm_nonneg _).lt_of_ne fun h'' => h' (by rw [← hsz, ← h'']; simp)
      rw [cornerDeriv, ← he, norm_div, norm_sub_rev 1 e, div_pow] at hd
      have he1 : ‖e‖ ≤ 2 := by
        have := norm_le_norm_add_norm_sub' e 1
        rw [norm_one] at this
        linarith
      calc puncturedDensity C x * ‖e - 1‖ ^ 4
          ≤ M * (‖e‖ ^ 2 / ‖e - 1‖ ^ 2) * ‖e - 1‖ ^ 4 :=
            mul_le_mul_of_nonneg_right hd (by positivity)
        _ = M * (‖e‖ ^ 2 * ‖e - 1‖ ^ 2) := by field_simp
        _ ≤ M * (2 ^ 2 * 1) := by
            gcongr
            nlinarith [norm_nonneg (e - 1)]
        _ = 4 * M := by ring
    · rw [show G x = 0 from indicator_of_notMem h _]
      simp
  · rw [lintegral_indicator (measurableSet_Icc.prod measurableSet_Icc), setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((Measure.restrict_apply_le _ _).trans_lt
        (isCompact_Icc.prod isCompact_Icc).measure_lt_top)

section Rectangle

variable [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Ta Tb Tc Td : Set X} {k : ℝ} {x₁ x₂ x₃ x₄ : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ} {u : C(closedBall (0 : ℂ) 1, X)} {ξ : ℝ × ℝ → Fin d → ℂ}

/-- The points of a section lie in the family. -/
theorem sectionPoint_mem {δ : ℝ} (H : IsRectangleChart Ta Tb Tc Td k x₁ x₂ x₃ x₄ Φ Ψ V W ρ R)
    (hξ : IsBandSection k Φ ρ δ ξ u) {x : ℝ × ℝ} (hx : x ∈ rectangleStrip k) :
    (x, ξ x) ∈ V ∧ ‖ξ x‖ < ρ := by
  obtain ⟨r, hr, hle⟩ := hξ.1
  exact ⟨H.subset_source ⟨hx, mem_ball_zero_iff.2 ((hle x hx).trans_lt hr)⟩, (hle x hx).trans_lt hr⟩

/-- The section of a smooth rectangle is smooth up to the edges. -/
theorem contDiffOn_section [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    (H : IsRectangleChart Ta Tb Tc Td k x₁ x₂ x₃ x₄ Φ Ψ V W ρ R) (hξ : IsBandSection k Φ ρ 0 ξ u)
    {J : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
    (hu : IsSmoothRectangle Ta Tb Tc Td J x₁ x₂ x₃ x₄ k u) :
    ContDiffOn ℝ ∞ ξ (puncturedStrip ({0, k} : Finset ℝ)) := by
  have hξ' := isBandSection_zero.1 hξ
  rw [← rectangleStrip_eq]
  exact contMDiffOn_iff_contDiffOn.1 <| (H.contMDiffOn_inverse.comp
    (contMDiffOn_id.prodMk (contMDiffOn_stripForm_rectangle hu.2.2))
      fun q hq => (H.inverse_stripForm hξ' hq).1).congr
        fun q hq => (H.inverse_stripForm hξ' hq).2.symm

/-- **It is real on the edges.** -/
theorem readVelocity_mem_realSubspace {δ : ℝ}
    (H : IsRectangleChart Ta Tb Tc Td k x₁ x₂ x₃ x₄ Φ Ψ V W ρ R)
    (hξ : IsBandSection k Φ ρ δ ξ u)
    (hsm : ContDiffOn ℝ ∞ ξ (puncturedStrip ({0, k} : Finset ℝ)))
    (hreal : ∀ x : ℝ × ℝ, x.1 = 0 ∨ x.1 = 1 → ξ x ∈ CR.realSubspace d) {μ : ℝ × ℝ → ℝ × ℝ}
    {x : ℝ × ℝ} (hx : x ∈ puncturedStrip ({0, k} : Finset ℝ)) (he : x.1 = 0 ∨ x.1 = 1)
    (hμ : (μ x).1 = 0) : readVelocity Φ Ψ ξ μ x ∈ CR.realSubspace d := by
  have hf := H.isChartFamily
  have hxr : x ∈ rectangleStrip k := rectangleStrip_eq k ▸ hx
  obtain ⟨hV, hb⟩ := sectionPoint_mem H hξ hxr
  obtain ⟨hD, hτ, -⟩ := contDiffOn_pairChange hf hf
  have hcomp : DifferentiableWithinAt ℝ (fun z => Ψ (x, Φ (z, ξ z))) strip x :=
    (((hτ.contDiffAt (hD.mem_nhds (diag_mem_turnDomain hf hV))).differentiableAt (by simp)
      ).comp_differentiableWithinAt (f := fun z : ℝ × ℝ => ((x, z), ξ z)) x
        (((differentiableWithinAt_const x).prodMk differentiableWithinAt_id).prodMk
          (((hsm x hx).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
            (Punctured.puncturedStrip_mem_nhdsWithin hx))))
  set w := (μ x).2
  rw [readVelocity, show μ x = w • ((0 : ℝ), (1 : ℝ)) by ext <;> simp [hμ, w], map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hl : HasDerivAt (fun s : ℝ => x + s • ((0 : ℝ), (1 : ℝ))) ((0 : ℝ), (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), (1 : ℝ))).const_add x
  have hd : HasDerivAt (fun s : ℝ => Ψ (x, Φ (x + s • ((0 : ℝ), (1 : ℝ)),
      ξ (x + s • ((0 : ℝ), (1 : ℝ))))))
      (fderivWithin ℝ (fun z => Ψ (x, Φ (z, ξ z))) strip x (0, 1)) 0 :=
    hasDerivWithinAt_univ.1 <| hcomp.hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq 0
      hl.hasDerivWithinAt
      (fun s _ => ⟨by simpa using hx.1.1, trivial⟩) (by simp)
  -- near `x` the values stay in the edge of `x`
  obtain ⟨T, hT⟩ : ∃ T : Set X, ∀ᶠ s : ℝ in 𝓝 0, x + s • ((0 : ℝ), (1 : ℝ)) ∈ rectangleStrip k ∧
      ∀ v ∈ ball (0 : Fin d → ℂ) ρ,
        Φ (x + s • ((0 : ℝ), (1 : ℝ)), v) ∈ T ↔ v ∈ realVectors d := by
    obtain ⟨s₀, t₀⟩ := x
    have hc : Continuous fun s : ℝ => t₀ + s := by fun_prop
    have hpt : ∀ s : ℝ, ((s₀, t₀) : ℝ × ℝ) + s • ((0 : ℝ), (1 : ℝ)) = (s₀, t₀ + s) := fun s => by
      simp
    simp only [hpt]
    rcases he with h | h <;> obtain rfl : s₀ = _ := h
    · obtain ⟨hne0, hnek⟩ := (mem_rectangleStrip.1 hxr).2 rfl
      rcases hne0.lt_or_gt with ht | ht
      · refine ⟨Tb, ((hc.tendsto' 0 t₀ (by simp)).eventually (eventually_lt_nhds ht)).mono
          fun s hs => ⟨mem_rectangleStrip.2 ⟨by simp, fun _ => ⟨hs.ne, ?_⟩⟩, H.edge_lower _ hs⟩⟩
        exact (hs.trans H.height_pos).ne
      rcases hnek.lt_or_gt with ht' | ht'
      · refine ⟨Tc, ((hc.tendsto' 0 t₀ (by simp)).eventually
          ((eventually_gt_nhds ht).and (eventually_lt_nhds ht'))).mono fun s hs =>
            ⟨mem_rectangleStrip.2 ⟨by simp, fun _ => ⟨hs.1.ne', hs.2.ne⟩⟩,
              H.edge_middle _ hs.1 hs.2⟩⟩
      · refine ⟨Td, ((hc.tendsto' 0 t₀ (by simp)).eventually (eventually_gt_nhds ht')).mono
          fun s hs => ⟨mem_rectangleStrip.2 ⟨by simp, fun _ => ⟨?_, hs.ne'⟩⟩, H.edge_upper _ hs⟩⟩
        exact (H.height_pos.trans hs).ne'
    · exact ⟨Ta, Eventually.of_forall fun s =>
        ⟨mem_rectangleStrip.2 ⟨by simp, fun h => absurd h one_ne_zero⟩, H.edge_one _⟩⟩
  have hT0 : ∀ v ∈ ball (0 : Fin d → ℂ) ρ, Φ (x, v) ∈ T ↔ v ∈ realVectors d := by
    simpa using hT.self_of_nhds.2
  have hsmall : ∀ᶠ s : ℝ in 𝓝 0,
      ‖Ψ (x, Φ (x + s • ((0 : ℝ), (1 : ℝ)), ξ (x + s • ((0 : ℝ), (1 : ℝ)))))‖ < ρ :=
    hd.continuousAt.norm.eventually_lt_const (by simpa [(hf.left_inv _ hV).2] using hb)
  have hin : ∀ᶠ s : ℝ in 𝓝 0,
      (x, Φ (x + s • ((0 : ℝ), (1 : ℝ)), ξ (x + s • ((0 : ℝ), (1 : ℝ))))) ∈ W := by
    have h1 : Tendsto (fun s : ℝ => x + s • ((0 : ℝ), (1 : ℝ))) (𝓝 0)
        (𝓝[puncturedStrip {0, k}] x) :=
      tendsto_nhdsWithin_iff.2 ⟨(show Continuous fun s : ℝ => x + s • ((0 : ℝ), (1 : ℝ)) by
        fun_prop).tendsto' 0 x (by simp), hT.mono fun s hs => rectangleStrip_eq k ▸ hs.1⟩
    have h2 : ContinuousWithinAt (fun z => (x, Φ (z, ξ z))) (puncturedStrip {0, k}) x :=
      continuousWithinAt_const.prodMk <| (hf.contMDiffOn.continuousOn.continuousAt
        (hf.isOpen_source.mem_nhds hV)).comp_continuousWithinAt (f := fun z => (z, ξ z))
          (continuousWithinAt_id.prodMk (hsm x hx).continuousWithinAt)
    exact (h2.tendsto.comp h1).eventually (hf.isOpen_target.mem_nhds (hf.left_inv _ hV).1)
  refine (Submodule.closed_of_finiteDimensional _).mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope_zero.1 hd) ?_
  filter_upwards [(hT.and (hsmall.and hin)).filter_mono nhdsWithin_le_nhds]
    with s ⟨⟨hs, hsT⟩, hsn, hsW⟩
  refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
  · rw [zero_add]
    have hy := (hf.right_inv _ hsW).2
    exact (hT0 _ (mem_ball_zero_iff.2 hsn)).1 (by
      rw [hy]
      exact (hsT _ (mem_ball_zero_iff.2 (sectionPoint_mem H hξ hs).2)).2
        (hreal _ (by simpa using he)))
  · simpa [(hf.left_inv _ hV).2] using hreal x he

/-- Along a curve of points of the family the derivative of the base is bounded. -/
theorem exists_bound_curve (hf : GLUA.IsChartFamily Φ Ψ V W) {γ : ℝ → ℝ × ℝ} {r : ℝ}
    (hγ : ∀ σ ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ γ σ ∧
      ∀ v : Fin d → ℂ, ‖v‖ ≤ r → (γ σ, v) ∈ V) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ σ ∈ Icc (0 : ℝ) 1, ∀ v : Fin d → ℂ, ‖v‖ ≤ r →
      ‖fderiv ℝ (turnTransition Φ Ψ) ((γ σ, γ σ), v) ((0, fderiv ℝ γ σ 1), 0)‖ ≤ B := by
  obtain ⟨hD, hτ, -⟩ := contDiffOn_pairChange hf hf
  set F := fun q : ℝ × (Fin d → ℂ) =>
    fderiv ℝ (turnTransition Φ Ψ) ((γ q.1, γ q.1), q.2) ((0, fderiv ℝ γ q.1 1), 0)
  have hF : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Fin d → ℂ) r) := fun q hq => by
    have hm := diag_mem_turnDomain hf ((hγ q.1 hq.1).2 q.2 (mem_closedBall_zero_iff.1 hq.2))
    have h₁ : ContinuousAt (fderiv ℝ (turnTransition Φ Ψ)) ((γ q.1, γ q.1), q.2) :=
      (hτ.continuousOn_fderiv_of_isOpen hD (by simp)).continuousAt (hD.mem_nhds hm)
    have h₂ : ContinuousAt (fun q : ℝ × (Fin d → ℂ) => γ q.1) q :=
      (hγ q.1 hq.1).1.continuousAt.comp continuousAt_fst
    have h₃ : ContinuousAt (fun q : ℝ × (Fin d → ℂ) => fderiv ℝ γ q.1 1) q :=
      (((hγ q.1 hq.1).1.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
        continuousAt_const).comp continuousAt_fst
    exact ((h₁.comp (f := fun q : ℝ × (Fin d → ℂ) => ((γ q.1, γ q.1), q.2))
      ((h₂.prodMk h₂).prodMk continuousAt_snd)).clm_apply
        ((continuousAt_const.prodMk h₃).prodMk continuousAt_const)).continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_closedBall 0 r)).exists_bound_of_continuousOn hF
  exact ⟨max B 0, le_max_right _ _, fun σ hσ v hv =>
    (hB (σ, v) ⟨hσ, mem_closedBall_zero_iff.2 hv⟩).trans (le_max_left _ _)⟩

/-- Where the family factors through a curve its derivative in the base is that along the
curve. -/
theorem fderiv_base_eq (hf : GLUA.IsChartFamily Φ Ψ V W) {x : ℝ × ℝ} {v : Fin d → ℂ}
    {σ : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} (hσ : HasFDerivAt σ L x)
    (hγ : ContDiffAt ℝ ∞ γ (σ x)) (hxV : (x, v) ∈ V) (haV : (γ (σ x), v) ∈ V)
    (hmove : ∀ᶠ z in 𝓝 x, (z, v) ∈ V → Φ (z, v) = Φ (γ (σ z), v))
    (hback : ∀ w, (γ (σ x), w) ∈ V → (x, w) ∈ V ∧ Φ (γ (σ x), w) = Φ (x, w)) (w : ℝ × ℝ) :
    fderiv ℝ (turnTransition Φ Ψ) ((x, x), v) ((0, w), 0) =
      L w • fderiv ℝ (turnTransition Φ Ψ) ((γ (σ x), γ (σ x)), v)
        ((0, fderiv ℝ γ (σ x) 1), 0) := by
  obtain ⟨hD, hτ, -⟩ := contDiffOn_pairChange hf hf
  set a := γ (σ x) with ha
  have hin : ContinuousAt (fun z => (a, Φ (γ (σ z), v))) x :=
    continuousAt_const.prodMk <| ContinuousAt.comp (g := Φ) (f := fun z => (γ (σ z), v))
      (hf.contMDiffOn.continuousOn.continuousAt (hf.isOpen_source.mem_nhds haV))
      ((hγ.continuousAt.comp (g := γ) (f := σ) hσ.continuousAt).prodMk continuousAt_const)
  have hev : (fun z => turnTransition Φ Ψ ((x, z), v)) =ᶠ[𝓝 x]
      fun z => turnTransition Φ Ψ ((a, γ (σ z)), v) := by
    filter_upwards [hmove,
      (hf.isOpen_source.preimage (Continuous.prodMk continuous_id continuous_const)).mem_nhds
        (x := x) hxV,
      hin.eventually_mem (hf.isOpen_target.mem_nhds (hf.left_inv _ haV).1)] with z hz hzV hzW
    obtain ⟨hw'V, hw'⟩ := hf.right_inv _ hzW
    simp only at hw'V hw'
    obtain ⟨hxw, hxe⟩ := hback _ hw'V
    show Ψ (x, Φ (z, v)) = Ψ (a, Φ (γ (σ z), v))
    exact (congrArg (fun p => Ψ (x, p)) (((hz hzV).trans hw'.symm).trans hxe)).trans
      (hf.left_inv _ hxw).2
  have h₁ : HasFDerivAt (fun z => turnTransition Φ Ψ ((x, z), v))
      ((fderiv ℝ (turnTransition Φ Ψ) ((x, x), v)).comp
        (((0 : ℝ × ℝ →L[ℝ] ℝ × ℝ).prod (ContinuousLinearMap.id ℝ _)).prod 0)) x :=
    ((hτ.contDiffAt (hD.mem_nhds (diag_mem_turnDomain hf hxV))).differentiableAt
      (by simp)).hasFDerivAt.comp (g := turnTransition Φ Ψ) (f := fun z => ((x, z), v)) x
        (((hasFDerivAt_const x x).prodMk (hasFDerivAt_id x)).prodMk (hasFDerivAt_const v x))
  have hγσ : HasFDerivAt (fun z => γ (σ z)) ((fderiv ℝ γ (σ x)).comp L) x :=
    (hγ.differentiableAt (by simp)).hasFDerivAt.comp x hσ
  have h₂ : HasFDerivAt (fun z => turnTransition Φ Ψ ((a, γ (σ z)), v))
      ((fderiv ℝ (turnTransition Φ Ψ) ((a, a), v)).comp
        (((0 : ℝ × ℝ →L[ℝ] ℝ × ℝ).prod ((fderiv ℝ γ (σ x)).comp L)).prod 0)) x :=
    ((hτ.contDiffAt (hD.mem_nhds (diag_mem_turnDomain hf haV))).differentiableAt
        (by simp)).hasFDerivAt.comp (g := turnTransition Φ Ψ) (f := fun z => ((a, γ (σ z)), v)) x
        (((hasFDerivAt_const a x).prodMk hγσ).prodMk (hasFDerivAt_const v x))
  have key := congrArg (fun M : ℝ × ℝ →L[ℝ] (Fin d → ℂ) => M w)
    (h₁.unique (h₂.congr_of_eventuallyEq hev))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply] at key
  rw [key, show fderiv ℝ γ (σ x) (L w) = L w • fderiv ℝ γ (σ x) 1 by
    rw [← map_smul, smul_eq_mul, mul_one],
    show (((0 : ℝ × ℝ), L w • fderiv ℝ γ (σ x) 1), (0 : Fin d → ℂ)) =
      L w • (((0 : ℝ × ℝ), fderiv ℝ γ (σ x) 1), (0 : Fin d → ℂ)) by simp, map_smul]

/-- Deep at a puncture the term of the base is a bounded multiple of the velocity of the
abscissa there. -/
theorem exists_bound_base_puncture (H : IsRectangleChart Ta Tb Tc Td k x₁ x₂ x₃ x₄ Φ Ψ V W ρ R)
    {r : ℝ} (hr : r < ρ) {c : ℝ} (hc : c ∈ ({0, k} : Finset ℝ)) :
    ∃ T B : ℝ, 0 ≤ B ∧ ∀ x ∈ interior strip, (holoMap (cornerMap c) x).2 < -T →
      ∀ v : Fin d → ℂ, ‖v‖ ≤ r → ∀ w : ℝ × ℝ,
        ‖fderiv ℝ (turnTransition Φ Ψ) ((x, x), v) ((0, w), 0)‖ ≤
          B * |(planeMul (cornerDeriv c (equivRealProdCLM.symm x)) w).1| := by
  obtain ⟨R₀, -, hinv⟩ := exists_cornerInv_rectangle (h := k) H.height_pos
  set T := max R R₀ + 1 with hT
  have hRT : R < T := by linarith [le_max_left R R₀]
  set γ := fun σ : ℝ => holoMap (cornerInv c) (σ, -T)
  have hγ : ∀ σ ∈ Icc (0 : ℝ) 1, γ σ ∈ rectangleStrip k ∧
      holoMap (cornerMap c) (γ σ) = (σ, -T) ∧ ContDiffAt ℝ ∞ γ σ := fun σ hσ => by
    obtain ⟨⟨a₀, b₀, c₀⟩, a₁, b₁, c₁⟩ := hinv σ hσ (-T) (by linarith [le_max_right R R₀])
    rcases Finset.mem_insert.1 hc with hc' | hc'
    · subst hc'
      exact ⟨a₀, by rw [← cornerCoordAt_eq, cornerCoordAt_zero, b₀],
        c₀.comp (g := holoMap (cornerInv 0)) σ (contDiff_id.prodMk contDiff_const).contDiffAt⟩
    · obtain rfl := Finset.mem_singleton.1 hc'
      exact ⟨a₁, by rw [← cornerCoordAt_eq, b₁],
        c₁.comp (g := holoMap (cornerInv c)) σ (contDiff_id.prodMk contDiff_const).contDiffAt⟩
  have hmem : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ v : Fin d → ℂ, ‖v‖ ≤ r → (γ σ, v) ∈ V := fun σ hσ v hv =>
    H.subset_source ⟨(hγ σ hσ).1, mem_ball_zero_iff.2 (hv.trans_lt hr)⟩
  obtain ⟨B, hB0, hB⟩ := exists_bound_curve H.isChartFamily
    fun σ hσ => ⟨(hγ σ hσ).2.2, hmem σ hσ⟩
  refine ⟨T, B, hB0, fun x hx hd v hv w => ?_⟩
  set σ := fun z : ℝ × ℝ => (holoMap (cornerMap c) z).1
  set L := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (planeMul (cornerDeriv c (equivRealProdCLM.symm x)))
  have hσd : HasFDerivAt σ L x :=
    hasFDerivAt_fst.comp x
      (hasFDerivAt_holoMap (hasDerivAt_cornerMap (mem_interior_strip_iff.1 hx)))
  have hσI : ∀ z ∈ interior strip, σ z ∈ Icc (0 : ℝ) 1 := fun z hz =>
    holoMap_cornerMap_fst_mem c (interior_subset hz)
  have hax := hγ (σ x) (hσI x hx)
  have hrect : ∀ z ∈ interior strip, z ∈ rectangleStrip k := fun z hz =>
    rectangleStrip_eq k ▸ Punctured.interior_strip_subset hz
  have hxV : (x, v) ∈ V := H.subset_source ⟨hrect x hx, mem_ball_zero_iff.2 (hv.trans_lt hr)⟩
  have hDopen : IsOpen (interior strip ∩ (fun z => (holoMap (cornerMap c) z).2) ⁻¹' Iio (-T)) :=
    ContinuousOn.isOpen_inter_preimage (fun z hz => ((hasFDerivAt_holoMap (hasDerivAt_cornerMap
      (c := c) (mem_interior_strip_iff.1 hz))).continuousAt.snd).continuousWithinAt)
      isOpen_interior isOpen_Iio
  rw [fderiv_base_eq H.isChartFamily hσd hax.2.2 hxV (hmem _ (hσI x hx) v hv) ?_ ?_ w, norm_smul,
    Real.norm_eq_abs, mul_comm B]
  · exact mul_le_mul_of_nonneg_left (hB _ (hσI x hx) v hv) (abs_nonneg _)
  · filter_upwards [hDopen.mem_nhds ⟨hx, hd⟩] with z hz hzV
    obtain ⟨hm, he, -⟩ := hγ (σ z) (hσI z hz.1)
    exact (H.static_puncture c hc (z, v) _ hzV (hrect z hz.1) hm
      (lt_trans hz.2 (neg_lt_neg hRT)) (by rw [he]; exact neg_lt_neg hRT) (by rw [he])).2
  · exact fun w' hw' => H.static_puncture c hc (γ (σ x), w') x hw' hax.1 (hrect x hx)
      (by rw [hax.2.1]; exact neg_lt_neg hRT) (hd.trans (neg_lt_neg hRT)) (by rw [hax.2.1])

/-- Far in the strip the term of the base is a bounded multiple of the velocity of the
abscissa. -/
theorem exists_bound_base_far (H : IsRectangleChart Ta Tb Tc Td k x₁ x₂ x₃ x₄ Φ Ψ V W ρ R)
    {r : ℝ} (hr : r < ρ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ interior strip, R < |x.2| →
      ∀ v : Fin d → ℂ, ‖v‖ ≤ r → ∀ w : ℝ × ℝ,
        ‖fderiv ℝ (turnTransition Φ Ψ) ((x, x), v) ((0, w), 0)‖ ≤ B * |w.1| := by
  set T := max R k + 1
  have hRT : R < T := by linarith [le_max_left R k]
  have hkT : k < T := by linarith [le_max_right R k]
  have hk := H.height_pos
  have hmem : ∀ t : ℝ, t ≠ 0 → t ≠ k → ∀ σ ∈ Icc (0 : ℝ) 1, ∀ v : Fin d → ℂ, ‖v‖ ≤ r →
      ((σ, t), v) ∈ V := fun t h₀ h₁ σ hσ v hv =>
    H.subset_source ⟨mem_rectangleStrip.2 ⟨hσ, fun _ => ⟨h₀, h₁⟩⟩,
      mem_ball_zero_iff.2 (hv.trans_lt hr)⟩
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_bound_curve H.isChartFamily (γ := fun σ => (σ, T))
    fun σ hσ => ⟨(contDiff_id.prodMk contDiff_const).contDiffAt,
      hmem T (by linarith) hkT.ne' σ hσ⟩
  obtain ⟨B₂, -, hB₂⟩ := exists_bound_curve H.isChartFamily (γ := fun σ => (σ, -T))
    fun σ hσ => ⟨(contDiff_id.prodMk contDiff_const).contDiffAt,
      hmem (-T) (by linarith) (by linarith) σ hσ⟩
  refine ⟨max B₁ B₂, hB₁0.trans (le_max_left _ _), fun x hx hR v hv w => ?_⟩
  have hσ : x.1 ∈ Icc (0 : ℝ) 1 := (interior_subset hx).1
  have hxV : (x, v) ∈ V := H.subset_source
    ⟨rectangleStrip_eq k ▸ Punctured.interior_strip_subset hx,
      mem_ball_zero_iff.2 (hv.trans_lt hr)⟩
  rcases lt_abs.1 hR with h | h
  · rw [fderiv_base_eq H.isChartFamily (γ := fun σ => (σ, T)) hasFDerivAt_fst
      (contDiff_id.prodMk contDiff_const).contDiffAt hxV (hmem T (by linarith) hkT.ne' _ hσ v hv)
      ?_ ?_ w, norm_smul, Real.norm_eq_abs, mul_comm (max B₁ B₂)]
    · exact mul_le_mul_of_nonneg_left ((hB₁ _ hσ v hv).trans (le_max_left _ _)) (abs_nonneg _)
    · filter_upwards [continuous_snd.continuousAt.eventually (eventually_gt_nhds h)] with z hz hzV
      exact (H.static_pos (z, v) T hzV hz hRT).2
    · exact fun w' hw' => H.static_pos ((x.1, T), w') x.2 hw' hRT h
  · rw [fderiv_base_eq H.isChartFamily (γ := fun σ => (σ, -T)) hasFDerivAt_fst
      (contDiff_id.prodMk contDiff_const).contDiffAt hxV
      (hmem (-T) (by linarith) (by linarith) _ hσ v hv)
      ?_ ?_ w, norm_smul, Real.norm_eq_abs, mul_comm (max B₁ B₂)]
    · exact mul_le_mul_of_nonneg_left ((hB₂ _ hσ v hv).trans (le_max_right _ _)) (abs_nonneg _)
    · filter_upwards [continuous_snd.continuousAt.eventually
        (eventually_lt_nhds (show x.2 < -R by linarith))] with z hz hzV
      exact (H.static_neg (z, v) (-T) hzV hz (neg_lt_neg hRT)).2
    · exact fun w' hw' => H.static_neg ((x.1, -T), w') x.2 hw' (neg_lt_neg hRT) (by linarith)

/-- A velocity that is vertical and linear at a puncture: its size and that of the abscissa. -/
theorem norm_le_of_eq_mul_sub_one {c r : ℝ} {z : ℂ} (hz : cornerExp c z - 1 ≠ 0) :
    ‖equivRealProdCLM (I * ((r : ℂ) * (cornerExp c z - 1)))‖ ≤ |r| * ‖cornerExp c z - 1‖ ∧
      |(planeMul (cornerDeriv c z)
        (equivRealProdCLM (I * ((r : ℂ) * (cornerExp c z - 1))))).1| ≤
          |r| * ‖cornerExp c z - 1‖ := by
  set e := cornerExp c z with he
  constructor
  · rw [equivRealProdCLM_apply, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    refine (max_le (abs_re_le_norm _) (abs_im_le_norm _)).trans_eq ?_
    rw [norm_mul, norm_I, one_mul, norm_mul, norm_real, Real.norm_eq_abs]
  · have hpm : ∀ a z : ℂ, (planeMul a (equivRealProdCLM z)).1 = (a * z).re := fun a z => by
      simp [planeMul_apply, equivRealProdCLM_apply]
      ring
    have h1 : (1 : ℂ) - e ≠ 0 := fun h => hz (by rw [show e - 1 = -(1 - e) by ring, h]; simp)
    rw [hpm, cornerDeriv, ← he,
      show e / (1 - e) * (I * ((r : ℂ) * (e - 1))) = (-r : ℂ) * (I * e) by field_simp; ring,
      show ((-r : ℂ) * (I * e)).re = r * e.im by simp, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa using abs_im_le_norm (e - 1)

/-- **The tail.**  In the ends the velocity is dominated in `L⁴` when the displacement is bounded
far in the strip, horizontal there up to an exponentially small term, and vanishes to the first
order at both punctures together with the velocity of the abscissa there. -/
theorem exists_tail_readVelocity_of_decay {hk : 1 / 5 ≤ k}
    (H : IsRectangleChart Ta Tb Tc Td k x₁ x₂ x₃ x₄ Φ Ψ V W ρ R) {η : RectangleW d hk}
    (hξ : IsBandSection k Φ ρ 0 (Punctured.rep η) u)
    (hsm : ContDiffOn ℝ ∞ (Punctured.rep η) (puncturedStrip ({0, k} : Finset ℝ)))
    {μ : ℝ × ℝ → ℝ × ℝ}
    (hfar : ∃ N B : ℝ, ∀ x : ℝ × ℝ, N ≤ |x.2| →
      ‖μ x‖ ≤ B ∧ |(μ x).1| ≤ B * Real.exp (-(π * |x.2|)))
    (hnear : ∀ c ∈ ({0, k} : Finset ℝ), ∃ ε > 0, ∃ B : ℝ, ∀ x ∈ interior strip,
      cornerSize c (equivRealProdCLM.symm x) ≤ ε →
        ‖μ x‖ ≤ B * ‖cornerExp c (equivRealProdCLM.symm x) - 1‖ ∧
          |(planeMul (cornerDeriv c (equivRealProdCLM.symm x)) (μ x)).1| ≤
            B * ‖cornerExp c (equivRealProdCLM.symm x) - 1‖) :
    ∃ g : ℝ × ℝ → ℝ, MemLp g 4 (puncturedMeasure ({0, k} : Finset ℝ)) ∧ ∃ N₀ : ℝ,
      ∀ᵐ x ∂puncturedMeasure ({0, k} : Finset ℝ), (N₀ ≤ |x.2| ∨ ∃ c ∈ ({0, k} : Finset ℝ),
        cornerSize c (equivRealProdCLM.symm x) ≤ Real.exp (-(2 * π * N₀))) →
          ‖readVelocity Φ Ψ (Punctured.rep η) μ x‖ ≤ g x := by
  set C := ({0, k} : Finset ℝ)
  set ξ := Punctured.rep η
  have hk0 : 0 < k := H.height_pos
  have hC : IsSpaced C := isSpaced_pair hk
  obtain ⟨r, hr, hle⟩ := hξ.1
  obtain ⟨Nf, Bf, hNf⟩ := hfar
  obtain ⟨Bb, hBb0, hBb⟩ := exists_bound_base_far H hr
  have hp : ∀ c ∈ C, ∃ ε > 0, ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ interior strip,
      cornerSize c (equivRealProdCLM.symm x) ≤ ε →
      ∀ v : Fin d → ℂ, ‖v‖ ≤ r →
        ‖μ x‖ ≤ A * ‖cornerExp c (equivRealProdCLM.symm x) - 1‖ ∧
        ‖fderiv ℝ (turnTransition Φ Ψ) ((x, x), v) ((0, μ x), 0)‖ ≤
          A * ‖cornerExp c (equivRealProdCLM.symm x) - 1‖ := fun c hc => by
    obtain ⟨T, B, hB0, hB⟩ := exists_bound_base_puncture H hr hc
    obtain ⟨ε, hε, B', hB'⟩ := hnear c hc
    refine ⟨min ε (Real.exp (2 * π * (-T - 1))), lt_min hε (Real.exp_pos _),
      max B' 0 * (1 + B), mul_nonneg (le_max_right _ _) (by linarith), fun x hx hs v hv => ?_⟩
    obtain ⟨h₁, h₂⟩ := hB' x hx (hs.trans (min_le_left _ _))
    have hne : cornerSize c (equivRealProdCLM.symm x) ≠ 0 :=
      (Punctured.interior_strip_subset (C := C) hx).2 c hc
    have hdeep : (holoMap (cornerMap c) x).2 < -T := by
      have h := (Punctured.exp_height_cornerMap hne).trans_le (hs.trans (min_le_right _ _))
      rw [Real.exp_le_exp] at h
      have := le_of_mul_le_mul_left h (by positivity)
      linarith
    have h₃ := (hB x hx hdeep v hv (μ x)).trans (mul_le_mul_of_nonneg_left h₂ hB0)
    have hn := norm_nonneg (cornerExp c (equivRealProdCLM.symm x) - 1)
    have hB1 : B' ≤ max B' 0 := le_max_left _ _
    have hB2 : 0 ≤ max B' 0 := le_max_right _ _
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (by nlinarith) hn),
      h₃.trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by nlinarith) hn)⟩
  obtain ⟨ε₀, hε₀, A₀, hA₀, hp₀⟩ := hp 0 (by simp [C])
  obtain ⟨εk, hεk, Ak, hAk, hpk⟩ := hp k (by simp [C])
  obtain ⟨M, -, hM⟩ := exists_density_le C (δ := 1 / 2) (by norm_num)
  obtain ⟨M₀, hM₀⟩ := exists_density_le_mul_corner hC
  set ε := min (1 / 48) (min ε₀ εk) with hεdef
  have hε : 0 < ε := lt_min (by norm_num) (lt_min hε₀ hεk)
  have hε1 : ε ≤ 1 / 48 := min_le_left _ _
  set N₀ := max (max (max Nf R) (k + 1)) (max 1 (-Real.log ε / (2 * π))) + 1 with hN₀
  have hN : Nf ≤ N₀ ∧ R < N₀ ∧ k + 1 ≤ N₀ ∧ 1 ≤ N₀ ∧ -Real.log ε / (2 * π) ≤ N₀ := by
    have := le_max_left (max (max Nf R) (k + 1)) (max 1 (-Real.log ε / (2 * π)))
    have := le_max_right (max (max Nf R) (k + 1)) (max 1 (-Real.log ε / (2 * π)))
    have := le_max_left (max Nf R) (k + 1)
    have := le_max_right (max Nf R) (k + 1)
    have := le_max_left Nf R
    have := le_max_right Nf R
    have := le_max_left (1 : ℝ) (-Real.log ε / (2 * π))
    have := le_max_right (1 : ℝ) (-Real.log ε / (2 * π))
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  set Gc := fun c : ℝ => {x : ℝ × ℝ | cornerSize c (equivRealProdCLM.symm x) ≤ ε}.indicator
    fun x => ‖cornerExp c (equivRealProdCLM.symm x) - 1‖
  set Sf := {x : ℝ × ℝ | N₀ ≤ |x.2|}
  set Gf := Sf.indicator fun x : ℝ × ℝ => Real.exp (-(π * |x.2|))
  have hdens : ∀ x ∈ Sf, puncturedDensity C x ≤ M := fun x hx => hM x fun c hc => by
    by_contra hlt
    rw [not_le] at hlt
    have := abs_sub_lt_of_cornerSize_lt (c := c) (z := equivRealProdCLM.symm x)
      (hlt.trans_le (by norm_num))
    have hck : |c| ≤ k := by
      rcases Finset.mem_insert.1 hc with rfl | hc
      · simpa using hk0.le
      · rw [Finset.mem_singleton.1 hc, abs_of_pos hk0]
    simp [equivRealProdCLM_symm_apply] at this
    have := abs_sub_abs_le_abs_sub x.2 c
    linarith [hx.out, hN.2.2.1]
  have hGf : MemLp Gf 4 (puncturedMeasure C) := by
    have hSm : MeasurableSet Sf := (isClosed_le continuous_const
      (continuous_abs.comp continuous_snd)).measurableSet
    have he : MemLp (fun x : ℝ × ℝ => Real.exp (-(π * |x.2|))) 4 (volume.restrict strip) := by
      simpa using TR.memLp_exp_decay (p := 4) (by norm_num) (by norm_num) 1 Real.pi_pos
    rw [memLp_indicator_iff_restrict hSm]
    refine MemLp.of_measure_le_smul (c := ((M.toNNReal : ℝ≥0∞))) ENNReal.coe_ne_top ?_ he
    simpa using map_id_punctured_le hSm (M := M.toNNReal)
      fun x hx => (hdens x hx).trans (le_max_left _ _)
  set j := ((η : Lp (TR.Jet d) 4 (puncturedMeasure C)) : ℝ × ℝ → TR.Jet d)
  have hG0 : ∀ c x, 0 ≤ Gc c x := fun c x => indicator_nonneg (fun y _ => norm_nonneg _) x
  have hGf0 : ∀ x, 0 ≤ Gf x := fun x => indicator_nonneg (fun y _ => (Real.exp_pos _).le) x
  refine ⟨fun x => 2 * (√M * max Bf 0 + (A₀ + Ak) * (2 * √M₀)) * ‖j x‖ +
      (A₀ * Gc 0 x + Ak * Gc k x + Bb * max Bf 0 * Gf x),
    ((Lp.memLp _).norm.const_mul _).add
      ((((memLp_indicator_cornerExp hC (by simp [C]) (by linarith)).const_mul _).add
        ((memLp_indicator_cornerExp hC (by simp [C]) (by linarith)).const_mul _)).add
          (hGf.const_mul _)), N₀, ?_⟩
  filter_upwards [Punctured.jet_ae_eq_fderiv η ((hsm.of_le (by simp)).mono
      Punctured.openStrip_subset_puncturedStrip), Punctured.ae_mem_interior C] with x hj hx htail
  have hxp : x ∈ puncturedStrip C := Punctured.interior_strip_subset hx
  have hxr : x ∈ rectangleStrip k := rectangleStrip_eq k ▸ hxp
  have hV : (x, ξ x) ∈ V := (sectionPoint_mem H hξ hxr).1
  have hnx : strip ∈ 𝓝 x := mem_interior_iff_mem_nhds.1 hx
  have hξd : DifferentiableAt ℝ ξ x :=
    ((hsm x hxp).differentiableWithinAt (by simp)).differentiableAt
      (Filter.mem_of_superset ((isOpen_interior.mem_nhds hx)) Punctured.interior_strip_subset)
  obtain ⟨hs0, -, hsu⟩ := scale_spec C x
  have hu0 : 0 ≤ unscale C x := Real.sqrt_nonneg _
  have hpart : ‖fderiv ℝ ξ x (1, 0)‖ ≤ unscale C x * ‖j x‖ ∧
      ‖fderiv ℝ ξ x (0, 1)‖ ≤ unscale C x * ‖j x‖ := by
    have hb : ∀ a : Fin d → ℂ, ‖scale C x • a‖ ≤ ‖j x‖ → ‖a‖ ≤ unscale C x * ‖j x‖ := fun a ha => by
      rw [norm_smul, Real.norm_of_nonneg hs0.le] at ha
      calc ‖a‖ = unscale C x * (scale C x * ‖a‖) := by
            rw [← mul_assoc, mul_comm (unscale C x), hsu, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left ha hu0
    refine ⟨hb _ ?_, hb _ ?_⟩ <;> rw [show j x = _ from hj]
    · exact (norm_fst_le _).trans (norm_snd_le
        (x := (ξ x, scale C x • fderiv ℝ ξ x (1, 0), scale C x • fderiv ℝ ξ x (0, 1))))
    · exact (norm_snd_le _).trans (norm_snd_le
        (x := (ξ x, scale C x • fderiv ℝ ξ x (1, 0), scale C x • fderiv ℝ ξ x (0, 1))))
  -- the part of the section
  have hsec : ∀ w : ℝ × ℝ, ‖fderiv ℝ ξ x w‖ ≤ 2 * (unscale C x * ‖w‖) * ‖j x‖ := fun w => by
    have hw : fderiv ℝ ξ x w = w.1 • fderiv ℝ ξ x (1, 0) + w.2 • fderiv ℝ ξ x (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    rw [hw]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have h1 := mul_le_mul (norm_fst_le w) hpart.1 (norm_nonneg _) (norm_nonneg _)
    have h2 := mul_le_mul (norm_snd_le w) hpart.2 (norm_nonneg _) (norm_nonneg _)
    linarith
  have hj0 := norm_nonneg (j x)
  have hsum : ∀ a b : ℝ, unscale C x * ‖μ x‖ ≤ a → a ≤ √M * max Bf 0 + (A₀ + Ak) * (2 * √M₀) →
      ‖fderiv ℝ (turnTransition Φ Ψ) ((x, x), ξ x) ((0, μ x), 0)‖ ≤ b →
      b ≤ A₀ * Gc 0 x + Ak * Gc k x + Bb * max Bf 0 * Gf x →
      ‖readVelocity Φ Ψ ξ μ x‖ ≤ 2 * (√M * max Bf 0 + (A₀ + Ak) * (2 * √M₀)) * ‖j x‖ +
        (A₀ * Gc 0 x + Ak * Gc k x + Bb * max Bf 0 * Gf x) := fun a b h₁ h₂ h₃ h₄ => by
    rw [readVelocity_eq H.isChartFamily (interior_subset hx) hξd.differentiableWithinAt hV,
      fderivWithin_of_mem_nhds hnx]
    refine (norm_add_le _ _).trans (add_le_add ((hsec (μ x)).trans ?_) (h₃.trans h₄))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h₁.trans h₂) zero_le_two) hj0
  have hnc : ∀ (A : ℝ) c, 0 ≤ A → 0 ≤ A * Gc c x := fun A c hA => mul_nonneg hA (hG0 c x)
  have hBf0 : 0 ≤ Bb * max Bf 0 := mul_nonneg hBb0 (le_max_right _ _)
  have hM0 : 0 ≤ 2 * √M₀ := by positivity
  by_cases hf : N₀ ≤ |x.2|
  · -- far in the strip
    obtain ⟨hμ, hμ1⟩ := hNf x (hN.1.trans hf)
    have hu : unscale C x ≤ √M := Real.sqrt_le_sqrt (hdens x hf)
    refine hsum (√M * max Bf 0) (Bb * max Bf 0 * Gf x)
      (mul_le_mul hu (hμ.trans (le_max_left _ _)) (norm_nonneg _) (Real.sqrt_nonneg _))
      (le_add_of_nonneg_right (mul_nonneg (add_nonneg hA₀ hAk) hM0))
      ((hBb x hx (hN.2.1.trans_le hf) (ξ x) (hle x hxr) (μ x)).trans ?_)
      (le_add_of_nonneg_left (add_nonneg (hnc _ _ hA₀) (hnc _ _ hAk)))
    rw [show Gf x = Real.exp (-(π * |x.2|)) from indicator_of_mem (show x ∈ Sf from hf) _,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hμ1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) hBb0
  obtain ⟨c, hc, hsz⟩ := htail.resolve_left hf
  have hszε : cornerSize c (equivRealProdCLM.symm x) ≤ ε := hsz.trans (by
    rw [← Real.exp_log hε]
    refine Real.exp_le_exp.2 ?_
    have := hN.2.2.2.2
    rw [div_le_iff₀ (by positivity)] at this
    linarith)
  -- near a puncture
  set e := cornerExp c (equivRealProdCLM.symm x) with he
  have hne : cornerSize c (equivRealProdCLM.symm x) ≠ 0 := hxp.2 c hc
  have hsz' : ‖e - 1‖ ^ 2 = cornerSize c (equivRealProdCLM.symm x) := (normSq_eq_norm_sq _).symm
  have hn : ‖e - 1‖ ≤ 1 := by nlinarith [norm_nonneg (e - 1)]
  have hpos : 0 < ‖e - 1‖ := (norm_nonneg _).lt_of_ne fun h => hne (by rw [← hsz', ← h]; simp)
  have hu : unscale C x * ‖e - 1‖ ≤ 2 * √M₀ := by
    have hd := Real.sqrt_le_sqrt (hM₀ c hc x (hszε.trans_lt (by linarith)) hne)
    rw [Real.sqrt_mul M₀.coe_nonneg, Real.sqrt_sq (norm_nonneg _), cornerDeriv, ← he, norm_div,
      norm_sub_rev 1 e, ← mul_div_assoc, le_div_iff₀ hpos] at hd
    have he1 : ‖e‖ ≤ 2 := by
      have := norm_le_norm_add_norm_sub' e 1
      rw [norm_one] at this
      linarith
    exact hd.trans ((mul_le_mul_of_nonneg_left he1 (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _))
  obtain ⟨A, hA, hAA, hGA, h₁, h₂⟩ : ∃ A : ℝ, 0 ≤ A ∧ A ≤ A₀ + Ak ∧
      A * ‖e - 1‖ ≤ A₀ * Gc 0 x + Ak * Gc k x ∧ ‖μ x‖ ≤ A * ‖e - 1‖ ∧
      ‖fderiv ℝ (turnTransition Φ Ψ) ((x, x), ξ x) ((0, μ x), 0)‖ ≤ A * ‖e - 1‖ := by
    have hG : Gc c x = ‖e - 1‖ := indicator_of_mem (a := x) hszε _
    rcases Finset.mem_insert.1 hc with rfl | hc'
    · exact ⟨A₀, hA₀, le_add_of_nonneg_right hAk,
        by rw [hG]; exact le_add_of_nonneg_right (hnc _ _ hAk),
        hp₀ x hx (hszε.trans ((min_le_right _ _).trans (min_le_left _ _))) _ (hle x hxr)⟩
    · obtain rfl := Finset.mem_singleton.1 hc'
      exact ⟨Ak, hAk, le_add_of_nonneg_left hA₀,
        by rw [hG]; exact le_add_of_nonneg_left (hnc _ _ hA₀),
        hpk x hx (hszε.trans ((min_le_right _ _).trans (min_le_right _ _))) _ (hle x hxr)⟩
  refine hsum ((A₀ + Ak) * (2 * √M₀)) (A * ‖e - 1‖) ?_
    (le_add_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _))) h₂
    (hGA.trans (le_add_of_nonneg_right (mul_nonneg hBf0 (hGf0 x))))
  refine (mul_le_mul_of_nonneg_left h₁ hu0).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hu hA).trans (mul_le_mul_of_nonneg_right hAA hM0)

/-- **The tail for the turn.**  In the ends the velocity for the displacement of the turn is
dominated in `L⁴`. -/
theorem exists_tail_readVelocity {hk : 1 / 5 ≤ k}
    (H : IsRectangleChart Ta Tb Tc Td k x₁ x₂ x₃ x₄ Φ Ψ V W ρ R) {η : RectangleW d hk}
    (hξ : IsBandSection k Φ ρ 0 (Punctured.rep η) u)
    (hsm : ContDiffOn ℝ ∞ (Punctured.rep η) (puncturedStrip ({0, k} : Finset ℝ))) :
    ∃ g : ℝ × ℝ → ℝ, MemLp g 4 (puncturedMeasure ({0, k} : Finset ℝ)) ∧ ∃ N₀ : ℝ,
      ∀ᵐ x ∂puncturedMeasure ({0, k} : Finset ℝ), (N₀ ≤ |x.2| ∨ ∃ c ∈ ({0, k} : Finset ℝ),
        cornerSize c (equivRealProdCLM.symm x) ≤ Real.exp (-(2 * π * N₀))) →
          ‖readVelocity Φ Ψ (Punctured.rep η) (turnShift k) x‖ ≤ g x := by
  have hk0 : 0 < k := H.height_pos
  refine exists_tail_readVelocity_of_decay H hξ hsm ?_ fun c hc => ?_
  · obtain ⟨N, hN⟩ := exists_turnShift_far hk0
    exact ⟨N, 1, fun x hx => by simp [hN x hx, Prod.norm_def, Real.exp_nonneg]⟩
  rcases Finset.mem_insert.1 hc with rfl | hc'
  · obtain ⟨ε, hε, h⟩ := exists_turnShift_zero hk0
    refine ⟨ε, hε, |turnRate k * Real.exp (π * k)|, fun x hx hs => ?_⟩
    rw [h x hs]
    exact norm_le_of_eq_mul_sub_one (cornerExp_sub_one_ne_zero (mem_interior_strip_iff.1 hx))
  · obtain rfl := Finset.mem_singleton.1 hc'
    obtain ⟨ε, hε, h⟩ := exists_turnShift_height hk0
    exact ⟨ε, hε, 0, fun x _ hs => by simp [h x hs]⟩

end Rectangle

end FloerTheory.RectangleSigns

end
