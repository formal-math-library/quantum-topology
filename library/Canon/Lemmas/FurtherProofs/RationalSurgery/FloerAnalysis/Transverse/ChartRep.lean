/-
The representative of a section in a chart family.
-/
import Canon.Lemmas.FloerAnalysis.TR.DiscChart
import Canon.Lemmas.FloerAnalysis.TR.SectionSpace.Decay
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Orientation.FrameChange
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Representatives from chart families

A section `ξ` of a chart family `Φ` along the strip gives a representative: the map
`p ↦ Φ (p, ξ p)`, the frame of the fibre derivatives of `Φ` there and the potential of the
equation linearised in the chart.  Where the section solves the equation this representative is
the linearisation at its map, by differentiating the equation in the fibre.

## Main definitions

* `FloerAnalysis.Transverse.chartPotential`, `FloerAnalysis.Transverse.chartRep`.

## Main results

* `FloerAnalysis.Transverse.isLinearization_chartRep`: it is the linearisation.
* `FloerAnalysis.Transverse.contMDiffOn_chartRep_frame`: its frame is smooth.
* `FloerAnalysis.Transverse.frame_image_chartRep`: its frame on the edges.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter ContinuousLinearMap HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Transverse

open _root_.FloerAnalysis

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
  (ξ : ℝ × ℝ → Fin d → ℂ)

/-- The term of order zero of the equation linearised at the section `ξ` of a chart family. -/
def chartPotential (p : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (ContinuousLinearMap.apply ℝ (Fin d → ℂ) (fderivWithin ℝ ξ strip p (0, 1))).comp
      (fderiv ℝ (fun v => GLUB.chartA Φ J (p, v)) (ξ p)) +
    fderiv ℝ (fun v => GLUB.chartB Φ J (p, v)) (ξ p)

/-- The representative of a section of a chart family. -/
def chartRep : StripRep d X :=
  (fun p => Φ (p, ξ p), fun p => GLUB.fibreDeriv Φ (p, ξ p),
    fun p => (GLUB.fibreDeriv Φ (p, ξ p)).inverse, chartPotential Φ J ξ)

theorem map_chartRep (p : ℝ × ℝ) : (chartRep Φ J ξ).map p = Φ (p, ξ p) := rfl

theorem frame_chartRep (p : ℝ × ℝ) :
    (chartRep Φ J ξ).frame p = GLUB.fibreDeriv Φ (p, ξ p) := rfl

theorem potential_chartRep : (chartRep Φ J ξ).potential = chartPotential Φ J ξ := rfl

/-- The operator of the representative of a section is the linearised equation in the chart. -/
theorem operator_chartRep (η : ℝ × ℝ → Fin d → ℂ) {p : ℝ × ℝ} (hp : p ∈ strip) :
    (chartRep Φ J ξ).operator J η p = fderivWithin ℝ η strip p (1, 0) +
      GLUB.chartA Φ J (p, ξ p) (fderivWithin ℝ η strip p (0, 1)) +
        chartPotential Φ J ξ p (η p) := by
  simp only [StripRep.operator, if_pos hp]
  rfl

variable {Φ J ξ} [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The chart family is differentiable at the points of its domain. -/
theorem mdifferentiableAt_chart (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {q : (ℝ × ℝ) × (Fin d → ℂ)} (hq : q ∈ V) :
    MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ q :=
  (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hq)).mdifferentiableAt (by simp)

/-- The part of the domain that a chart of the manifold receives is open, and there the chart
family in this chart is smooth. -/
theorem contDiffOn_chart_comp (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (z : X) :
    IsOpen (V ∩ Φ ⁻¹' (chartAt (Fin d → ℂ) z).source) ∧
      ContDiffOn ℝ ∞ (extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ Φ)
        (V ∩ Φ ⁻¹' (chartAt (Fin d → ℂ) z).source) :=
  ⟨h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen_source
    (chartAt (Fin d → ℂ) z).open_source,
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (I := 𝓘(ℝ, Fin d → ℂ))).comp
      (h.contMDiffOn.mono inter_subset_left) fun _ hq => hq.2)⟩

/-- The frame read in a chart is the fibre derivative of the chart family in that chart. -/
theorem frameInChart_chartRep (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {p : ℝ × ℝ} {z : X}
    (hp : (p, ξ p) ∈ V) (hz : Φ (p, ξ p) ∈ (chartAt (Fin d → ℂ) z).source) :
    (chartRep Φ J ξ).frameInChart z p =
      (fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ Φ) (p, ξ p)).comp
        (inr ℝ (ℝ × ℝ) (Fin d → ℂ)) :=
  ContinuousLinearMap.ext fun _ =>
    (GLUB.fderiv_extChartAt_comp (mdifferentiableAt_chart h hp) hz _).symm

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A point of the strip with a small value lies in the domain. -/
theorem mk_mem_source (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {p : ℝ × ℝ} (hp : p ∈ strip)
    {v : Fin d → ℂ} (hv : ‖v‖ < ρ) : (p, v) ∈ V :=
  h.subset_source ⟨hp, mem_ball_zero_iff.2 hv⟩

/-- The frame of the representative is smooth as a map into the tangent bundle. -/
theorem contMDiffOn_chartRep_frame (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : ContDiffOn ℝ ∞ ξ strip) (hsmall : ∀ p ∈ strip, ‖ξ p‖ < ρ) :
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a => (⟨(chartRep Φ J ξ).map a.1, (chartRep Φ J ξ).frame a.1 a.2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (strip ×ˢ univ) := by
  intro a ha
  set z := Φ (a.1, ξ a.1)
  obtain ⟨hU, hg⟩ := contDiffOn_chart_comp h z
  have hin : ContDiffOn ℝ ∞ (fun b : (ℝ × ℝ) × (Fin d → ℂ) => (b.1, ξ b.1)) (strip ×ˢ univ) :=
    contDiffOn_fst.prodMk (hξ.comp contDiffOn_fst fun b hb => hb.1)
  have hV : ∀ b ∈ strip ×ˢ (univ : Set (Fin d → ℂ)), (b.1, ξ b.1) ∈ V :=
    fun b hb => mk_mem_source h hb.1 (hsmall _ hb.1)
  have hmap : ContMDiffWithinAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun b : (ℝ × ℝ) × (Fin d → ℂ) => Φ (b.1, ξ b.1)) (strip ×ˢ univ) a :=
    h.contMDiffOn.comp hin.contMDiffOn hV a ha
  have hev : ∀ᶠ b in 𝓝[strip ×ˢ univ] a,
      (b.1, ξ b.1) ∈ V ∩ Φ ⁻¹' (chartAt (Fin d → ℂ) z).source :=
    (hin.continuousOn a ha).eventually_mem
      (hU.mem_nhds ⟨hV a ha, mem_chart_source (Fin d → ℂ) z⟩)
  refine ((trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) z).contMDiffWithinAt_iff
    (IM := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ))) (IB := 𝓘(ℝ, Fin d → ℂ))
    (by rw [Bundle.Trivialization.mem_source, TangentBundle.trivializationAt_baseSet]
        exact mem_chart_source (Fin d → ℂ) z)).2 ⟨hmap, contMDiffWithinAt_iff_contDiffWithinAt.2 ?_⟩
  have hd : ContDiffWithinAt ℝ ∞ (fun b : (ℝ × ℝ) × (Fin d → ℂ) =>
      fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ Φ) (b.1, ξ b.1) ((0 : ℝ × ℝ), b.2))
      (strip ×ˢ univ) a :=
    (((hg.fderiv_of_isOpen hU le_rfl).contDiffAt
      (hU.mem_nhds ⟨hV a ha, mem_chart_source (Fin d → ℂ) z⟩)).comp_contDiffWithinAt a
        (hin a ha)).clm_apply (contDiffWithinAt_const.prodMk contDiff_snd.contDiffWithinAt)
  refine hd.congr_of_eventuallyEq_of_mem ?_ ha
  filter_upwards [hev, self_mem_nhdsWithin] with b hb hbs
  rw [GLUB.fderiv_extChartAt_comp (mdifferentiableAt_chart h hb.1) hb.2,
    Orientation.trivializationAt_snd_eq (by rw [extChartAt_source]; exact hb.2)]
  rfl

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- On an edge where the torus is the real vectors, the frame carries the real vectors onto the
velocities of the smooth curves of the torus. -/
theorem frame_image_chartRep (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {p : ℝ × ℝ} {T : Set X}
    (hp : p ∈ strip) (hsmall : ‖ξ p‖ < ρ) (hreal : ξ p ∈ realVectors d)
    (hedge : ∀ v ∈ ball (0 : Fin d → ℂ) ρ, Φ (p, v) ∈ T ↔ v ∈ realVectors d) :
    (chartRep Φ J ξ).frame p '' realVectors d = tangentVectors T ((chartRep Φ J ξ).map p) := by
  have hq : (p, ξ p) ∈ V := mk_mem_source h hp hsmall
  have hcomp : ∀ {γ : ℝ → Fin d → ℂ} {v : Fin d → ℂ}, HasDerivAt γ v 0 → γ 0 = ξ p →
      (show Fin d → ℂ from
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) (fun t => Φ (p, γ t)) 0 (1 : ℝ)) =
        GLUB.fibreDeriv Φ (p, ξ p) v := fun {γ v} hγ h0 => by
    have hd : HasFDerivAt (fun t : ℝ => (p, γ t))
        ((ContinuousLinearMap.toSpanSingleton ℝ ((0 : ℝ × ℝ), v))) 0 :=
      ((hasDerivAt_const (0 : ℝ) p).prodMk hγ).hasFDerivAt
    have hm : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ
        ((fun t : ℝ => (p, γ t)) 0) := by
      show MDifferentiableAt _ _ Φ (p, γ 0)
      rw [h0]
      exact mdifferentiableAt_chart h hq
    have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)))
      (I'' := 𝓘(ℝ, Fin d → ℂ)) 0 hm hd.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hd.fderiv] at hc
    have := ContinuousLinearMap.ext_iff.1 hc (1 : ℝ)
    refine this.trans ?_
    show GLUB.flatDeriv (E := Fin d → ℂ) Φ (p, γ 0) ((1 : ℝ) • ((0 : ℝ × ℝ), v)) = _
    rw [one_smul, h0]
    rfl
  ext w
  rw [mem_image, tangentVectors, mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨e, he, hev⟩ : ∃ e : ℝ, 0 < e ∧ ‖ξ p‖ + e * ‖v‖ < ρ := by
      refine ⟨(ρ - ‖ξ p‖) / (2 * (‖v‖ + 1)), div_pos (sub_pos.2 hsmall) (by positivity), ?_⟩
      have h2 : (ρ - ‖ξ p‖) / (2 * (‖v‖ + 1)) * ‖v‖ ≤ (ρ - ‖ξ p‖) / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [sub_pos.2 hsmall]
      linarith
    set γ : ℝ → Fin d → ℂ := fun t => ξ p + (e * Real.sin (t / e)) • v with hγ
    have hball : ∀ t, ‖γ t‖ < ρ := fun t => by
      refine (norm_add_le _ _).trans_lt (lt_of_le_of_lt ?_ hev)
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos he]
      have := Real.abs_sin_le_one (t / e)
      gcongr
      exact mul_le_of_le_one_right he.le this
    have hγ' : HasDerivAt γ v 0 := by
      have hs : HasDerivAt (fun t : ℝ => e * Real.sin (t / e)) 1 0 := by
        simpa [he.ne'] using (((hasDerivAt_id (0 : ℝ)).div_const e).sin).const_mul e
      exact ((hs.smul_const v).const_add (ξ p)).congr_deriv (one_smul ℝ v)
    refine ⟨fun t => Φ (p, γ t), ?_, ?_, by simp [hγ, map_chartRep],
      hcomp hγ' (by simp [hγ])⟩
    · have hsm : ContDiff ℝ ∞ fun t : ℝ => (p, γ t) := contDiff_const.prodMk
        (contDiff_const.add
          ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const e))).smul
            contDiff_const))
      exact h.contMDiffOn.comp_contMDiff hsm.contMDiff fun t => mk_mem_source h hp (hball t)
    · rintro _ ⟨t, rfl⟩
      exact (hedge _ (mem_ball_zero_iff.2 (hball t))).2 fun k => by
        simp only [hγ, Pi.add_apply, Pi.smul_apply, Complex.add_im, Complex.smul_im, hreal k,
          hv k, smul_zero, add_zero]
  · rintro ⟨c, hc, hcT, hc0, rfl⟩
    obtain ⟨hW, hΨ⟩ := h.left_inv _ hq
    set γ : ℝ → Fin d → ℂ := fun t => Ψ (p, c t)
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (p, c t) ∈ W :=
      ((continuous_const.prodMk hc.continuous).continuousAt).preimage_mem_nhds
        (h.isOpen_target.mem_nhds (by rw [hc0]; exact hW))
    have hγ0 : γ 0 = ξ p := by simp only [γ, hc0]; exact hΨ
    have hγd : ContDiffAt ℝ ∞ γ 0 := by
      refine contMDiffAt_iff_contDiffAt.1 ?_
      refine (h.contMDiffOn_inverse.contMDiffAt (x := (p, c 0)) ?_).comp (0 : ℝ)
        ((contMDiff_const.prodMk hc).contMDiffAt)
      exact h.isOpen_target.mem_nhds (by rw [hc0]; exact hW)
    have hd : HasDerivAt γ (deriv γ 0) 0 := (hγd.differentiableAt (by simp)).hasDerivAt
    have hball : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ ball (0 : Fin d → ℂ) ρ :=
      hγd.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [hγ0]; simpa using hsmall))
    refine ⟨deriv γ 0, fun k => ?_, ?_⟩
    · have hk : (fun t => (γ t k).im) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
        filter_upwards [hev, hball] with t ht htb
        exact (hedge _ htb).1 ((h.right_inv _ ht).2.symm ▸ hcT (mem_range_self t)) k
      exact (((Complex.imCLM.comp (ContinuousLinearMap.proj k)).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) hd).congr_of_eventuallyEq hk.symm).unique (hasDerivAt_const _ _)
    · have he : c =ᶠ[𝓝 0] fun t => Φ (p, γ t) :=
        hev.mono fun t ht => (h.right_inv _ ht).2.symm
      rw [frame_chartRep, he.mfderiv_eq]
      exact (hcomp hd hγ0).symm

/-- The derivative in the fibre of a function smooth on a strip times a ball is smooth. -/
theorem contDiffOn_fderiv_fibre {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : (ℝ × ℝ) × (Fin d → ℂ) → Z} (hF : ContDiffOn ℝ ∞ F (strip ×ˢ ball 0 ρ)) :
    ContDiffOn ℝ ∞ (fun q => fderiv ℝ (fun v => F (q.1, v)) q.2) (strip ×ˢ ball 0 ρ) := by
  have hu : UniqueDiffOn ℝ (strip ×ˢ ball (0 : Fin d → ℂ) ρ) :=
    TR.uniqueDiffOn_strip.prod isOpen_ball.uniqueDiffOn
  refine ((hF.fderivWithin hu le_rfl).clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)))).congr fun q hq => ?_
  have hi : HasFDerivWithinAt (fun v : Fin d → ℂ => (q.1, v))
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)) (ball 0 ρ) q.2 :=
    (hasFDerivAt_prodMk_right q.1 q.2).hasFDerivWithinAt
  exact (((hF.differentiableOn (by simp) q hq).hasFDerivWithinAt.comp q.2 hi
    fun v hv => (⟨hq.1, hv⟩ : (q.1, v) ∈ strip ×ˢ ball (0 : Fin d → ℂ) ρ)).hasFDerivAt
      (isOpen_ball.mem_nhds hq.2)).fderiv

/-- The fibre derivatives of the coefficients at a section. -/
theorem contDiffOn_chartPotential (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) :
    ContDiffOn ℝ ∞ (fun q => GLUB.chartA Φ J q) (strip ×ˢ ball 0 ρ) ∧
      ContDiffOn ℝ ∞ (fun q => GLUB.chartB Φ J q) (strip ×ˢ ball 0 ρ) ∧
      ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) =>
        fderiv ℝ (fun v => GLUB.chartA Φ J (q.1, v)) q.2) (strip ×ˢ ball 0 ρ) ∧
      ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) =>
        fderiv ℝ (fun v => GLUB.chartB Φ J (q.1, v)) q.2) (strip ×ˢ ball 0 ρ) := by
  obtain ⟨hA, hB⟩ := GLUB.contDiffOn_chartA_and_chartB h.isOpen_source h.contMDiffOn
    h.isInvertible hJ
  have hsub : strip ×ˢ ball (0 : Fin d → ℂ) ρ ⊆ V ∩ {q | q.1.1 ∈ Icc (0 : ℝ) 1} :=
    fun q hq => ⟨h.subset_source hq, hq.1.1⟩
  exact ⟨hA.mono hsub, hB.mono hsub, contDiffOn_fderiv_fibre (hA.mono hsub),
    contDiffOn_fderiv_fibre (hB.mono hsub)⟩

/-- At a point where the section solves the equation in the chart, the representative is the
linearisation there. -/
theorem isLinearizedAt_chartRep (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hξ : ContDiffOn ℝ ∞ ξ strip)
    (hsmall : ∀ p ∈ strip, ‖ξ p‖ < ρ) {η : ℝ × ℝ → Fin d → ℂ} (hη : η ∈ stripSections d)
    {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (heq : fderiv ℝ ξ p (1, 0) + GLUB.chartA Φ J (p, ξ p) (fderiv ℝ ξ p (0, 1)) +
      GLUB.chartB Φ J (p, ξ p) = 0) :
    Orientation.IsLinearizedAt (chartRep Φ J ξ) J η p := by
  rw [Orientation.IsLinearizedAt]
  have hps : p ∈ strip := ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩
  have hnhds : strip ∈ 𝓝 p := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
    (prod_mono Ioo_subset_Icc_self Subset.rfl)
  set z := Φ (p, ξ p) with hz
  set q := (p, ξ p) with hq
  obtain ⟨hU, hg⟩ := contDiffOn_chart_comp h z
  have hqU : q ∈ V ∩ Φ ⁻¹' (chartAt (Fin d → ℂ) z).source :=
    ⟨mk_mem_source h hps (hsmall p hps), mem_chart_source (Fin d → ℂ) z⟩
  set g := extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ Φ with hgdef
  have hξd : HasFDerivAt ξ (fderiv ℝ ξ p) p :=
    ((hξ.differentiableOn (by simp) p hps).differentiableAt hnhds).hasFDerivAt
  have hηd : HasFDerivAt η (fderiv ℝ η p) p :=
    ((hη.1.2.1.differentiableOn (by simp) p hps).differentiableAt hnhds).hasFDerivAt
  have hg2 : ContDiffAt ℝ ∞ g q := hg.contDiffAt (hU.mem_nhds hqU)
  have hDg : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) q) q :=
    ((hg2.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
      (by simp)).hasFDerivAt
  have hsym : ∀ a b, fderiv ℝ (fderiv ℝ g) q a b = fderiv ℝ (fderiv ℝ g) q b a := fun a b =>
    ContDiffAt.isSymmSndFDerivAt hg2 (by simp; exact WithTop.coe_le_coe.2 le_top) a b
  set D := fderiv ℝ (fderiv ℝ g) q
  set L := fderiv ℝ g q with hL
  -- the frame in the chart along the section
  have hpair : HasFDerivAt (fun p' => (p', ξ p'))
      ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod (fderiv ℝ ξ p)) p :=
    (hasFDerivAt_id p).prodMk hξd
  have hframe : (fun p' => (chartRep Φ J ξ).frameInChart z p' (η p')) =ᶠ[𝓝 p]
      fun p' => fderiv ℝ g (p', ξ p') ((0 : ℝ × ℝ), η p') := by
    filter_upwards [hnhds, hpair.continuousAt.preimage_mem_nhds (hU.mem_nhds hqU)] with p' hp' hpU
    rw [frameInChart_chartRep h hpU.1 hpU.2]
    rfl
  have hleft : HasFDerivAt (fun p' => fderiv ℝ g (p', ξ p') ((0 : ℝ × ℝ), η p')) _ p :=
    (hDg.comp p hpair).clm_apply ((hasFDerivAt_const (0 : ℝ × ℝ) p).prodMk hηd)
  have hmap : (fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) z ((chartRep Φ J ξ).map p')) =
      fun p' => g (p', ξ p') := rfl
  have hgd : HasFDerivAt g L q := (hg2.differentiableAt (by simp)).hasFDerivAt
  have hmapd : HasFDerivAt (fun p' => g (p', ξ p'))
      (L.comp ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod (fderiv ℝ ξ p))) p := hgd.comp p hpair
  set C := fun w => pathInChart 𝓘(ℝ, Fin d → ℂ) J z (p.1, w) with hC
  have hCeq : C = fun w => coefficients J z (p.1, w) := by
    funext w
    simp only [hC, pathInChart, coefficients, modelWithCornersSelf_coe, range_id,
      mfderivWithin_univ]
    rfl
  have hgz : g q = extChartAt 𝓘(ℝ, Fin d → ℂ) z z := rfl
  have hCz : C (g q) = GLUB.flatPath J p.1 z := by
    rw [hCeq, hgz]
    exact coefficients_self J p.1 z
  have hCd : HasFDerivAt C (fderiv ℝ C (g q)) (g q) := by
    refine DifferentiableAt.hasFDerivAt ?_
    rw [hCeq]
    have hc : ContDiffOn ℝ ∞ (fun w => coefficients J z (p.1, w))
        (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target :=
      (contDiffOn_coefficients hJ.2 z).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun w hw => ⟨Ioo_subset_Icc_self hp.1, hw⟩
    exact (hc.contDiffAt ((isOpen_extChartAt_target z).mem_nhds
      ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).map_source (mem_extChartAt_source z)))).differentiableAt
      (by simp)
  -- the identity of the coefficients, differentiated in the fibre
  obtain ⟨hA, hB, -, -⟩ := contDiffOn_chartPotential h hJ
  have hfib : HasFDerivAt (fun v : Fin d → ℂ => (p, v))
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)) (ξ p) := hasFDerivAt_prodMk_right p (ξ p)
  have hsd : ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      {F : (ℝ × ℝ) × (Fin d → ℂ) → Z}, ContDiffOn ℝ ∞ F (strip ×ˢ ball 0 ρ) →
      HasFDerivAt (fun v => F (p, v)) (fderiv ℝ (fun v => F (p, v)) (ξ p)) (ξ p) := by
    intro Z _ _ F hF
    exact (((hF (p, ξ p) ⟨hps, mem_ball_zero_iff.2 (hsmall p hps)⟩).contDiffAt
      (prod_mem_nhds hnhds (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hsmall p hps))))
      ).differentiableAt (by simp)).hasFDerivAt.comp (ξ p) hfib |>.differentiableAt.hasFDerivAt
  set w := fderiv ℝ ξ p (0, 1) with hw
  set a' := fderiv ℝ (fun v => GLUB.chartA Φ J (p, v)) (ξ p) with ha'
  set b' := fderiv ℝ (fun v => GLUB.chartB Φ J (p, v)) (ξ p) with hb'
  have hid : (fun v => fderiv ℝ g (p, v)
        ((0 : ℝ × ℝ), GLUB.chartA Φ J (p, v) w + GLUB.chartB Φ J (p, v))) =ᶠ[𝓝 (ξ p)]
      fun v => fderiv ℝ g (p, v) (((1 : ℝ), (0 : ℝ)), (0 : Fin d → ℂ)) +
        C (g (p, v)) (fderiv ℝ g (p, v) (((0 : ℝ), (1 : ℝ)), w)) := by
    filter_upwards [hfib.continuousAt.preimage_mem_nhds (hU.mem_nhds hqU)] with v hv
    obtain ⟨hinv, ha, hb⟩ := GLUB.chart_coefficients_eq (J := J)
      (mdifferentiableAt_chart h hv.1) hv.2 (h.isInvertible _ hv.1)
    have hsplit : fderiv ℝ g (p, v) (((0 : ℝ), (1 : ℝ)), w) =
        fderiv ℝ g (p, v) (((0 : ℝ), (1 : ℝ)), (0 : Fin d → ℂ)) +
          fderiv ℝ g (p, v) ((0 : ℝ × ℝ), w) := by
      rw [← map_add]
      simp
    rw [hCeq, hsplit, map_add, show ((0 : ℝ × ℝ), GLUB.chartA Φ J (p, v) w +
      GLUB.chartB Φ J (p, v)) = ((0 : ℝ × ℝ), GLUB.chartA Φ J (p, v) w) +
        ((0 : ℝ × ℝ), GLUB.chartB Φ J (p, v)) by simp, map_add, ha, hb]
    have hs := fun u => hinv.self_apply_inverse u
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at hs ⊢
    rw [hs, hs]
    abel
  have hd₁ : HasFDerivAt (fun v => fderiv ℝ g (p, v))
      (D.comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ))) (ξ p) :=
    hDg.comp (ξ p) hfib
  have hL₁ := hd₁.clm_apply ((hasFDerivAt_const (0 : ℝ × ℝ) (ξ p)).prodMk
    (((hsd hA).clm_apply (hasFDerivAt_const w (ξ p))).add (hsd hB)))
  have hR₁ := (hd₁.clm_apply (hasFDerivAt_const (((1 : ℝ), (0 : ℝ)), (0 : Fin d → ℂ)) (ξ p))).add
    ((hCd.comp (ξ p) (hgd.comp (ξ p) hfib)).clm_apply
      (hd₁.clm_apply (hasFDerivAt_const (((0 : ℝ), (1 : ℝ)), w) (ξ p))))
  have key := ContinuousLinearMap.ext_iff.1
    (hL₁.unique (hR₁.congr_of_eventuallyEq hid)) (η p)
  have hξs : fderiv ℝ ξ p (1, 0) =
      -(GLUB.chartA Φ J (p, ξ p) w + GLUB.chartB Φ J (p, ξ p)) := by
    rw [eq_neg_iff_add_eq_zero, ← add_assoc]
    exact heq
  have hJa : ∀ u, L ((0 : ℝ × ℝ), GLUB.chartA Φ J (p, ξ p) u) =
      GLUB.flatPath J p.1 z (L ((0 : ℝ × ℝ), u)) := fun u => by
    obtain ⟨hinv, ha, -⟩ := GLUB.chart_coefficients_eq (J := J)
      (mdifferentiableAt_chart h hqU.1) hqU.2 (h.isInvertible _ hqU.1)
    rw [hq] at hL
    rw [← hCz, hCeq, ha, hL]
    exact hinv.self_apply_inverse _
  -- both sides
  have hframep : (chartRep Φ J ξ).frame p =
      L.comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)) := by
    have h1 := frameInChart_chartRep (J := J) h hqU.1 hqU.2
    rw [StripRep.frameInChart, map_chartRep] at h1
    rw [← h1, show (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) z) z) = ContinuousLinearMap.id ℝ _ from mfderiv_extChartAt_self]
    rfl
  rw [operator_chartRep Φ J ξ η hps, fderivWithin_of_mem_nhds hnhds, chartPotential,
    fderivWithin_of_mem_nhds hnhds, hframep, map_chartRep, ← hz, hframe.fderiv_eq,
    hleft.fderiv, hmap, hmapd.fderiv]
  show L ((0 : ℝ × ℝ), fderiv ℝ η p (1, 0) + GLUB.chartA Φ J (p, ξ p) (fderiv ℝ η p (0, 1)) +
      (a' (η p) w + b' (η p))) = _ + GLUB.flatPath J p.1 z _ +
        fderiv ℝ C (g q) (L ((0 : ℝ × ℝ), η p)) _
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearMap.flip_apply, add_apply,
    ContinuousLinearMap.id_apply, zero_apply, Function.comp_apply, zero_add,
    map_zero, ← hw, ← ha', ← hb'] at key ⊢
  rw [show fderiv ℝ g (p, ξ p) = L from rfl] at key ⊢
  simp only [Pi.add_apply] at key
  rw [show C (g (p, ξ p)) = _ from hCz] at key
  rw [hsym (((1 : ℝ), (0 : ℝ)), _) _, hsym (((0 : ℝ), (1 : ℝ)), w) _]
  have hs1 : ∀ u, L ((0 : ℝ × ℝ), fderiv ℝ η p (1, 0) + u) =
      L ((0 : ℝ × ℝ), fderiv ℝ η p (1, 0)) + L ((0 : ℝ × ℝ), u) := fun u => by
    rw [← map_add]; simp
  have hspl : ∀ u v : Fin d → ℂ, L ((0 : ℝ × ℝ), u + v) = L (0, u) + L (0, v) := fun u v => by
    rw [← map_add]; simp
  simp only [hspl, hJa, map_add] at key ⊢
  have hD1 : D ((0 : ℝ × ℝ), η p) (((1 : ℝ), (0 : ℝ)), fderiv ℝ ξ p (1, 0)) =
      D ((0 : ℝ × ℝ), η p) (((1 : ℝ), (0 : ℝ)), (0 : Fin d → ℂ)) -
        D ((0 : ℝ × ℝ), η p) ((0 : ℝ × ℝ), GLUB.chartA Φ J (p, ξ p) w +
          GLUB.chartB Φ J (p, ξ p)) := by
    rw [hξs, ← map_sub]
    simp
  rw [hD1]
  linear_combination (norm := module) key

/-- **Linearisation.**  Where the section solves the equation in the chart, the representative is
the linearisation at its map. -/
theorem isLinearization_chartRep (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hξ : ContDiffOn ℝ ∞ ξ strip)
    (hsmall : ∀ p ∈ strip, ‖ξ p‖ < ρ)
    (heq : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), fderiv ℝ ξ p (1, 0) +
      GLUB.chartA Φ J (p, ξ p) (fderiv ℝ ξ p (0, 1)) + GLUB.chartB Φ J (p, ξ p) = 0) :
    (chartRep Φ J ξ).IsLinearization J :=
  fun _ hη p hp => isLinearizedAt_chartRep h hJ hξ hsmall hη hp (heq p hp)

end FurtherProofs.RationalSurgery.FloerAnalysis.Transverse
