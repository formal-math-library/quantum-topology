/-
The condition on the centre of a disc as a condition on a mean.
-/
import Canon.Lemmas.FloerAnalysis.SS.MorseSard
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.CrossedSections
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Counts

/-!
# Dots as means

A condition of codimension two on the centre of a disc is a pair of real conditions on a mean, for
the measure that is concentrated in the centre.  It is cut out transversally and has its sign as a
condition on a mean, too.

## Main definitions and results

* `SeidelSmith.PointCondition.mean`: the two conditions.
* `SeidelSmith.PointCondition.IsRegularAt.mean`: they are cut out transversally.
* `SeidelSmith.PointCondition.fieldSign_mean`: the sign.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory HeegaardFloer FloerAnalysis SingularInstanton

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The points of an open part at which the derivative of a smooth complex function is onto form an
open set. -/
theorem isOpen_surjective_mfderiv {O : Set X} (hO : IsOpen O) {f : X → ℂ}
    (hf : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ f O) :
    IsOpen {x ∈ O | Function.Surjective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) f x)} := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  set e := chartAt (Fin d → ℂ) x
  have hxe : x ∈ e.source := mem_chart_source _ x
  have hs : IsOpen (e.target ∩ e.symm ⁻¹' O) := e.isOpen_inter_preimage_symm hO
  have hg : ContDiffOn ℝ ∞ (f ∘ e.symm) (e.target ∩ e.symm ⁻¹' O) :=
    (hf.comp (contMDiffOn_chart_symm.mono inter_subset_left) fun _ h => h.2).contDiffOn
  have hd : ∀ y ∈ e.source ∩ O, mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) f y =
      (fderiv ℝ (f ∘ e.symm) (e y)).comp (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e y) :=
    fun y hy => by
    have h1 : f =ᶠ[𝓝 y] (f ∘ e.symm) ∘ e := by
      filter_upwards [e.open_source.mem_nhds hy.1] with z hz
      simp [e.left_inv hz]
    have h2 : e y ∈ e.target ∩ e.symm ⁻¹' O :=
      ⟨e.map_source hy.1, by simpa [e.left_inv hy.1] using hy.2⟩
    rw [h1.mfderiv_eq]
    refine (mfderiv_comp y (hg.contDiffAt (hs.mem_nhds h2)
      |>.differentiableAt (by simp)).mdifferentiableAt
        (mdifferentiableAt_atlas (chart_mem_atlas _ _) hy.1)).trans ?_
    rw [mfderiv_eq_fderiv]
    rfl
  have hx2 : e x ∈ e.target ∩ e.symm ⁻¹' O :=
    ⟨e.map_source hxe, by simpa [e.left_inv hxe] using hx.1⟩
  have h3 : Function.Surjective (fderiv ℝ (f ∘ e.symm) (e x)) :=
    Function.Surjective.of_comp (hd x ⟨hxe, hx.1⟩ ▸ hx.2)
  have h4 := ((hg.continuousOn_fderiv_of_isOpen hs (by simp)).continuousAt
    (hs.mem_nhds hx2)).comp (e.continuousAt hxe)
  filter_upwards [h4 (MorseSard.isOpen_setOf_surjective.mem_nhds h3),
    e.open_source.mem_nhds hxe, hO.mem_nhds hx.1] with y h5 h6 h7
  refine ⟨h7, ?_⟩
  rw [hd y ⟨h6, h7⟩]
  exact (show Function.Surjective (fderiv ℝ (f ∘ e.symm) (e y)) from h5).comp
    ((mdifferentiable_chart _).mfderiv_surjective h6)

namespace PointCondition

variable (h : PointCondition d X)

/-- The real and the imaginary part. -/
def parts : ℂ →L[ℝ] Fin 2 → ℝ := ContinuousLinearMap.pi ![Complex.reCLM, Complex.imCLM]

theorem parts_apply (z : ℂ) : parts z = ![z.re, z.im] := by
  ext i
  fin_cases i <;> rfl

theorem surjective_parts : Function.Surjective parts := fun y => by
  refine ⟨⟨y 0, y 1⟩, ?_⟩
  rw [parts_apply]
  ext i
  fin_cases i <;> rfl

/-- The condition on the centre as two conditions on a mean. -/
def mean : MeanCondition d X 2 where
  card := 2
  support := {centre}
  weight := Measure.dirac centre
  source := univ ×ˢ {x ∈ h.source | Function.Surjective (h.form x)}
  toFun a := parts (h.toFun a.2)
  coeff _ := .id ℝ _
  isCompact_support := isCompact_singleton
  support_subset := singleton_subset_iff.2 ⟨by norm_num [centre], mem_univ _⟩
  weight_univ_lt_top := by simp
  weight_compl_support := by simp
  isOpen_source := isOpen_univ.prod (isOpen_surjective_mfderiv h.isOpen_source h.contMDiffOn)
  contMDiffOn_toFun := parts.contMDiff.comp_contMDiffOn
    (h.contMDiffOn.comp contMDiffOn_snd fun _ ha => ha.2.1)
  surjective_mfderiv a ha := by
    have h1 := mfderiv_comp a.2 parts.differentiableAt.mdifferentiableAt
      ((h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds ha.2.1)).mdifferentiableAt (by simp))
    refine h1 ▸ ?_
    rw [parts.mfderiv_eq]
    exact surjective_parts.comp ha.2.2
  continuous_coeff := continuous_const

variable {h} {v : ℝ × ℝ → X}

/-- The two conditions are defined where the function is a submersion at the centre. -/
theorem isDefinedAt_mean : h.mean.IsDefinedAt v ↔
    v centre ∈ h.source ∧ Function.Surjective (h.form (v centre)) :=
  ⟨fun hv => (hv centre rfl).2, fun hv q hq => by
    rw [mem_singleton_iff.1 hq]
    exact ⟨trivial, hv⟩⟩

/-- The mean is the value at the centre. -/
theorem value_mean : h.mean.value v = parts (h.toFun (v centre)) :=
  integral_dirac _ centre

/-- The derivative of the mean is that of the function at the centre. -/
theorem slope_mean (hv : v centre ∈ h.source) (w : ℝ × ℝ → Fin d → ℂ) :
    h.mean.slope v w = parts (h.form (v centre) (w centre)) := by
  have h1 : h.mean.slope v w = h.mean.form centre (v centre) (w centre) := integral_dirac _ centre
  have h2 := mfderiv_comp (v centre) parts.differentiableAt.mdifferentiableAt
    ((h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hv)).mdifferentiableAt (by simp))
  rw [parts.mfderiv_eq] at h2
  exact h1.trans (DFunLike.congr_fun h2 (w centre))

section Regular

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {x y : X} {u : C(Metric.closedBall (0 : ℂ) 1, X)}

/-- Where the condition is cut out transversally the two conditions are defined. -/
theorem IsRegularAt.isDefinedAt_mean {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
    {ρ R : ℝ} (hc : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {ξ : TR.StripSections d p}
    (hξ : TR.IsSectionOf Φ ρ ξ u) (hu : stripForm u centre ∈ h.source)
    (hr : h.IsRegularAt p Tα Tβ J x y u) : h.mean.IsDefinedAt (stripForm u) :=
  PointCondition.isDefinedAt_mean.2 ⟨hu, fun c =>
    let ⟨_, hv⟩ := hr Φ Ψ V W ρ R hc ξ hξ (0, c)
    ⟨_, congrArg Prod.snd hv⟩⟩

/-- **The two conditions are cut out transversally** where the condition is. -/
theorem IsRegularAt.mean (hu : stripForm u centre ∈ h.source)
    (hr : h.IsRegularAt p Tα Tβ J x y u) : h.mean.IsRegularAt p Tα Tβ J x y u :=
  fun Φ Ψ V W ρ R hc ξ hξ => by
    simp only [slope_mean hu]
    exact (Function.surjective_id.prodMap surjective_parts).comp (hr Φ Ψ V W ρ R hc ξ hξ)

end Regular

section Sign

variable {Tα Tβ : Set X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {x y : ↥(Tα ∩ Tβ)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {φ : WhitneyClass Tα Tβ (x : X) y} {u : C(Metric.closedBall (0 : ℂ) 1, X)} {ε : ℤ}

/-- A disc has its sign as a disc with two conditions on a mean, too. -/
theorem HasDotSign.hasFieldSign (hu : stripForm u centre ∈ h.source)
    (hs : h.HasDotSign o J φ u ε) : HasFieldSign o J φ u (h.mean.slope (stripForm u)) ε := by
  obtain ⟨hJ, r, hr, hmap, hl, hb, rfl⟩ := hs
  refine ⟨hJ, r, _, 1, hr, hmap, hl, hb, fun v _ _ => ?_, ?_⟩
  · rw [slope_mean hu, parts_apply, Matrix.one_mulVec, hmap _ centre_mem_strip]
  · rw [Matrix.det_one, sign_one, SignType.coe_one, mul_one]
    rfl

/-- If the two conditions on the mean have a sign, the disc has one as a disc with a condition. -/
theorem exists_hasDotSign (hu : stripForm u centre ∈ h.source)
    (hs : HasFieldSign o J φ u (h.mean.slope (stripForm u)) ε) (hε : ε ≠ 0) :
    ∃ ε', h.HasDotSign o J φ u ε' := by
  obtain ⟨hJ, r, Q, A, hr, hmap, hl, hb, hA, rfl⟩ := hs
  refine ⟨_, hJ, r, hr, hmap, hl, ?_, rfl⟩
  have hdet : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2
    (isUnit_iff_ne_zero.2 fun h0 => hε (by simp [h0]))
  obtain ⟨-, -, -, -, hsol⟩ := (Border.isFraming_mk_iff _ _ _).1 hb
  have hsol' : ∀ f ∈ stripTargets d, ∀ y, ∃! v, v ∈ stripSections d ∧ r.operator J v = f ∧
      Q v = y := fun f hf y => by
    obtain ⟨⟨v, z⟩, hv, huniq⟩ := hsol f hf y
    refine ⟨v, ⟨hv.1, by simpa [Border.extend] using congrArg Prod.fst hv.2,
      by simpa [Border.extend] using congrArg Prod.snd hv.2⟩, fun w hw => ?_⟩
    exact congrArg Prod.fst (huniq (w, z) ⟨hw.1, by simp [Border.extend, hw.2.1, hw.2.2]⟩)
  refine (isFraming_border_iff h r centre_mem_strip (Orientation.isLinearMap_operator r J)).2
    ⟨fun f hf => ?_, fun c => ?_⟩
  · obtain ⟨v, hv, -⟩ := hsol' f hf 0
    exact ⟨v, hv.1, hv.2.1⟩
  · obtain ⟨y, hy⟩ := (Matrix.mulVec_surjective_iff_isUnit.2 hdet) (parts c)
    refine (existsUnique_congr fun v => and_congr_right fun hv => and_congr_right fun h0 => ?_).1
      (hsol' 0 (Orientation.targetSubmodule d).zero_mem y)
    rw [← (Matrix.mulVec_injective_of_isUnit hdet).eq_iff, ← hA v hv h0, hy, slope_mean hu,
      hmap _ centre_mem_strip]
    exact (Function.LeftInverse.injective (g := fun y : Fin 2 → ℝ => (⟨y 0, y 1⟩ : ℂ))
      fun z => by rw [parts_apply]; rfl).eq_iff

/-- **The sign of a disc with a condition** is that of the two conditions on the mean. -/
theorem fieldSign_mean (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hu : stripForm u centre ∈ h.source) :
    fieldSign o J φ u (h.mean.slope (stripForm u)) = h.dotSign o J φ u := by
  by_cases hs : ∃ ε, h.HasDotSign o J φ u ε
  · obtain ⟨ε, hε⟩ := hs
    rw [hε.dotSign_eq hJ, (hε.hasFieldSign hu).fieldSign_eq hJ]
  · have h1 : ∀ ε, ε ≠ 0 → ¬ HasFieldSign o J φ u (h.mean.slope (stripForm u)) ε :=
      fun ε hε h1 => hs (exists_hasDotSign hu h1 hε)
    push Not at hs
    simp [fieldSign, dotSign, hs, h1]

end Sign

end PointCondition

end SeidelSmith
