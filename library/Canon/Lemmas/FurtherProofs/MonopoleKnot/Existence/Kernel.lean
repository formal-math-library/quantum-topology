/-
The kernel of the linearised Seiberg-Witten equations at a non-degenerate monopole.
-/
import Canon.Lemmas.SeibergWitten.Generic.GaugeKernel
import Canon.Lemmas.SeibergWitten.Generic.Bootstrap

/-!
# The kernel at a non-degenerate monopole

At a non-degenerate monopole the linearised operator with gauge fixing is onto.  Applied to a pair
in the kernel of the linearised equations this writes the pair as the sum of a gauge direction and
a value of the linearised equations, and the two are orthogonal to each other.  So the kernel
consists of gauge directions.

## Main result

* `SeibergWitten.exists_gaugeDirectionField_eq_of_isNondegenerate`: the kernel.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}
  (he : IsLocalFrameOn I E ∞ e univ)
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)

omit [T2Space M] in
include he in
/-- A continuous pair of vanishing square integral vanishes. -/
theorem eq_zero_of_integral_configurationPairing {w : M → C₇} (hw : Continuous w)
    (h : ∫ x, configurationPairing (w x) (w x) ∂frameVolume e = 0) : w = 0 := by
  have := isOpenPosMeasure_frameVolume he
  have := isLocallyFiniteMeasure_frameVolume he
  have hc := tripleEquiv.continuous.comp (pairToTriple.continuous.comp hw)
  simp only [← inner_tripleEquiv_pairToTriple] at h
  have hz := ((hc.inner hc).ae_eq_iff_eq _ continuous_const).1
    ((integral_eq_zero_iff_of_nonneg (fun x => real_inner_self_nonneg)
      ((hc.inner hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 h)
  refine funext fun x => Prod.ext_iff.2 ?_
  simpa using tripleEquiv.injective
    ((inner_self_eq_zero.1 (congrFun hz x)).trans (map_zero tripleEquiv).symm)

include hu in
/-- **The equation of a non-degenerate monopole has smooth solutions.**  A smooth triple is the
value of the linearised operator with gauge fixing at a smooth triple. -/
theorem exists_linearizedValue_eq (hE : finrank ℝ E = 3)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {f : M → C₇}
    (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f) {c : Configuration he}
    (hc : ∀ᵐ x ∂frameVolume e, c.1 x = (f x, fun i => frameDeriv e i f x))
    (hnd : IsNondegenerate he u η c) {w : M → V₈} (hw : ContMDiff I 𝓘(ℝ, V₈) ∞ w) :
    ∃ b : M → V₈, ContMDiff I 𝓘(ℝ, V₈) ∞ b ∧ ∀ x, linearizedValue he u f b x = w x := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  have hwL : MemLp w 2 (frameVolume e) :=
    hw.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmem : ((w : M → V₈) : (ae (frameVolume e)).Germ V₈) ∈
      squareIntegrableGerms (frameVolume e) V₈ :=
    ⟨hwL.toLp w, Germ.coe_eq.2 hwL.coeFn_toLp⟩
  rw [← hnd.2.2.2] at hmem
  obtain ⟨J, hJ⟩ := hmem
  have hJ' : ∀ᵐ x ∂frameVolume e, linearizationSymbol he u x (f x).1 (f x).2 (J.1 x) = w x := by
    filter_upwards [Germ.coe_eq.1 hJ, hc] with x h1 h2
    rw [h2] at h1
    exact h1
  obtain ⟨b, hb, hJb⟩ := exists_contMDiff_ae_eq_of_solution he hu hE (contMDiff_potentialAt he hu)
    (inner_potentialAt he hu) hf (g := fun x => tripleEquiv (w x))
    ((tripleEquiv : V₈ →L[ℝ] TripleSpace).contMDiff.comp hw) J (by
      filter_upwards [hJ'] with x h1
      rw [← h1, linearizationSymbol_eq_add_cross, map_add, operatorZeroAt_apply,
        potentialAt_apply])
  refine ⟨b, hb, fun x => congrFun (((contMDiff_linearizedValue he hu hf hb).continuous.ae_eq_iff_eq
    (frameVolume e) hw.continuous).1 ?_) x⟩
  have hd : ∀ i, (fun x => (J.1 x).2 i) =ᵐ[frameVolume e] frameDeriv e i b := fun i =>
    (J.2 i).ae_eq ((isWeakFrameDeriv_frameDeriv he i (hb.of_le (by simp))).congr
      (hJb.mono fun x hx => hx.symm) (ae_eq_refl _))
  filter_upwards [hJ', hJb, ae_all_iff.2 hd] with x h1 h2 h3
  rw [← h1, linearizedValue]
  exact congrArg (linearizationSymbol he u x (f x).1 (f x).2)
    (Prod.ext h2.symm (funext fun i => (h3 i).symm))

include hu in
/-- **The kernel of the linearised equations at a non-degenerate monopole** consists of gauge
directions. -/
theorem exists_gaugeDirectionField_eq_of_isNondegenerate (hE : finrank ℝ E = 3)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x])
    {f : M → C₇} (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
    (hf0 : ∀ x, seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x) = 0)
    {c : Configuration he} (hc : ∀ᵐ x ∂frameVolume e, c.1 x = (f x, fun i => frameDeriv e i f x))
    (hnd : IsNondegenerate he u η c) {v : M → C₇} (hv : ContMDiff I 𝓘(ℝ, C₇) ∞ v)
    (hv0 : ∀ x, tripleToPair (linearizationSymbol he u x (f x).1 (f x).2
      (pairJetToTriple (v x, fun i => frameDeriv e i v x))) = 0) :
    ∃ j : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ j ∧ ∀ x, v x = gaugeDirectionField he u f j x := by
  have := isOpenPosMeasure_frameVolume he
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨b, hb, hbv⟩ := exists_linearizedValue_eq he hu hE hf hc hnd
    (pairToTriple.contMDiff.comp hv)
  set p : M → C₇ := fun y => tripleToPair (b y)
  have hp : ContMDiff I 𝓘(ℝ, C₇) ∞ p := tripleToPair.contMDiff.comp hb
  set j : M → ℝ := fun y => (b y).2.2
  have hj : ContMDiff I 𝓘(ℝ) ∞ j := ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))).contMDiff.comp hb
  set G := gaugeDirectionField he u f j
  have hG : ContMDiff I 𝓘(ℝ, C₇) ∞ G := contMDiff_gaugeDirectionField he hu hf hj
  set w : M → C₇ := fun x => tripleToPair (linearizedValue he u f (fun y => pairToTriple (p y)) x)
  have hpt : ContMDiff I 𝓘(ℝ, V₈) ∞ fun y => pairToTriple (p y) := pairToTriple.contMDiff.comp hp
  have hw : ContMDiff I 𝓘(ℝ, C₇) ∞ w :=
    tripleToPair.contMDiff.comp (contMDiff_linearizedValue he hu hf hpt)
  have hwt : ContMDiff I 𝓘(ℝ, V₈) ∞ fun y => pairToTriple (w y) := pairToTriple.contMDiff.comp hw
  -- the pair is the sum of a gauge direction and a value of the linearised equations
  have hsum : v = fun x => w x + G x := funext fun x => by
    have h1 : b = fun y => pairToTriple (p y) + ((0, 0, j y) : V₈) := funext fun y => by
      simp [p, j]
    have h2 := hbv x
    rw [linearizedValue, h1, linearizationSymbol_pair_add_function he x (f x)
      (hp.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp)),
      ← linearizedValue_pairToTriple he f hp] at h2
    have h3 := congrArg tripleToPair h2
    rw [map_add] at h3
    exact h3.symm
  -- the value is in the kernel as well
  have hw0 : ∀ x, tripleToPair (linearizedValue he u f (fun y => pairToTriple (w y)) x) = 0 :=
    fun x => by
      have h1 : ((v x, fun i => frameDeriv e i v x) : C₇ × (Fin 3 → C₇)) =
          (w x, fun i => frameDeriv e i w x) + (G x, fun i => frameDeriv e i G x) := by
        rw [hsum]
        exact Prod.ext rfl (funext fun i => frameDeriv_fun_add e i (hw.mdifferentiableAt (by simp))
          (hG.mdifferentiableAt (by simp)))
      have h2 := hv0 x
      rw [h1, map_add, linearizationSymbol_add, map_add, add_eq_left.2
        (tripleToPair_linearizationSymbol_gaugeDirectionField he hu hη hf hf0 hE hj x)] at h2
      rw [linearizedValue_pairToTriple he f hw, h2]
  have hin : ∀ (a : V₈) (c : C₇), ⟪tripleEquiv a, tripleEquiv (pairToTriple c)⟫ =
      configurationPairing (tripleToPair a) c := fun a c => by
    rw [← inner_tripleEquiv_pairToTriple]
    simp [inner_tripleEquiv 0]
  have hz : w = 0 := eq_zero_of_integral_configurationPairing he hw.continuous (by
    have hsymm := integral_inner_linearizedValue he hu hf hE hpt hwt
    simp only [hin] at hsymm
    rw [hsymm]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [real_inner_comm, hin, hw0]
    simp [configurationPairing])
  exact ⟨j, hj, fun x => by simp [hsum, hz, G]⟩

end SeibergWitten
