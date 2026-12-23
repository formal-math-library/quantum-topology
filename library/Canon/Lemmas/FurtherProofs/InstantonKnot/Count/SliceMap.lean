/-
The equation with gauge fixing as a map of Banach spaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.SmoothJets

/-!
# Slice maps

Near a field the equation with gauge fixing and the conditions form one continuous map on the
variations of class `L²_1`.  It is determined by its values at smooth variations.

## Main definition

* `FurtherProofs.InstantonKnot.Problem.IsSliceMap z S`: the map `S` is the equation with gauge
  fixing near `z`.

## Main results

* `FurtherProofs.InstantonKnot.Problem.IsSliceMap.eq`: the map is determined.
* `FurtherProofs.InstantonKnot.Problem.IsSliceMap.isLinearization`: its derivative is the
  linearised problem.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
  [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The map `S` is the equation with gauge fixing near `z`, together with the conditions, for the
variations of class `L²_1`. -/
structure IsSliceMap (P : Problem 𝒯 Λ Φ) (z : Λ × (M → V))
    (S : Λ × 𝒯.bundle.jets → Lp D 2 T.volume × Φ) : Prop where
  continuous : Continuous S
  apply_eq (l : Λ) {J : 𝒯.bundle.jets} {w : M → D} : 𝒯.bundle.IsJet J.1 w →
    let y := (l, fun x => 𝒯.inclusion (w x))
    (∀ᵐ x ∂T.volume, 𝒯.inclusion ((S (l, J)).1 x) = P.sliceEquation z y x) ∧
      (S (l, J)).2 = P.condition (z + y).1 (z + y).2

variable {P : Problem 𝒯 Λ Φ} {z : Λ × (M → V)} {S S' : Λ × 𝒯.bundle.jets → Lp D 2 T.volume × Φ}

namespace IsSliceMap

omit [NormedSpace ℝ Λ] [NormedSpace ℝ Φ] in
/-- **The slice map is determined.** -/
theorem eq (h : P.IsSliceMap z S) (h' : P.IsSliceMap z S') : S = S' := by
  refine DenseRange.equalizer (f := Prod.map id 𝒯.bundle.smoothJet)
    (denseRange_id.prodMap MetricBundle.denseRange_smoothJet) h.continuous h'.continuous
    (funext fun p => ?_)
  have hw := MetricBundle.isJet_smoothJet p.2
  refine Prod.ext (Lp.ext ?_) ((h.apply_eq p.1 hw).2.trans (h'.apply_eq p.1 hw).2.symm)
  filter_upwards [(h.apply_eq p.1 hw).1, (h'.apply_eq p.1 hw).1] with x h1 h2
  exact 𝒯.inclusion.injective (h1.trans h2.symm)

/-- **The derivative of the slice map** is the linearised problem. -/
theorem isLinearization (h : P.IsSliceMap z S)
    {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ} (hS : HasFDerivAt S L 0)
    (hd : ∀ (l : Λ) (J : 𝒯.bundle.jets) (w : M → D), 𝒯.bundle.IsJet J.1 w → ∀ᵐ x ∂T.volume,
      DifferentiableAt ℝ (fun s : ℝ => P.sliceEquation z (s • (l, fun x => 𝒯.inclusion (w x))) x)
        0) :
    P.IsLinearization z L := by
  intro l J w hJ y
  have hline : HasDerivAt (fun s : ℝ => S (s • (l, J))) (L (l, J)) 0 := by
    have := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun s : ℝ => s • (l, J))
      (by rwa [zero_smul]) ((hasDerivAt_id (0 : ℝ)).smul_const (l, J))
    rwa [one_smul] at this
  have hy (s : ℝ) : s • y = (s • l, fun x => 𝒯.inclusion (s • w x)) :=
    Prod.ext rfl (funext fun x => (map_smul _ _ _).symm)
  have hval (s : ℝ) := h.apply_eq (s • l) (J := s • J) (hJ.smul s)
  refine ⟨?_, ?_⟩
  · have hu : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop),
        .of_forall fun n => inv_ne_zero (by positivity)⟩
    have h1 := ((hasDerivAt_iff_tendsto_slope.1 hline).fst_nhds).comp hu
    obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
    have hn := ae_all_iff.2 fun n : ℕ => (hval ((n : ℝ) + 1)⁻¹).1
    have hs := ae_all_iff.2 fun n : ℕ => Lp.coeFn_smul (((n : ℝ) + 1)⁻¹ - 0)⁻¹
      ((S (((n : ℝ) + 1)⁻¹ • (l, J))).1 - (S ((0 : ℝ) • (l, J))).1)
    have hs' := ae_all_iff.2 fun n : ℕ => Lp.coeFn_sub (S (((n : ℝ) + 1)⁻¹ • (l, J))).1
      (S ((0 : ℝ) • (l, J))).1
    filter_upwards [hae, (hval 0).1, hn, hs, hs', hd l J w hJ] with x h1 h2 h3 h4 h5 h6
    have h7 := (hasDerivAt_iff_tendsto_slope.1 h6.hasDerivAt).comp (hu.comp hns.tendsto_atTop)
    have h8 := (𝒯.inclusion.continuous.tendsto _).comp h1
    rw [← tendsto_nhds_unique h7 (h8.congr fun n => ?_)]
    · exact h6.hasDerivAt
    · refine (congrArg 𝒯.inclusion (h4 (ns n))).trans ?_
      rw [Pi.smul_apply, h5, map_smul, Pi.sub_apply, map_sub]
      simp only [← hy] at h2 h3
      exact congrArg₂ (fun a b => (((ns n : ℝ) + 1)⁻¹ - 0)⁻¹ • (a - b)) (h3 _) h2
  · refine ((ContinuousLinearMap.snd ℝ _ Φ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      hline).congr_of_eventuallyEq (.of_forall fun s => ?_)
    simp only [hy]
    exact (hval s).2.symm

end IsSliceMap

end FurtherProofs.InstantonKnot.Problem
