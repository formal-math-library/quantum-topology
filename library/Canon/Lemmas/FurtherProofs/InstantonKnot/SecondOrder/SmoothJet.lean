/-
Smooth sections of class `L²_1` and `L²_2`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.AdjointPair
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SliceEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Density
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Parallel

/-!
# Smooth sections of class `L²_1` and `L²_2`

If the values of a section of class `L²_1` or `L²_2` are those of a smooth section, so are the
derivatives.  On a manifold with an exhaustion a smooth section is of class `L²_1` if it is square
integrable with its image under an operator of Dirac type, and of class `L²_2` if its derivative is
of class `L²_1`.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsSmooth.isJet`,
  `FurtherProofs.InstantonKnot.MetricBundle.IsSmooth.isSecondJet`: sections with smooth values.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_isJet_of_eLpNorm_le`,
  `FurtherProofs.InstantonKnot.IsParallelSymbol.exists_isJet_norm_le`: the class `L²_1`.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_isSecondJet`: the class `L²_2`.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (IsDiracSymbol IsExhaustion)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {n : ℕ}
  {T : MetricFrame I M n} {τ : M → ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : Fin n → V →L[ℝ] W} {F : MetricBundle T V} {F' : MetricBundle T W} {N : ℝ} {w : M → V}

namespace MetricBundle

/-- Sections of class `L²_1` with smooth values. -/
theorem IsSmooth.isJet (hw : F.IsSmooth w) {J : F.jets} (h : F.jetValue J =ᵐ[T.volume] w) :
    F.IsJet J.1 w :=
  ⟨hw, h, ((isLocalJet_jet J).congr h (ae_eq_refl _)).ae_eq hw.isLocalJet⟩

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- The norms of a smooth section of class `L²_1` and its derivative. -/
theorem IsJet.eLpNorm_le {J : F.jets} (hJ : F.IsJet J.1 w) :
    eLpNorm w 2 T.volume ≤ ‖J‖₊ ∧ eLpNorm (F.gradient w) 2 T.volume ≤ ‖J‖₊ := by
  rw [← eLpNorm_congr_ae hJ.fst_ae_eq, ← eLpNorm_congr_ae hJ.snd_ae_eq, ← Lp.enorm_def,
    ← Lp.enorm_def, enorm_eq_nnnorm, enorm_eq_nnnorm]
  exact ⟨mod_cast WithLp.norm_fst_le _ J.1, mod_cast WithLp.norm_snd_le _ J.1⟩

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- **Smooth sections of class `L²_1`** on a manifold with an exhaustion, with a bound. -/
theorem exists_isJet_of_eLpNorm_le (hτ : IsExhaustion T.frame τ) (hw : F.IsSmooth w) {a b : ℝ≥0}
    (ha : eLpNorm w 2 T.volume ≤ a) (hb : eLpNorm (F.gradient w) 2 T.volume ≤ b) :
    ∃ J : F.jets, F.IsJet J.1 w ∧ ‖J‖ ≤ a + b := by
  obtain ⟨J, hJ⟩ := exists_isJet_of_memLp hτ hw
    ⟨hw.stronglyMeasurable.aestronglyMeasurable, ha.trans_lt ENNReal.coe_lt_top⟩
    ⟨hw.stronglyMeasurable_gradient.aestronglyMeasurable, hb.trans_lt ENNReal.coe_lt_top⟩
  refine ⟨J, hJ, (norm_le_norm_fst_add_norm_snd J.1).trans (add_le_add ?_ ?_)⟩
  · rw [Lp.norm_def, eLpNorm_congr_ae hJ.fst_ae_eq]
    exact ENNReal.toReal_le_coe_of_le_coe ha
  · rw [Lp.norm_def, eLpNorm_congr_ae hJ.snd_ae_eq]
    exact ENNReal.toReal_le_coe_of_le_coe hb

/-- Sections of class `L²_2` with smooth values. -/
theorem IsSmooth.isSecondJet (hw : F.IsSmooth w) {J : F.secondJets}
    (h : F.jetValue (F.toJet J) =ᵐ[T.volume] w) : F.IsSecondJet J.1 w := by
  have h1 : F.IsJet (F.toJet J).1 w := hw.isJet h
  refine ⟨h1, (isSmooth_gradient hw).isJet (J := F.gradientJet J) ?_⟩
  rw [jetValue_gradientJet]
  exact h1.snd_ae_eq

/-- **Smooth sections of class `L²_2`** on a manifold with an exhaustion. -/
theorem exists_isSecondJet (hτ : IsSecondExhaustion T τ) {J : F.jets} {K : F.forms.jets}
    (hJ : F.IsJet J.1 w) (hK : F.forms.IsJet K.1 (F.gradient w)) :
    ∃ L : F.secondJets, F.IsSecondJet L.1 w ∧ ‖L‖ ≤ ‖J‖ + ‖K‖ := by
  have h : WithLp.toLp 2 (J.1, K.1) ∈ F.secondJets := by
    rw [secondJets_eq_secondPairs hτ]
    exact ⟨J.2, K.2, Lp.ext (hK.fst_ae_eq.trans hJ.snd_ae_eq.symm)⟩
  exact ⟨⟨_, h⟩, ⟨hJ, hK⟩, norm_le_norm_fst_add_norm_snd (WithLp.toLp 2 (J.1, K.1))⟩

end MetricBundle

/-- **Smooth sections of class `L²_1`**: a smooth section which is square integrable with its image
under an operator of Dirac type. -/
theorem IsParallelSymbol.exists_isJet_norm_le (h : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ)
    (hτ : IsExhaustion T.frame τ) (hN : F.IsCurvatureBound N) (hw : F.IsSmooth w)
    {p : Lp V 2 T.volume} {q : Lp W 2 T.volume} (hp : p =ᵐ[T.volume] w)
    (hq : q =ᵐ[T.volume] fun x => ∑ i, γ i (F.deriv i w x)) :
    ∃ J : F.jets, F.IsJet J.1 w ∧ ‖J‖ ≤ ‖q‖ + (1 + n ^ 2 * N) * ‖p‖ := by
  obtain ⟨J, hJ, hD⟩ := ((h.isWeakSolution hw).congr hp.symm hq.symm).exists_jet h hγ hτ hN
    (Lp.memLp p) (Lp.memLp q)
  rw [Lp.toLp_coeFn] at hJ hD
  refine ⟨J, hw.isJet (hJ ▸ hp), ?_⟩
  have h1 := h.norm_le_diracOperator hγ hN 0 J
  rwa [hJ, hD, ContinuousLinearMap.opNorm_zero, add_zero] at h1

end FurtherProofs.InstantonKnot
