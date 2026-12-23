/-
Transforms which need not be smooth, in a slice.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.WeakJet
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Coulomb
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.SmoothTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Embedding

/-!
# Rough transforms in a slice

A weak gauge transformation can be undone.  If it carries a smooth connection to the sum of a smooth
connection `A` and of a form of class `L²_1` in the slice through `A`, then this form is smooth.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsWeakGauge.symm`: the inverse transformation.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsWeakTransform.exists_isJet_of_isCoclosed`:
  smoothness in the slice.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace formBracket memLp_half_formBracket_self selfDualForm)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]

/-- **Weak gauge transformations can be undone.** -/
theorem IsWeakGauge.symm {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
    {A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : M → ℍ[ℝ]} (h : F.IsWeakGauge A B u)
    (hA : ∀ x i, (A x i).re = 0) (hB : ∀ x i, (B x i).re = 0) :
    F.IsWeakGauge B A fun x => star (u x) := by
  refine ⟨fun x => (norm_star _).trans (h.norm_eq_one x), ?_⟩
  refine (IsParallel.isLocalJet (L := PropertyP.conjugation) F.isParallel_star h.isLocalJet).congr
    .rfl (ae_of_all _ fun x => PiLp.ext fun i => ?_)
  show star (u x * B x i - A x i * u x) = star (u x) * A x i - B x i * star (u x)
  rw [star_sub, star_mul, star_mul, Quaternion.star_eq_neg.2 (hA x i),
    Quaternion.star_eq_neg.2 (hB x i)]
  noncomm_ring

variable {T : MetricFrame I M 4} {F : QuaternionBundle T} {A₀ A b : M → FormSpace} {u : M → ℍ[ℝ]}
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **Transforms of smooth connections in a slice** are smooth, if they are of class `L²_1`. -/
theorem IsWeakTransform.exists_isJet_of_isCoclosed (hbu : F.IsWeakTransform A₀ A b u)
    (hE : finrank ℝ E = 4) (hA₀ : F.IsConnection A₀) (hA : F.IsConnection A)
    (hbc : F.IsCoclosed A b) {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)
    {J : F.imaginaryForms.jets}
    (hJ : (fun x => toForm (F.imaginaryForms.jetValue J x)) =ᵐ[T.volume] b) :
    ∃ w, F.imaginaryForms.IsJet J.1 w ∧ b =ᵐ[T.volume] (fun x => toForm (w x)) ∧
      F.IsGaugeEquivalent A₀ (A + fun x => toForm (w x)) := by
  set Φ := selfDualForm (F.selfDualCurvature A₀)
  have hΦ : F.HasSelfDualCurvature A₀ Φ := ⟨fun _ => A₀, fun _ => hA₀,
    fun _ hK => .const (hA₀.1.memLp_restrict 2 hK),
    fun _ hK => .const ((F.isSmooth_selfDualCurvature hA₀.1).memLp_restrict 1 hK)⟩
  have hb4 : MemLp b 4 T.volume := by
    refine ⟨hbu.memLp.1, (eLpNorm_congr_ae hJ).symm.trans_lt ?_⟩
    refine (eLpNorm_mono fun x => (toForm.norm_map _).le).trans_lt ((hC J).trans_lt ?_)
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top
  have hg (K : Set M) (hK : IsCompact K) : MemLp (fun x => F.curvatureDifference Φ A u x -
      (1 / 2 : ℝ) • formBracket (b x) (b x)) 2 (T.volume.restrict K) := by
    have hum := hbu.isWeakGauge.aestronglyMeasurable
    have hΦm : MemLp Φ 2 (T.volume.restrict K) :=
      (F.isSmooth_selfDualCurvature hA₀.1).memLp_restrict 2 hK
    refine ((hΦm.of_le (f := fun x => (WithLp.toLp 2 fun i => star (u x) * Φ x i * u x : FormSpace))
      ?_ (ae_of_all _ fun x => ?_)).sub
        ((F.isSmooth_selfDualCurvature hA.1).memLp_restrict 2 hK)).sub
          ((memLp_half_formBracket_self hb4).1.restrict K)
    · exact (PropertyP.aestronglyMeasurable_form fun i =>
        ((PropertyP.conjugation.continuous.comp_aestronglyMeasurable hum.restrict).mul
          ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hΦm.1)).mul hum.restrict)
    · simp [PiLp.norm_eq_of_L2, hbu.isWeakGauge.norm_eq_one]
  have h1 := hbc.isWeakSolution hA hbu.memLp hbu.re_eq_zero hg
    (hbu.isWeakGauge.isWeakSolution hΦ hA hbu.re_eq_zero)
  obtain ⟨g, hg', h2⟩ := h1.exists_isLocalJet F.isParallelSymbol_valueSymbol
    isDiracSymbol_valueSymbol (fun K _ => hbu.memLp.restrict K) fun K hK => (hg K hK).sub
      (formBracket.memLp_of_bilin 2 (hA.1.memLp_restrict ∞ hK) (hbu.memLp.restrict K))
  have h3 := ((IsParallel.isLocalJet (L := (toForm (n := 4)).toContinuousLinearMap)
    isParallel_toForm (MetricBundle.isLocalJet_jet J)).congr hJ .rfl).ae_eq hg'
  refine hbu.exists_isJet hE hA₀ hA hJ ?_
  filter_upwards [h2, h3] with x h4 h5
  have h6 : ∑ i, valueSymbol ℍ[ℝ] i (toForm (F.imaginaryForms.jetGradient J x i)) =
      toForm (∑ i, imaginarySymbol i (F.imaginaryForms.jetGradient J x i)) := by
    simp only [map_sum, toForm_imaginarySymbol]
  rw [← h4, ← h5]
  exact h6.trans (congrArg toForm ((imaginaryPart_toForm _).symm.trans
    (congrArg imaginaryPart h6.symm)))

end FurtherProofs.InstantonKnot.QuaternionBundle
