/-
Derivatives of the terms of a family of perturbations, over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.NearSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Series

/-!
# Derivatives of the terms of a family over orbifolds

On a compact orbifold of dimension four the derivatives of the perturbations of a family are bounded
in the mean by those of the connection, locally in the parameter.

## Main result

* `FurtherProofs.Orbifold.Family.exists_eLpNorm_orderSize_term_le`
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Module Filter

noncomputable section

namespace FurtherProofs.Orbifold.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [CompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The term is smooth. -/
theorem isSmooth_term {P : Family F Λ} {l : Λ} {A : M → PropertyP.FormSpace}
    (hA : F.IsConnection A) : F.values.IsSmooth (P.term l A) :=
  (P.fixedTerm.isSmooth hA).add
    (MetricBundle.isSmooth_sum Finset.univ fun k => ((P.localTerm k).isSmooth hA).const_smul _)

/-- **The derivatives of the terms** are bounded in the mean by those of the connection, locally in
the parameter. -/
theorem exists_eLpNorm_orderSize_term_le (P : Family F Λ) (hE : finrank ℝ E = 4) (l₀ : Λ) (m : ℕ)
    (B : ℝ≥0) : ∃ D : ℝ≥0, ∀ᶠ l in 𝓝 l₀, ∀ A, F.IsConnection A →
      eLpNorm (F.forms.orderSize m A) 2 T.volume ≤ B →
        eLpNorm (F.values.orderSize m (P.term l A)) 2 T.volume ≤ D := by
  have h1 (Q : Perturbation F) : ∃ D : ℝ≥0, ∀ A, F.IsConnection A →
      eLpNorm (F.forms.orderSize m A) 2 T.volume ≤ B →
        eLpNorm (F.values.orderSize m (Q.toFun A)) 2 T.volume ≤ D := by
    obtain ⟨S, -, h⟩ := Q.exists_eLpNorm_orderSize_le hE isCompact_univ m
    obtain ⟨D, hD⟩ := h B
    refine ⟨D, fun A hA hB => ?_⟩
    have h2 := hD A hA ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hB)
    rwa [Measure.restrict_univ] at h2
  obtain ⟨D, hD⟩ := h1 P.fixedTerm
  choose D' hD' using fun k => h1 (P.localTerm k)
  have h2 (k : P.Index) : ∀ᶠ l in 𝓝 l₀, ‖P.coefficient k l‖₊ ≤ ‖P.coefficient k l₀‖₊ + 1 :=
    (P.contDiff_coefficient k).continuous.nnnorm.continuousAt.eventually_le_const
      (lt_add_one ‖P.coefficient k l₀‖₊)
  refine ⟨D + ∑ k, (‖P.coefficient k l₀‖₊ + 1) * D' k, ?_⟩
  filter_upwards [eventually_all.2 h2] with l hl A hA hB
  have s1 := P.fixedTerm.isSmooth hA
  have s2 (k : P.Index) := (P.localTerm k).isSmooth hA
  have s3 (k : P.Index) := (s2 k).const_smul (P.coefficient k l)
  have q {f : M → PropertyP.FormSpace} (hf : F.values.IsSmooth f) :=
    (MetricBundle.measurable_orderSize m hf).aestronglyMeasurable (μ := T.volume)
  have h3 (k : P.Index) : eLpNorm (F.values.orderSize m fun x =>
      P.coefficient k l • (P.localTerm k).toFun A x) 2 T.volume ≤
        ((‖P.coefficient k l₀‖₊ + 1) * D' k : ℝ≥0) := by
    rw [ENNReal.coe_mul]
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := ‖P.coefficient k l₀‖₊ + 1)
      (ae_of_all _ fun x => ?_) 2).trans (mul_le_mul' le_rfl (hD' k A hA hB))
    simp only [enorm_eq_self]
    rw [MetricBundle.orderSize_const_smul m (s2 k)]
    exact mul_le_mul' (ENNReal.coe_le_coe.2 (hl k)) le_rfl
  have h4 : eLpNorm (∑ k, F.values.orderSize m fun x =>
      P.coefficient k l • (P.localTerm k).toFun A x) 2 T.volume ≤
        (∑ k, (‖P.coefficient k l₀‖₊ + 1) * D' k : ℝ≥0) := by
    refine (eLpNorm_sum_le (fun k _ => q (s3 k)) one_le_two).trans ?_
    push_cast
    exact Finset.sum_le_sum fun k _ => by exact_mod_cast h3 k
  have s4 := MetricBundle.isSmooth_sum Finset.univ s3
  refine (eLpNorm_mono_enorm fun x => ?_).trans ((eLpNorm_add_le (q s1)
    (Finset.aestronglyMeasurable_sum _ fun k _ => q (s3 k)) one_le_two).trans
      ((add_le_add (hD A hA hB) h4).trans_eq (ENNReal.coe_add _ _).symm))
  refine (MetricBundle.orderSize_add_le m s1 s4 x).trans (add_le_add le_rfl ?_)
  rw [Finset.sum_apply]
  exact MetricBundle.orderSize_sum_le m _ s3 x

end FurtherProofs.Orbifold.Family
