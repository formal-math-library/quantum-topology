/-
Decaying solutions of the linearised equation as forms of class L²_1.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.GaugeRow
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.TrajectoryChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.PointIndex.FarOut

/-!
# Decaying solutions of the linearised equation are in its kernel

The linearised equation at a connection over a cylinder is an operator on the forms of class `L²_1`.
Its smooth solutions which decay exponentially at both ends are in the kernel of this operator.

## Main result

* `FurtherProofs.InstantonKnot.SliceTerm.IsVariation.exists_isJet`: the element of the kernel.
-/

open scoped Manifold ContDiff Quaternion NNReal ENNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace IsExhaustion)

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [SecondCountableTopology N] [T2Space N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F} {A b : ℝ × N → FormSpace}

/-- **Decaying solutions of the linearised equation** are in its kernel. -/
theorem IsVariation.exists_isJet (h : S.IsVariation A b) :
    ∃ J : F.cylinder.imaginaryForms.jets,
      F.cylinder.imaginaryForms.IsJet J.1 (fun p => imaginaryPart (b p)) ∧
        ∀ (hA : F.cylinder.IsConnection A) (hb : ∃ K, ∀ p, ‖A p‖ ≤ K) (C : ℝ≥0)
          (hC : F.cylinder.imaginaryForms.IsEmbedded C), S.line.sliceDeriv hA hb hC 0 J = 0 := by
  obtain ⟨τ, hτ⟩ : ∃ τ, IsExhaustion T.cylinder.frame τ := by
    obtain rfl := BorelSpace.measurable_eq (α := N)
    exact ⟨_, (SliceDatum.cylinder ⟨N, T, F, S⟩).isEndSystem.isExhaustion⟩
  obtain ⟨δ, hδ, h1⟩ := h.exists_orderSize_le
  obtain ⟨C, hC⟩ := h1 1
  have h2 : MemLp (fun p : ℝ × N => Real.exp (-δ * |p.1|)) 2 T.cylinder.volume := by
    rw [T.volume_cylinder]
    refine MemLp.comp_fst (f := fun t : ℝ => Real.exp (-δ * |t|)) ((memLp_two_iff_integrable_sq
      (by fun_prop)).2 ?_) T.volume
    refine (FarTopology.InstantonClosed.Cylinder.integrable_exp_neg_abs_time
      (mul_pos two_pos hδ)).congr (.of_forall fun t => ?_)
    beta_reduce
    rw [← Real.exp_nat_mul]
    ring_nf
  have h3 := h.isConnection.isSmooth_imaginaryPart
  have h4 {V : Type _} [NormedAddCommGroup V] {f : ℝ × N → V} (hf : StronglyMeasurable f)
      (h5 : ∀ p, ‖f p‖ₑ ≤ F.cylinder.imaginaryForms.orderSize 1 (fun p => imaginaryPart (b p)) p) :
      MemLp f 2 T.cylinder.volume := by
    refine (h2.const_mul (C : ℝ)).mono' hf.aestronglyMeasurable
      (.of_forall fun p => (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_)
    rw [ofReal_norm, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact (h5 p).trans (((QuaternionBundle.isParallel_imaginaryPart (F := F.cylinder)).orderSize_le
      norm_imaginaryPart_le 1 h.isConnection.1 p).trans (hC p))
  obtain ⟨J, hJ⟩ := MetricBundle.exists_isJet_of_memLp hτ h3
    (h4 h3.stronglyMeasurable fun p => le_self_add)
    (h4 (MetricBundle.isSmooth_gradient h3).stronglyMeasurable fun p => le_add_self)
  refine ⟨J, hJ, fun hA hb C hC => Lp.ext ?_⟩
  filter_upwards [S.line.toForm_sliceDeriv hA hb hC hJ,
    Lp.coeFn_zero (ImaginaryForm 4) 2 T.cylinder.volume] with p h5 h6
  have h7 : (fun p => toForm (imaginaryPart (b p))) = b :=
    funext fun p => toForm_imaginaryPart (h.isConnection.2 p)
  rw [h7, h.equation] at h5
  rw [h6]
  exact toForm.injective (h5.trans (map_zero _).symm)

end FurtherProofs.InstantonKnot.SliceTerm
