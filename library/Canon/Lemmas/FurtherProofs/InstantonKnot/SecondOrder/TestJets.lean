/-
Smooth sections with compact support among the sections of class `L²_2`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Jets

/-!
# Smooth sections with compact support

The smooth sections with compact support are a vector space, which is dense in the sections of class
`L²_1` and in those of class `L²_2`.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.testSections F`: the smooth sections with compact
  support.
* `FurtherProofs.InstantonKnot.MetricBundle.testJet F`: these sections as sections of class
  `L²_2`.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.denseRange_testJet`,
  `FurtherProofs.InstantonKnot.MetricBundle.denseRange_toJet_testJet`: density.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {w : M → V}

/-- The smooth sections with compact support. -/
def testSections (F : MetricBundle T V) : Submodule ℝ (M → V) where
  carrier := {w | F.IsSmooth w ∧ HasCompactSupport w}
  add_mem' hw hv := ⟨hw.1.add hv.1, hw.2.add hv.2⟩
  zero_mem' := ⟨isSmooth_zero, HasCompactSupport.zero⟩
  smul_mem' c _ hw := ⟨hw.1.const_smul c, hw.2.smul_left (f := fun _ => c)⟩

/-- The pair of a smooth section is determined. -/
theorem IsSecondJet.eq {J K : F.secondJets} (hJ : F.IsSecondJet J.1 w)
    (hK : F.IsSecondJet K.1 w) : J = K :=
  Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (hJ.fst.eq hK.fst) (hJ.snd.eq hK.snd)))

variable [BoundarylessManifold I M] [T2Space M]

/-- The pair of a smooth section with compact support. -/
def testJet (F : MetricBundle T V) : F.testSections →ₗ[ℝ] F.secondJets where
  toFun w := (w.2.1.exists_isSecondJet w.2.2).choose
  map_add' w v := ((w + v).2.1.exists_isSecondJet (w + v).2.2).choose_spec.eq
    ((w.2.1.exists_isSecondJet w.2.2).choose_spec.add (v.2.1.exists_isSecondJet v.2.2).choose_spec)
  map_smul' c w := ((c • w).2.1.exists_isSecondJet (c • w).2.2).choose_spec.eq
    ((w.2.1.exists_isSecondJet w.2.2).choose_spec.smul c)

theorem isSecondJet_testJet (w : F.testSections) : F.IsSecondJet (F.testJet w).1 w.1 :=
  (w.2.1.exists_isSecondJet w.2.2).choose_spec

/-- Smooth sections with compact support are dense in those of class `L²_2`. -/
theorem denseRange_testJet (F : MetricBundle T V) : DenseRange F.testJet :=
  secondJets_induction (P := fun J => J ∈ closure (range F.testJet)) isClosed_closure
    fun _ w hw hJ => subset_closure
      ⟨⟨w, hJ.fst.isSmooth, hw⟩, (isSecondJet_testJet ⟨w, hJ.fst.isSmooth, hw⟩).eq hJ⟩

/-- Smooth sections with compact support are dense in those of class `L²_1`. -/
theorem denseRange_toJet_testJet (F : MetricBundle T V) :
    DenseRange fun w => F.toJet (F.testJet w) :=
  jets_induction (P := fun J => J ∈ closure (range fun w => F.toJet (F.testJet w))) isClosed_closure
    fun _ w hw hJ => subset_closure ⟨⟨w, hJ.isSmooth, hw⟩,
      Subtype.ext ((isSecondJet_testJet ⟨w, hJ.isSmooth, hw⟩).fst.eq hJ)⟩

end FurtherProofs.InstantonKnot.MetricBundle
