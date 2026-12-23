/-
Smooth sections of class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Jets

/-!
# Smooth sections of class `L²_1`

The smooth sections of class `L²_1` are a dense subspace.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.smoothSections F`: the smooth sections with a jet.
* `FurtherProofs.InstantonKnot.MetricBundle.smoothJet F`: their jets.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.denseRange_smoothJet`: density.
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

variable (F : MetricBundle T V)

/-- The smooth sections of class `L²_1`. -/
def smoothSections : Submodule ℝ (M → V) where
  carrier := {w | ∃ J : F.jets, F.IsJet J.1 w}
  add_mem' := fun ⟨J, h⟩ ⟨K, h'⟩ => ⟨J + K, h.add h'⟩
  zero_mem' := ⟨0, .zero⟩
  smul_mem' := fun c _ ⟨J, h⟩ => ⟨c • J, h.smul c⟩

/-- The jets of smooth sections. -/
def smoothJet : F.smoothSections →ₗ[ℝ] F.jets where
  toFun w := w.2.choose
  map_add' w v := Subtype.ext <|
    (w + v).2.choose_spec.eq (w.2.choose_spec.add v.2.choose_spec)
  map_smul' c w := Subtype.ext <| (c • w).2.choose_spec.eq (w.2.choose_spec.smul c)

variable {F}

theorem isJet_smoothJet (w : F.smoothSections) : F.IsJet (F.smoothJet w).1 w.1 :=
  w.2.choose_spec

theorem norm_jetValue_le (J : F.jets) : ‖F.jetValue J‖ ≤ ‖J‖ := WithLp.norm_fst_le _ J.1

/-- **Smooth sections are dense** in those of class `L²_1`. -/
theorem denseRange_smoothJet : DenseRange F.smoothJet := fun J =>
  jets_induction (P := fun J => J ∈ closure (range F.smoothJet)) isClosed_closure
    (fun J w _ hJ => subset_closure
      ⟨⟨w, J, hJ⟩, Subtype.ext ((isJet_smoothJet ⟨w, J, hJ⟩).eq hJ)⟩) J

end FurtherProofs.InstantonKnot.MetricBundle
