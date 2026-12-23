/-
The values of one-forms of class `L²_1` and of their images.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.FormAction
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.BoundedSection
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.ParallelMap

/-!
# Values of sections of class `L²_1`

Parallel maps, products with bounded sections and gauge transformations act on sections of class
`L²_1` and on square integrable sections.  Both actions agree.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.jetValue_mapJets`: parallel maps.
* `FurtherProofs.InstantonKnot.MetricBundle.jetValue_pairJets`: products with bounded sections.
* `FurtherProofs.InstantonKnot.QuaternionBundle.jetValue_conjugateJets`: gauge transformations.
-/

open scoped ContDiff
open MeasureTheory
open FurtherProofs.InstantonKnot.MetricBundle (mapJets pairJets)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]

namespace MetricBundle

variable {n : ℕ} {T : MetricFrame I M n} {U V W : Type*} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F₀ : MetricBundle T U} {F : MetricBundle T V} {F' : MetricBundle T W}

/-- The values of images under a parallel map. -/
theorem jetValue_mapJets {L : V →ₗ[ℝ] W} (hL : IsParallel F F' L) (J : F.jets) :
    F'.jetValue (mapJets hL J) = L.toContinuousLinearMap.compLpL 2 T.volume (F.jetValue J) :=
  Lp.ext ((coeFn_jetValue_mapJets hL J).trans (L.toContinuousLinearMap.coeFn_compLpL _).symm)

/-- The values of products with a bounded section. -/
theorem jetValue_pairJets {B : U →ₗ[ℝ] V →ₗ[ℝ] W} {w : M → U} (hB : IsParallelPairing F₀ F F' B)
    (hw : F₀.IsBounded w) (J : F.jets) :
    F'.jetValue (pairJets hB hw J) = fieldMulL T.volume _ (hw.memLp B) (F.jetValue J) :=
  Lp.ext ((coeFn_jetValue_pairJets hB hw J).trans (coeFn_fieldMulL (hw.memLp B) _).symm)

end MetricBundle

/-- The values of conjugates. -/
theorem QuaternionBundle.jetValue_conjugateJets [BoundarylessManifold I M] [T2Space M]
    {T : MetricFrame I M 4} {F : QuaternionBundle T} (g : F.boundedGaugeGroup)
    (J : F.imaginaryForms.jets) : F.imaginaryForms.jetValue (conjugateJets g J) =
      conjugateLp g.1 (F.imaginaryForms.jetValue J) := by
  refine MetricBundle.jets_induction (P := fun J => F.imaginaryForms.jetValue (conjugateJets g J) =
    conjugateLp g.1 (F.imaginaryForms.jetValue J)) (isClosed_eq (by fun_prop) (by fun_prop))
      (fun J w _ hJ => Lp.ext ?_) J
  filter_upwards [(isJet_conjugateJets g hJ).fst_ae_eq, hJ.fst_ae_eq,
    coeFn_conjugateLp g.1 (F.imaginaryForms.jetValue J)] with x h1 h2 h3
  exact h1.trans ((congrArg _ h2.symm).trans h3.symm)

end FurtherProofs.InstantonKnot
