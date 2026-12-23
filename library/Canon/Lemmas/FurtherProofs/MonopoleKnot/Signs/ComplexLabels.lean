/-
The complex structure of the linearised monopole equations over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ComplexJets
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.Labels

/-!
# Complex linear limits of the monopole equations

The complex structure of functions, one-forms and spinors on the slice acts on the fields over the
cylinder.  The operators over the cylinder are complex linear at limits of the second kind.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.jetsI`, `FurtherProofs.MonopoleKnot.SliceDatum.lpI`:
  the complex structures of the fields over the cylinder.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.line_comp_jetsI`: the operators are complex linear.
-/

open scoped Manifold ContDiff Quaternion BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The complex structure of a one-form and a spinor over the cylinder. -/
def pairI : PairSpace →L[ℝ] PairSpace :=
  slicePair.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L slicePairI ∘L
    slicePair.toContinuousLinearEquiv.toContinuousLinearMap

theorem slicePair_pairI (p : PairSpace) : slicePair (pairI p) = slicePairI (slicePair p) :=
  slicePair.apply_symm_apply _

theorem pairI_pairI (p : PairSpace) : pairI (pairI p) = -p := slicePair.injective <| by
  rw [slicePair_pairI, slicePair_pairI, slicePairI_slicePairI, map_neg]

namespace SliceDatum

variable (N : SliceDatum)

/-- The complex structure of the fields of class `L²_1` over the cylinder. -/
def jetsI : N.spinc.pairs.jets →L[ℝ] N.spinc.pairs.jets :=
  N.pairJets.symm.toContinuousLinearMap ∘L N.isComplexField.jetsI ∘L
    N.pairJets.toContinuousLinearMap

/-- The complex structure of the square integrable fields over the cylinder. -/
def lpI : Lp PairSpace 2 N.metric.cylinder.volume →L[ℝ] Lp PairSpace 2 N.metric.cylinder.volume :=
  pairI.compLpL 2 N.metric.cylinder.volume

variable {N}

theorem pairJets_jetsI (K : N.spinc.pairs.jets) :
    N.pairJets (N.jetsI K) = N.isComplexField.jetsI (N.pairJets K) :=
  N.pairJets.apply_symm_apply _

theorem coeFn_lpI (f : Lp PairSpace 2 N.metric.cylinder.volume) :
    N.lpI f =ᵐ[N.metric.cylinder.volume] fun p => pairI (f p) :=
  pairI.coeFn_compLpL f

theorem coeFn_pairLp (f : Lp PairSpace 2 N.metric.cylinder.volume) :
    N.pairLp f =ᵐ[N.metric.cylinder.volume] fun p => slicePair (f p) :=
  slicePair.toContinuousLinearEquiv.coeFn_compLpL _ _ f

theorem coeFn_jetValue_jetsI (K : N.spinc.pairs.jets) : N.spinc.pairs.jetValue (N.jetsI K)
    =ᵐ[N.metric.cylinder.volume] fun p => pairI (N.spinc.pairs.jetValue K p) := by
  have h1 := N.isComplexField.coeFn_jetValue_jetsI (N.pairJets K)
  have h2 := coeFn_pairLp (N.spinc.pairs.jetValue (N.jetsI K))
  have h3 := coeFn_pairLp (N.spinc.pairs.jetValue K)
  have h4 : N.pairLp (N.spinc.pairs.jetValue (N.jetsI K)) =
      N.pairs.cylinder.jetValue (N.isComplexField.jetsI (N.pairJets K)) :=
    (jetValue_pairJets _).symm.trans (congrArg _ (pairJets_jetsI K))
  have h5 := jetValue_pairJets K
  filter_upwards [h1, h2, h3] with p h1 h2 h3
  have e (f g : Lp SlicePair 2 N.metric.cylinder.volume) (h : f = g) : f p = g p := h ▸ rfl
  exact slicePair.injective (h2.symm.trans ((e _ _ h4).trans (h1.trans ((congrArg slicePairI
    ((e _ _ h5).trans h3)).trans (slicePair_pairI _).symm))))

theorem jetValue_jetsI (K : N.spinc.pairs.jets) :
    N.spinc.pairs.jetValue (N.jetsI K) = N.lpI (N.spinc.pairs.jetValue K) :=
  Lp.ext ((coeFn_jetValue_jetsI K).trans (coeFn_lpI _).symm)

theorem lpI_pairLp (f : Lp PairSpace 2 N.metric.cylinder.volume) :
    N.isComplexField.lpI (N.pairLp f) = N.pairLp (N.lpI f) := by
  refine N.spinc.pairs.denseRange_jetValue.induction_on f
    (isClosed_eq (by fun_prop) (by fun_prop)) fun K => ?_
  have h2 := N.isComplexField.jetValue_jetsI (N.pairJets K)
  exact (congrArg N.isComplexField.lpI (jetValue_pairJets K).symm).trans (h2.symm.trans
    ((congrArg _ (pairJets_jetsI K).symm).trans ((jetValue_pairJets _).trans
      (congrArg _ (jetValue_jetsI K)))))

theorem lpI_comp_lpI :
    N.lpI ∘L N.lpI = -.id ℝ (Lp PairSpace 2 N.metric.cylinder.volume) := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  filter_upwards [coeFn_lpI (N.lpI f), coeFn_lpI f, Lp.coeFn_neg f] with p h1 h2 h3
  exact h1.trans ((congrArg pairI h2).trans ((pairI_pairI _).trans h3.symm))

theorem jetsI_comp_jetsI : N.jetsI ∘L N.jetsI = -.id ℝ N.spinc.pairs.jets := by
  refine ContinuousLinearMap.ext fun K => N.spinc.pairs.injective_jetValue ?_
  have h1 := jetValue_jetsI (N.jetsI K)
  have h2 := congrArg N.lpI (jetValue_jetsI K)
  exact h1.trans (h2.trans ((DFunLike.congr_fun lpI_comp_lpI _).trans
    (map_neg N.spinc.pairs.jetValue K).symm))

/-- **The operators over the cylinder** are complex linear at limits of the second kind. -/
theorem line_comp_jetsI {β : N.ZeroTerm} (hβ : N.IsComplexTerm β) :
    N.line (.const ℝ β) ∘L N.jetsI = N.lpI ∘L N.line (.const ℝ β) := by
  refine ContinuousLinearMap.ext fun K => N.pairLp.injective ?_
  have h1 := N.isComplexField.evolution_jetsI N.isParallelSymbol_slicePairSymbol
    inner_slicePairSymbol slicePairSymbol_slicePairSymbol (b := .const ℝ β) (fun _ => hβ)
    (N.pairJets K)
  show N.pairLp (N.line (.const ℝ β) (N.jetsI K)) = N.pairLp (N.lpI (N.line (.const ℝ β) K))
  have h2 := evolution_pairJets (.const ℝ β) (N.jetsI K)
  have h3 := evolution_pairJets (.const ℝ β) K
  have h4 := congrArg (N.pairs.evolution slicePairSymbol (.const ℝ β)) (pairJets_jetsI K)
  exact h2.symm.trans (h4.trans (h1.trans ((congrArg N.isComplexField.lpI h3).trans
    (lpI_pairLp _))))

end SliceDatum

end FurtherProofs.MonopoleKnot
