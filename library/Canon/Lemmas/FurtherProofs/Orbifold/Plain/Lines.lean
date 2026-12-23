/-
Operators over cylinders over closed manifolds and over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.HyperbolicTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SliceLabels
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Coherent
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Hessian
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SliceLabels

/-!
# Operators over cylinders over manifolds and orbifolds

If a closed orbifold with a bundle is a manifold with a bundle, then the operators `d/dt + D + b t`
over its cylinder are the same.

## Main definition

* `FurtherProofs.Orbifold.plainTerm`: the terms of order zero over a slice.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsPlain.sliceTerm_lpEquiv`: the terms `b t`.
* `FurtherProofs.Orbifold.line_plainSlice`: the operators.
-/

open scoped Manifold ContDiff BoundedContinuousFunction RealInnerProductSpace
open Set Filter Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)
open FurtherProofs.InstantonKnot (ImaginaryForm imaginary imaginaryPair imaginarySymbol pairsIn
  termCongr termCongr_apply valuesIn)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]

namespace MetricBundle.IsPlain

variable {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {S : InstantonKnot.MetricFrame I M n} {V W : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {F : MetricBundle T V} {G : InstantonKnot.MetricBundle S V} (h : F.IsPlain G)
include h

/-- **Operators of Dirac type** are the same. -/
theorem diracOperator_jetEquiv [SigmaCompactSpace M] {γ : Fin n → V →L[ℝ] W}
    {B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume} {B' : Lp V 2 S.volume →L[ℝ] Lp W 2 S.volume}
    (hB : ∀ f, B' (h.lpEquiv V f) = h.lpEquiv W (B f)) (J : F.jets) :
    G.diracOperator γ B' (h.jetEquiv J) = h.lpEquiv W (F.diracOperator γ B J) := by
  rw [diracOperator_eq_add, InstantonKnot.MetricBundle.diracOperator_eq_add, map_add,
    h.jetValue_jetEquiv, hB]
  refine congrArg (· + _) (Lp.ext ?_)
  filter_upwards [InstantonKnot.MetricBundle.coeFn_diracOperator_zero (γ := γ) (h.jetEquiv J),
    (coeFn_diracOperator_zero (γ := γ) J).filter_mono (congrArg ae h.volume_eq).ge] with x h1 h2
  rw [h1, h.coeFn_lpEquiv, h2, h.jetGradient_jetEquiv, h.coeFn_lpEquiv]

omit [FiniteDimensional ℝ V] in
/-- Linear maps of the values. -/
theorem compLpL_lpEquiv [SigmaCompactSpace M] {W' : Type*} [NormedAddCommGroup W']
    [NormedSpace ℝ W'] (L : W →L[ℝ] W') (f : Lp W 2 T.volume) :
    L.compLpL 2 S.volume (h.lpEquiv W f) = h.lpEquiv W' (L.compLpL 2 T.volume f) := by
  refine Lp.ext ?_
  filter_upwards [L.coeFn_compLpL (p := 2) (h.lpEquiv W f),
    (L.coeFn_compLpL (p := 2) f).filter_mono (congrArg ae h.volume_eq).ge] with x h1 h2
  rw [h1, h.coeFn_lpEquiv, h.coeFn_lpEquiv, h2]

variable [T2Space M] [CompactSpace M]

/-- **The slices** of a square integrable section over the cylinder. -/
theorem sliceEquiv_lpEquiv (f : Lp V 2 T.cylinder.volume) :
    G.sliceEquiv (h.cylinder.lpEquiv V f) =
      (completionCongr h.sectionEquiv).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2
        volume (F.sliceEquiv f) := by
  refine (denseRange_jetValue F.cylinder |>.comp denseRange_smoothJet
    F.cylinder.jetValue.continuous).induction_on f (isClosed_eq (by fun_prop) (by fun_prop))
      fun u => ?_
  have hu := isJet_smoothJet u
  have hu' := h.cylinder.isJet_jetEquiv_iff.2 hu
  rw [Function.comp_apply, ← h.cylinder.jetValue_jetEquiv]
  refine Lp.ext ?_
  filter_upwards [hu'.isSmooth.coeFn_sliceEquiv hu'.fst_ae_eq,
    hu.isSmooth.coeFn_sliceEquiv hu.fst_ae_eq,
    (completionCongr h.sectionEquiv).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL
      (p := 2) (F.sliceEquiv (F.cylinder.jetValue (F.cylinder.smoothJet u)))] with t h3 h4 h5
  refine h3.trans (Eq.trans ?_ ((congrArg (completionCongr h.sectionEquiv) h4).symm.trans h5.symm))
  exact (completionCongr_coe h.sectionEquiv (hu.isSmooth.path t)).symm

/-- **Terms of order zero** which depend on the time are the same. -/
theorem sliceTerm_lpEquiv
    (b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))
    (f : Lp V 2 T.cylinder.volume) :
    G.sliceTerm ((termCongr h.sectionEquiv).compLeftContinuousBounded ℝ b)
      (h.cylinder.lpEquiv V f) = h.cylinder.lpEquiv V (F.sliceTerm b f) := by
  refine G.sliceEquiv.injective (Lp.ext ?_)
  rw [h.sliceEquiv_lpEquiv]
  filter_upwards [InstantonKnot.MetricBundle.coeFn_sliceEquiv_sliceTerm
    ((termCongr h.sectionEquiv).compLeftContinuousBounded ℝ b) (h.cylinder.lpEquiv V f),
    coeFn_sliceEquiv_sliceTerm b f,
    (completionCongr h.sectionEquiv).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL
      (p := 2) (F.sliceEquiv (F.sliceTerm b f)),
    (completionCongr h.sectionEquiv).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL
      (p := 2) (F.sliceEquiv f)] with t h1 h2 h3 h4
  rw [h1, h.sliceEquiv_lpEquiv, h4, h3, h2]
  exact termCongr_apply h.sectionEquiv (b t) _

/-- **Operators with terms which depend on the time** are the same. -/
theorem lineOperator_jetEquiv {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [FiniteDimensional ℝ V'] {F' : MetricBundle T.cylinder V'}
    {G' : InstantonKnot.MetricBundle S.cylinder V'} (h' : F'.IsPlain G')
    {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V} {L' : V →L[ℝ] W}
    (b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) (K : F'.jets) :
    G'.diracOperator γ (L'.compLpL 2 _ ∘L
      G.sliceTerm ((termCongr h.sectionEquiv).compLeftContinuousBounded ℝ b) ∘L L.compLpL 2 _)
        (h'.jetEquiv K) =
      h'.lpEquiv W (F'.diracOperator γ (L'.compLpL 2 _ ∘L F.sliceTerm b ∘L L.compLpL 2 _) K) :=
  h'.diracOperator_jetEquiv (fun f => (congrArg (L'.compLpL 2 _)
    ((congrArg (G.sliceTerm _) (h'.compLpL_lpEquiv L f)).trans
      (h.sliceTerm_lpEquiv b (L.compLpL 2 _ f)))).trans (h'.compLpL_lpEquiv L' _)) K

end MetricBundle.IsPlain

section Line

private theorem line_eq {N : InstantonKnot.SliceDatum I} (b : ℝ →ᵇ N.ZeroTerm)
    (K : N.bundle.cylinder.imaginaryForms.jets) : N.line b K =
      N.bundle.cylinder.imaginaryForms.diracOperator imaginarySymbol
        ((imaginaryPair.symm : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ]
          ImaginaryForm 4).compLpL 2 _ ∘L N.bundle.imaginaryPairs.sliceTerm b ∘L
            (imaginaryPair : ImaginaryForm 4 →L[ℝ]
              pairsIn imaginary (valuesIn 3 imaginary)).compLpL 2 _) K := by
  exact rfl

private theorem line_eq_diracOperator {N : SliceDatum I} (b : ℝ →ᵇ N.ZeroTerm)
    (K : N.bundle.cylinder.imaginaryForms.jets) : N.line b K =
      N.bundle.cylinder.imaginaryForms.diracOperator imaginarySymbol (N.valueTerm b) K := by
  exact rfl

end Line

section Slice

variable {N : InstantonKnot.SliceDatum I}

attribute [local instance] plainSpace

variable (N) in
/-- **The terms of order zero** over a slice. -/
def plainTerm : (plainSlice N).ZeroTerm →L[ℝ] N.ZeroTerm :=
  termCongr (isPlain_plainSlice (N := N)).imaginaryPairs.sectionEquiv

/-- **The operators over a cylinder** are the same. -/
theorem line_plainSlice (b : ℝ →ᵇ (plainSlice N).ZeroTerm)
    (K : (plainSlice N).bundle.cylinder.imaginaryForms.jets) :
    N.line ((plainTerm N).compLeftContinuousBounded ℝ b) (isPlain_cylinderBundle.formJets K) =
      isPlain_cylinderBundle.formLp ((plainSlice N).line b K) := by
  refine (line_eq _ _).trans (Eq.trans ?_ (congrArg _ (line_eq_diracOperator _ _).symm))
  exact isPlain_plainSlice.imaginaryPairs.lineOperator_jetEquiv
    (isPlain_cylinderBundle (N := N)).imaginaryForms b K

end Slice

end FurtherProofs.Orbifold
