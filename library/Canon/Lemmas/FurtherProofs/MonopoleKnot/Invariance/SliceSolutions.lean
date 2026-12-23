/-
Zeros of the Seiberg-Witten equations with gauge fixing are monopoles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.SecondSliceMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.SmoothEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.Equivariance

/-!
# Zeros of the equation with gauge fixing

The term which fixes the gauge is the first component of the Seiberg-Witten equations with gauge
fixing, and the equations are the others.  So the zeros of the slice map are the solutions in the
slice.

## Main results

* `FurtherProofs.MonopoleKnot.isSolution_of_eq_zero`: zeros are solutions in the slice.
* `FurtherProofs.MonopoleKnot.eq_zero_of_isSolution`: solutions in the slice are zeros.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {u v : M → PairSpace}

/-- The term which fixes the gauge is smooth. -/
theorem SpincBundle.isSmooth_fixing [BoundarylessManifold I M] (hu : S.pairs.IsSmooth u)
    (hv : S.pairs.IsSmooth v) : S.targets.IsSmooth (fixing T u v) := by
  have h1 : S.targets.IsSmooth fun x => ∑ k, pairSymbol k (S.pairs.deriv k v x) := by
    have h := (isParallelSymbol_iff.1 S.isParallelSymbol_pairSymbol).isSmooth
      (MetricBundle.isSmooth_gradient hv)
    simp only [ContinuousLinearMap.coe_coe, symbolMap_apply, MetricBundle.gradient_apply] at h
    exact h
  have h2 := S.isParallelPairing_pairProduct.isSmooth hu hv
  have h3 := S.isParallelPairing_pairProduct.isSmooth hv hv
  have h4 := (((S.isSmooth_equation hu).add (h1.add h2)).add (h3.const_smul (1 / 2))).sub
    (S.isSmooth_equation (hu.add hv))
  refine (congrArg S.targets.IsSmooth (funext fun x => ?_)).mp h4
  exact sub_eq_of_eq_add' (equation_add (hu.isDiffAt x) (hv.isDiffAt x)).symm

/-- Sections of the bundle of the values which are smooth for another metric are smooth. -/
private theorem isSmooth_of_stretch {G : T.Stretch} {f : M → PairSpace}
    (h : (S.stretch G).targets.IsSmooth f) : S.targets.IsSmooth f := by
  obtain ⟨h1, h2⟩ := MetricBundle.isSmooth_prod.1 h
  refine MetricBundle.isSmooth_prod.2 ⟨fun k => (h1 k).congr fun x _ => PiLp.ext fun i => ?_, h2⟩
  exact ((MetricBundle.trivial T ℝ).values_turn_apply k x (f x).fst i).trans
    ((MetricBundle.trivial (T.stretch G) ℝ).values_turn_apply k x (f x).fst i).symm

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedAddCommGroup Φ]
  {P : Problem S.theory Λ Φ}

/-- **Zeros of the slice map are solutions** in the slice, if the terms are smooth and have no first
component. -/
theorem isSolution_of_eq_zero (hterm : ∀ l v x, (P.term l v x).fst 0 = 0)
    (hs : ∀ l v, S.pairs.IsSmooth v → S.targets.IsSmooth (P.term l v)) {z : Λ × (M → PairSpace)}
    (hz : S.theory.IsField z.2) {Ψ : Λ × S.pairs.secondJets → S.targets.jets × Φ}
    (h : P.IsSecondSliceMap S.targets z Ψ) {l : Λ} {J : S.pairs.secondJets} (h0 : Ψ (l, J) = 0)
    {w : M → PairSpace} (hJ : S.pairs.IsSecondJet J.1 w) (hw : ∃ C, ∀ x, ‖w x‖ ≤ C) :
    P.IsSolution (z + (l, w)) ∧ S.theory.fixing (P.metric (z.1 + l)) z.2 w = 0 := by
  obtain ⟨h1, h2⟩ := h.apply_eq l hJ
  have h0' : S.targets.jetValue (Ψ (l, J)).1 = 0 :=
    (congrArg _ (congrArg Prod.fst h0)).trans (map_zero _)
  have hzw : S.pairs.IsSmooth (z.2 + w) := hz.1.add hJ.fst.isSmooth
  have h3 : S.targets.IsSmooth (P.sliceEquation (z.1 + l, z.2) (0, w)) :=
    ((isSmooth_of_stretch (SpincBundle.isSmooth_equation _ (isSmooth_stretchPair _ hzw))).add
      (hs (z.1 + l + 0) _ hzw)).add (isSmooth_of_stretch (SpincBundle.isSmooth_fixing
        (isSmooth_stretchPair _ hz.1) (isSmooth_stretchPair _ hJ.fst.isSmooth)))
  have h4 (x : M) :
      P.equation (z + (l, w)) x + S.theory.fixing (P.metric (z.1 + l)) z.2 w x = 0 := by
    have h4 : (fun x => ‖P.sliceEquation (z.1 + l, z.2) (0, w) x‖) =ᵐ[T.volume]
        fun _ => (0 : ℝ) := by
      filter_upwards [h1, Lp.coeFn_zero PairSpace 2 T.volume] with x h5 h6
      exact norm_eq_zero.2 (h5.symm.trans
        ((congrArg (fun f : Lp PairSpace 2 T.volume => f x) h0').trans h6))
    exact (P.sliceEquation_add z l w x).symm.trans (norm_eq_zero.1 (congrFun
      ((h3.continuous_norm.ae_eq_iff_eq T.volume continuous_const).1 h4) x))
  -- the two parts have different components
  have h5 (x : M) : S.theory.fixing (P.metric (z.1 + l)) z.2 w x = 0 := by
    refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => Fin.cases ?_ (fun i => rfl) i) rfl)
    have h6 : (P.equation (z + (l, w)) x).fst 0 = 0 := (zero_add _).trans (hterm _ _ x)
    have h7 : (P.equation (z + (l, w)) x).fst 0 +
      (S.theory.fixing (P.metric (z.1 + l)) z.2 w x).fst 0 = 0 :=
        congrArg (fun p => p.fst 0) (h4 x)
    rwa [h6, zero_add] at h7
  obtain ⟨C, hC⟩ := hw
  obtain ⟨D, hD⟩ := hz.2
  refine ⟨⟨⟨hzw, D + C, fun x => norm_add_le_of_le (hD x) (hC x)⟩, funext fun x => ?_,
    h2.symm.trans (congrArg Prod.snd h0)⟩, funext h5⟩
  exact (add_zero _).symm.trans ((congrArg _ (h5 x)).symm.trans (h4 x))

/-- **Solutions in the slice are zeros** of the slice map. -/
theorem eq_zero_of_isSolution [T2Space M] [SigmaCompactSpace M] {z : Λ × (M → PairSpace)}
    {Ψ : Λ × S.pairs.secondJets → S.targets.jets × Φ} (h : P.IsSecondSliceMap S.targets z Ψ) {l : Λ}
    {J : S.pairs.secondJets} {w : M → PairSpace} (hJ : S.pairs.IsSecondJet J.1 w)
    (h1 : P.equation (z + (l, w)) = 0) (h2 : S.theory.fixing (P.metric (z.1 + l)) z.2 w = 0)
    (h3 : P.condition (z.1 + l) (z.2 + w) = 0) : Ψ (l, J) = 0 := by
  obtain ⟨h4, h5⟩ := h.apply_eq l hJ
  refine Prod.ext (S.targets.injective_jetValue (Lp.ext ?_)) (h5.trans h3)
  filter_upwards [h4, Lp.coeFn_zero PairSpace 2 T.volume] with x h6 h7
  refine h6.trans (Eq.trans ?_ (h7.symm.trans (congrArg (fun f : Lp PairSpace 2 T.volume => f x)
    (map_zero S.targets.jetValue).symm)))
  exact (P.sliceEquation_add z l w x).trans
    ((congrArg₂ (· + ·) (congrFun h1 x) (congrFun h2 x)).trans (add_zero 0))

end FurtherProofs.MonopoleKnot
