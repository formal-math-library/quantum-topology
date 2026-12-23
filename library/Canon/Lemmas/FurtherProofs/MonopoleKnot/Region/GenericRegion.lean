/-
Generic regions of monopoles on a cobordism.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Levels
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.RegularRegion

/-!
# Generic regions

The border of a region of monopoles on a four-manifold with two ends becomes regular if its level is
changed slightly.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.exists_isRegion`
-/

open scoped Manifold ContDiff
open Manifold Module Set

namespace FurtherProofs.MonopoleKnot.SpincBundle.Continuation

open InstantonKnot

/-- **Generic regions.**  Small changes of the level make the border of a region regular. -/
theorem exists_isRegion {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
    [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {N N' : CountedDatum}
    {V : S.Continuation N N'} {P : S.Family Unit} {b : (M → PairSpace) → ℝ} [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] (hE : finrank ℝ E = 4)
    (hP : P.IsRegularOver V (fun _ _ => ()) univ 1) (hb : S.theory.IsCondition fun _ : Unit => b)
    (hb0 : ∃ r, ∀ v, r < b v) (r₀ : ℝ) {ν : ℝ} (hν : 0 < ν) :
    ∃ r, |r - r₀| < ν ∧ V.IsRegion P fun v => b v - r := by
  obtain ⟨G, -, hGd, hG⟩ := hP.hasRegularEnds.exists_isGδ_isRegularTo hE zero_le_one
    (fun x => (hP.isRegularTo x).mono fun z hz => ⟨hz, subset_closure trivial⟩) hb
  obtain ⟨r, hr, hrG⟩ := Metric.dense_iff.1 hGd r₀ ν hν
  refine ⟨r, hr, hP, hb.comp (f := fun p => p.2 - r) (by fun_prop),
    hb0.imp' (· - r) fun t ht v => sub_lt_sub_right (ht v) r, fun x z hz L hL hF hi => ?_⟩
  let e : (MeasureTheory.Lp PairSpace 2 T.volume × ℝ) ≃L[ℝ]
      (MeasureTheory.Lp PairSpace 2 T.volume × Unit × ℝ) :=
    ((ContinuousLinearEquiv.refl ℝ (MeasureTheory.Lp PairSpace 2 T.volume)).prodCongr
      (.uniqueProd ℝ ℝ Unit)).symm
  suffices h : Function.Surjective (e.toContinuousLinearMap.comp L) from
    (EquivLike.comp_surjective L e).1 h
  let k := LinearEquiv.ofEq _ _ (e.toLinearEquiv.ker_comp L.toLinearMap)
  let q := Submodule.Quotient.equiv (LinearMap.range L.toLinearMap)
    (LinearMap.range (e.toContinuousLinearMap.comp L).toLinearMap) e.toLinearEquiv
    (LinearMap.range_comp _ _).symm
  refine hG r hrG x z ?_ (e.toContinuousLinearMap.comp L) ?_ ?_ ?_
  · exact ⟨⟨hz.1.1, hz.1.2, Prod.ext rfl hz.1.3⟩, hz.2⟩
  · exact fun l J w hw =>
      ⟨(hL l J w hw).1, (hasDerivAt_const (0 : ℝ) ()).prodMk (hL l J w hw).2⟩
  · have : FiniteDimensional ℝ (LinearMap.ker L.toLinearMap) := hF.finite_ker
    have : FiniteDimensional ℝ (_ ⧸ LinearMap.range L.toLinearMap) := hF.finite_coker
    have hc : IsClosed (Set.range (⇑e ∘ ⇑L)) := by
      rw [Set.range_comp]
      exact e.toHomeomorph.isClosed_image.2 hF.isClosed_range
    exact FloerAnalysis.isFredholm_of_semiFredholm k.symm.finiteDimensional hc q.finiteDimensional
  · refine le_of_eq_of_le ?_ hi
    rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub]
    exact congrArg₂ (fun m n : ℕ => (m : ℤ) - n) k.finrank_eq q.finrank_eq.symm

end FurtherProofs.MonopoleKnot.SpincBundle.Continuation
