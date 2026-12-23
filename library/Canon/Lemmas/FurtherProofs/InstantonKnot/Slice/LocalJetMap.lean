/-
Parallel maps and pairs of sections of local class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormsParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Prod
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.LocalJet

/-!
# Images and pairs of sections of local class `L²_1`

Parallel linear maps carry sections of local class `L²_1` to such sections, and pairs of them are
sections of this class of the sum of the bundles.

## Main results

* `FurtherProofs.InstantonKnot.IsParallel.isLocalJet`: images.
* `FurtherProofs.InstantonKnot.MetricBundle.IsLocalJet.prod`: pairs.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {F : MetricBundle T V} {F' : MetricBundle T V'} {f : M → V} {g : M → PiLp 2 fun _ : Fin n => V}
  {f' : M → V'} {g' : M → PiLp 2 fun _ : Fin n => V'}

/-- **Images under parallel linear maps.** -/
theorem IsParallel.isLocalJet {L : V →L[ℝ] V'} (hL : IsParallel F F' L.toLinearMap)
    (h : F.IsLocalJet f g) :
    F'.IsLocalJet (fun x => L (f x)) fun x => toLp 2 fun i => L (g x i) := by
  obtain ⟨w, hw, h1, h2⟩ := h
  refine ⟨fun k x => L (w k x), fun k => hL.isSmooth (hw k), fun K hK => (h1 K hK).clm L,
    fun i K hK => ((h2 i K hK).clm L).congr (fun k => ae_of_all _ fun x => ?_) (ae_eq_refl _)⟩
  exact (hL.deriv ((hw k).isDiffAt x) i).symm

omit [FiniteDimensional ℝ V] in
/-- **Pairs of sections.** -/
theorem MetricBundle.IsLocalJet.prod (h : F.IsLocalJet f g) (h' : F'.IsLocalJet f' g') :
    (F.prod F').IsLocalJet (fun x => toLp 2 (f x, f' x)) fun x =>
      toLp 2 fun i => toLp 2 (g x i, g' x i) := by
  obtain ⟨w, hw, h1, h2⟩ := h
  obtain ⟨w', hw', h1', h2'⟩ := h'
  set ε := (prodContinuousLinearEquiv 2 ℝ V V').symm
  have key {K : Set M} {u : ℕ → M → V} {v : M → V} {u' : ℕ → M → V'} {v' : M → V'}
      (h : ConvergesInMean 2 (T.volume.restrict K) u v)
      (h' : ConvergesInMean 2 (T.volume.restrict K) u' v') :
      ConvergesInMean 2 (T.volume.restrict K) (fun k x => toLp 2 (u k x, u' k x))
        fun x => toLp 2 (v x, v' x) := by
    refine ((h.clm (ε ∘L ContinuousLinearMap.inl ℝ V V')).add
      (h'.clm (ε ∘L ContinuousLinearMap.inr ℝ V V'))).congr (fun k => ae_of_all _ fun x => ?_)
        (ae_of_all _ fun x => ?_)
    · exact ofLp_injective 2 (Prod.ext (add_zero _) (zero_add _))
    · exact ofLp_injective 2 (Prod.ext (add_zero _) (zero_add _))
  have hs (k : ℕ) : (F.prod F').IsSmooth fun x => toLp 2 (w k x, w' k x) :=
    isSmooth_prod.2 ⟨hw k, hw' k⟩
  refine ⟨_, hs, fun K hK => key (h1 K hK) (h1' K hK), fun i K hK =>
    (key (h2 i K hK) (h2' i K hK)).congr (fun k => ae_of_all _ fun x => ?_) (ae_eq_refl _)⟩
  exact (deriv_prod ((hs k).isDiffAt x) i).symm

end FurtherProofs.InstantonKnot
