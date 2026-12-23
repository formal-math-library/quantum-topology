/-
Regularity of solutions of the perturbed Seiberg-Witten equations with gauge fixing.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SmoothJet
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.SmoothEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Regularity.RoughTerm

/-!
# Regularity of solutions

A pair of class `L²_1` is a solution of the Seiberg-Witten equations with gauge fixing and with tame
perturbations on necks, if the values at smooth pairs which tend to it converge to zero.  Such pairs
are smooth.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.exists_isSmooth_of_tendsto`: regularity.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (ConvergesLocally convergesInMean_one_bilin
  convergesInMean_finsetSum)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {w : ℕ → M → PairSpace} {f u η : M → PairSpace}
  {g : M → PiLp 2 fun _ : Fin 4 => PairSpace}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The equations with gauge fixing for a sum of two pairs. -/
private theorem equation_add_fixing {v : M → PairSpace} {x : M} (hu : S.pairs.IsDiffAt u x)
    (hv : S.pairs.IsDiffAt v x) (a b : PairSpace) :
    S.equation (fun y => u y + v y) x + (a + b) + fixing T u v x = S.equation u x + a + b +
      symbolMap pairSymbol (S.pairs.gradient v x) +
        pairProduct (u x + (1 / 2 : ℝ) • v x) (v x) := by
  rw [add_right_comm, S.equation_add hu hv, linearisation, symbolMap_apply, map_add, map_smul]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, MetricBundle.gradient_apply]
  abel

/-- **Solutions of class `L²_1` are smooth.** -/
theorem exists_isSmooth_of_tendsto {ι : Type*} [Fintype ι] (N : ι → S.NeckTerm) (c : ι → ℝ)
    (hu : S.pairs.IsSmooth u) (hη : S.targets.IsSmooth η)
    (h : ∀ K, IsCompact K → S.pairs.TendstoJet K w f g)
    (h0 : ConvergesLocally 2 T.volume (fun k x => S.equation (fun y => u y + w k y) x +
      (η x + ∑ i, c i • (N i).term (N i).weight (fun y => u y + w k y) x) + fixing T u (w k) x) 0) :
    ∃ v, S.pairs.IsSmooth v ∧ f =ᵐ[T.volume] v := by
  cases isEmpty_or_nonempty M
  · exact ⟨f, MetricBundle.isSmooth_iff.2 fun x => isEmptyElim x, ae_eq_refl _⟩
  have hw := (h ∅ isCompact_empty).isSmooth
  choose κ hκ hκm using fun i => (N i).exists_limit_term fun K hK => (h K hK).add_const hK hu
  have he := S.isSmooth_equation hu
  have heq : ∀ᵐ x ∂T.volume, ∑ i, pairSymbol i (g x i) + pairProduct (u x) (f x) +
      (1 / 2 : ℝ) • pairProduct (f x) (f x) =
        (-1 : ℝ) • (S.equation u x + η x + ∑ i, c i • κ i x) := by
    have h1 (K : Set M) (hK : IsCompact K) : ∀ᵐ x ∂T.volume.restrict K,
        S.equation u x + η x + ∑ i, c i • κ i x + symbolMap pairSymbol (g x) +
          pairProduct (u x + (1 / 2 : ℝ) • f x) (f x) = 0 := by
      have h2 : ConvergesLocally 2 T.volume (fun k => S.equation u + η + (fun x => ∑ i,
          (c i • ContinuousLinearMap.id ℝ PairSpace)
            ((N i).term (N i).weight (fun y => u y + w k y) x)) +
              fun x => symbolMap pairSymbol (S.pairs.gradient (w k) x)) (S.equation u + η +
                (fun x => ∑ i, (c i • ContinuousLinearMap.id ℝ PairSpace) (κ i x)) +
                  fun x => symbolMap pairSymbol (g x)) := fun K hK =>
        (((ConvergesInMean.const (he.memLp_restrict 2 hK)).add
          (ConvergesInMean.const (hη.memLp_restrict 2 hK))).add (convergesInMean_finsetSum _
            fun i => (hκ i K hK).clm _)).add ((h K hK).gradient.clm _)
      have h3 := (h2.of_two K hK).add (convergesInMean_one_bilin pairProduct.toContinuousBilinearMap
        ((ConvergesInMean.const (hu.memLp_restrict 2 hK)).add ((h K hK).value.clm
          ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ PairSpace))) (h K hK).value)
      refine (ae_eq_of_convergesInMean one_ne_zero one_ne_zero h3 ((h0.of_two K hK).congr
        (fun k => ae_of_all _ fun x => ?_) (ae_eq_refl _)))
      exact equation_add_fixing (hu.isDiffAt x) ((hw k).isDiffAt x) _ _
    have h2 := (ae_restrict_iUnion_iff (compactCovering M) fun x => S.equation u x + η x +
      ∑ i, c i • κ i x + symbolMap pairSymbol (g x) +
        pairProduct (u x + (1 / 2 : ℝ) • f x) (f x) = 0).2 fun n =>
          h1 _ (isCompact_compactCovering M n)
    rw [iUnion_compactCovering, Measure.restrict_univ] at h2
    filter_upwards [h2] with x hx
    rw [neg_smul, one_smul, eq_neg_iff_add_eq_zero, ← hx, symbolMap_apply, map_add, map_smul]
    simp only [LinearMap.add_apply, LinearMap.smul_apply]
    abel
  refine (MetricBundle.TendstoJet.isLocalJet h).exists_isSmooth T.finrank_eq
    S.isParallelSymbol_pairSymbol isDiracSymbol_pairSymbol
    (Z := fun x => (pairProduct (u x)).toContinuousLinearMap)
    (fun x v hv => S.isParallelPairing_pairProduct.isSmoothAt (hu.isSmoothAt x) hv)
    (S.isParallelPairing_pairProduct.const_smul (1 / 2)) heq fun m hm => ?_
  have h1 (s : Finset ι) : S.targets.MemLoc (m + 1) fun x => ∑ i ∈ s, c i • κ i x := by
    classical
    induction s using Finset.induction_on with
    | empty => exact MetricBundle.isSmooth_zero.memLoc _
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((hκm i m ((hu.memLoc _).add hm)).const_smul (c i)).add ih
  exact (((he.memLoc _).add (hη.memLoc _)).add (h1 Finset.univ)).const_smul (-1)

end FurtherProofs.MonopoleKnot.SpincBundle
