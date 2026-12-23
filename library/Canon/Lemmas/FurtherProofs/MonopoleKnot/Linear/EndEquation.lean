/-
The linearised Seiberg-Witten equations at pairs which are constant on the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndFredholm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.SliceBundles
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.SliceHessian
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.TermDeriv

/-!
# The linearised equations on cylindrical ends

Far out on the ends of a four-manifold the linearised Seiberg-Witten equations at a pair which is
constant there are `d/dt + D`, where `D` is the extended Hessian of the slice at the limit.  If the
limits are non-degenerate monopoles these operators are bounded below, so the linearised equations
are Fredholm.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsTermDeriv.isFredholm`: the linearised equations
  are Fredholm.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MonopoleFloer Filter MeasureTheory
open FurtherProofs.PropertyP (IsLayered isLayered_fieldMulL)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {u w : M → PairSpace}

/-- The extended Hessian at the slices of a field on an end. -/
private theorem End.hessian_eq (e : S.End) {x : MonopoleFloer.Field e.datum.Slice}
    (hx : IsSmoothField x) (hw : S.pairs.IsSmooth w) {t : ℝ} (ht : t ∈ e.times)
    (hu : e.time u t = 0 ∧ e.slice u t = x) {v : SmoothSection e.datum.pairs}
    (hv : ∀ y, v y = slicePair (w (e.map (t, y)))) (y : e.datum.Slice) :
    e.datum.hessian hx v y =
      ∑ i, slicePair (pairSymbol i.succ (slicePair.symm (e.datum.pairs.deriv i ⇑v y))) +
        slicePair (pairProduct (u (e.map (t, y))) (w (e.map (t, y))) +
          e.datum.pathEquiv (0, fun _ =>
            fieldDerivative e.datum.perturbation ![e.slice w t] (e.slice u t)) (t, y)) := by
  have h1 (v : M → PairSpace) (y) : slicePair (v (e.map (t, y))) =
      e.datum.toSection (e.time v t, e.slice v t) y := by
    rw [← e.toPath_time_slice v (t, y)]
    rfl
  have hws : IsSmoothExtended (e.time w t, e.slice w t) := by
    obtain ⟨c, z, hz, hcz⟩ := e.exists_path hw (e.isOpen_times.mem_nhds ht)
    obtain ⟨h2, h3⟩ := hcz.self_of_nhds
    have h4 := hz.comp (contMDiff_const.prodMk contMDiff_id : ContMDiff (𝓡 3) _ ∞ fun y => (t, y))
    rw [← h2, ← h3]
    exact ⟨contDiff_fst.comp_contMDiff h4, (contDiff_fst.comp contDiff_snd).comp_contMDiff h4,
      (contDiff_snd.comp contDiff_snd).comp_contMDiff h4⟩
  have h2 : v = .mk e.datum.pairs (e.datum.toSection (e.time w t, e.slice w t))
      (e.datum.isSmooth_toSection hws) := DFunLike.ext _ _ fun y => (hv y).trans (h1 w y)
  subst h2
  have h3 := h1 u y
  rw [hu.1, hu.2] at h3
  rw [SliceDatum.hessian_eq hx hws, ← h3, ← h1 w y, slicePair.symm_apply_apply,
    slicePair.symm_apply_apply, map_add, SliceDatum.slicePair_pathEquiv, hu.2]
  rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : S.Family Λ} {l : Λ}
  {B : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume}
  {κ : Type*} {τ : M → ℝ} {Φ : κ → S.End} {x : ∀ k, MonopoleFloer.Field (Φ k).datum.Slice} {R : ℝ}
  (h : IsEndSystem τ fun k => (Φ k).toMetricEnd)
include h

/-- **The linearised equations on the ends**, at a pair which is constant far out. -/
theorem Family.IsTermDeriv.isEndOperator (hP : P.IsAdapted Φ) (hu : S.pairs.IsSmooth u)
    (hx : ∀ k, IsSmoothField (x k))
    (hux : ∀ k t, R < (Φ k).sign * t → (Φ k).time u t = 0 ∧ (Φ k).slice u t = x k)
    (hB : P.IsTermDeriv l u B)
    (hm : MemLp (fun y => (pairProduct (u y)).toContinuousLinearMap) ∞ T.volume) :
    ∃ R' > 0, IsEndOperator τ (fun k => (Φ k).toMetricEnd) (fun k => (Φ k).datum.hessian (hx k)) R'
      slicePair slicePair (S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ hm + B)) := by
  obtain ⟨R₀, hR₀⟩ := hP
  have hR : 0 < max (max R₀ R) 1 := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ∀ k, SmoothSection (Φ k).datum.pairs → (Φ k).datum.Slice → SlicePair,
      ∀ k v y, (Φ k).datum.hessian (hx k) v y = ∑ i, slicePair (pairSymbol i.succ
        (slicePair.symm ((Φ k).datum.pairs.deriv i ⇑v y))) + K k v y :=
    ⟨fun k v y => (Φ k).datum.hessian (hx k) v y - ∑ i, slicePair (pairSymbol i.succ
      (slicePair.symm ((Φ k).datum.pairs.deriv i ⇑v y))), fun k v y => (add_sub_cancel _ _).symm⟩
  have h1 := isEndOperator_diracOperator (F := S.pairs) (F₁ := fun k => (Φ k).datum.pairs)
    (D := fun k => (Φ k).datum.hessian (hx k)) (R := max (max R₀ R) 1) (σ := slicePair)
      (γ := pairSymbol) (B := fieldMulL T.volume _ hm + B) h hR
        (fun k => (Φ k).isSliceBundle_pairs) fun p => by rw [pairSymbol_zero]
  refine ⟨_, hR, h1 K hK fun J w hJ hw hs k hv => ?_⟩
  have h4 : ∀ᵐ y ∂T.volume, (fieldMulL T.volume _ hm + B) (S.pairs.jetValue J) y =
      pairProduct (u y) (w y) + B (S.pairs.jetValue J) y ∧
        HasDerivAt (fun s : ℝ => P.term l (u + s • w) y) (B (S.pairs.jetValue J) y) 0 := by
    filter_upwards [hB J w hJ, coeFn_fieldMulL hm (S.pairs.jetValue J), hJ.fst_ae_eq,
      Lp.coeFn_add (fieldMulL T.volume _ hm (S.pairs.jetValue J)) (B (S.pairs.jetValue J))]
      with y h5 h6 h7 h8
    refine ⟨h8.trans (congrArg (· + _) (h6.trans ?_)), h5⟩
    exact congrArg (pairProduct (u y)) h7
  filter_upwards [(Φ k).toMetricEnd.isIdentification.ae_comp h4] with p hp hpR
  have hp' := ((Φ k).toMetricEnd.mem_source_map p).2 (hR.trans hpR)
  obtain ⟨h5, h6⟩ := hp hp'
  have ht : p.1 ∈ (Φ k).times := ((Φ k).mem_times p.1).2 (hR.trans hpR)
  have h7 := (Φ k).hessian_eq (hx k) hJ.isSmooth ht
    (hux k p.1 (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hpR)) (v := hv.path p.1)
      (fun y => congrArg slicePair (MetricFrame.End.pull_apply _
        (((Φ k).toMetricEnd.mem_source_map (p.1, y)).2 (hR.trans hpR)))) p.2
  have h8 := add_left_cancel ((hK k (hv.path p.1) p.2).symm.trans h7)
  rw [MetricFrame.End.pull_apply _ hp', h5]
  refine (congrArg (fun q => slicePair (_ + q)) (Family.eq_pathEquiv_of_hasDerivAt ht
    (hR₀ k l · p.1 p.2 (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hpR)) hu
      hJ.isSmooth h6)).trans h8.symm

/-- **The linearised equations are Fredholm** at a pair which is constant far out, if the limits are
non-degenerate. -/
theorem Family.IsTermDeriv.isFredholm [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    [Finite κ] (hx : ∀ k, IsMonopole (Φ k).datum.isLocalFrameOn (Φ k).datum.field
      (Φ k).datum.perturbation (x k))
    (hN : ∀ k, IsNondegenerate (Φ k).datum.isLocalFrameOn (Φ k).datum.field
      (Φ k).datum.perturbation (blowUp (Φ k).datum.frame (x k)))
    (hP : P.IsAdapted Φ) (hu : S.pairs.IsSmooth u)
    (hux : ∀ k t, R < (Φ k).sign * t → (Φ k).time u t = 0 ∧ (Φ k).slice u t = x k)
    (hB : P.IsTermDeriv l u B) (hB' : IsLayered τ B)
    (hm : MemLp (fun y => (pairProduct (u y)).toContinuousLinearMap) ∞ T.volume) :
    (S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ hm + B)).IsFredholm := by
  obtain ⟨R', hR', h1⟩ := hB.isEndOperator h hP hu (fun k => (hx k).smooth) hux hm
  choose c hc hD using fun k => SliceDatum.exists_isSliceOperator_hessian (hx k) (hN k)
  obtain ⟨c', hc', hc0⟩ := ((Filter.eventually_all.2 fun k => Ioo_mem_nhdsGT (hc k)).and
    self_mem_nhdsWithin).exists
  exact (S.isParallelSymbol_pairSymbol.isFredholm_of_isEndOperator isDiracSymbol_pairSymbol h
    (fun k => (Φ k).isSliceBundle_pairs) (fun k => (Φ k).isSliceBundle_targets)
      ((isLayered_fieldMulL hm τ).add hB') h1 hR'
        (fun k => (hD k).mono (le_of_lt hc0) (hc' k).2.le) hc0).1

end FurtherProofs.MonopoleKnot.SpincBundle
