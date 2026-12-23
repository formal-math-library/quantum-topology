/-
The linearised Seiberg-Witten equations at a constant path on a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CylinderOperator
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Cylinder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.SliceHessian
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Limits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.SliceDerivative

/-!
# Constant paths on a cylinder

A monopole on a closed three-manifold is a solution on the cylinder which is constant in time.  The
linearised equation there has the form `d/dt + H` everywhere, with the extended Hessian `H`.  So it
is an isomorphism if the monopole is non-degenerate.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isCylinderOperator_family`: the linearised equation.
* `FurtherProofs.MonopoleKnot.SliceDatum.isInvertible_family`: it is an isomorphism.
-/

open scoped ContDiff ENNReal
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {x : MonopoleFloer.Field D.Slice}

/-- The linearised equation at a constant path, for smooth fields. -/
private theorem slicePair_linearised (hx : IsSmoothField x) {c : ℝ → D.Slice → ℝ}
    {z : ℝ → MonopoleFloer.Field D.Slice} (hw : D.spinc.pairs.IsSmooth (D.pathEquiv (c, z)))
    (hv : D.pairs.cylinder.IsSmooth fun p => slicePair (D.pathEquiv (c, z) p)) (p : ℝ × D.Slice) :
    slicePair (∑ i, pairSymbol i (D.spinc.pairs.deriv i (D.pathEquiv (c, z)) p) +
      (pairProduct (D.pathEquiv (0, fun _ => x) p) (D.pathEquiv (c, z) p) +
        D.pathEquiv (0, fun t => fieldDerivative D.perturbation ![z t] x) p)) =
      D.pairs.cylinder.deriv 0 (fun p => slicePair (D.pathEquiv (c, z) p)) p +
        D.hessian hx (hv.path p.1) p.2 := by
  have h1 := ((isSmooth_toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero).1 hw).comp
    (contMDiff_const.prodMk contMDiff_id : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun y : D.Slice => (p.1, y))
  have h2 : IsSmoothExtended (c p.1, z p.1) := ⟨contDiff_fst.comp_contMDiff h1,
    (contDiff_fst.comp contDiff_snd).comp_contMDiff h1,
    (contDiff_snd.comp contDiff_snd).comp_contMDiff h1⟩
  have h3 : hv.path p.1 = .mk D.pairs (D.toSection (c p.1, z p.1)) (D.isSmooth_toSection h2) :=
    DFunLike.ext _ _ fun y => D.slicePair_pathEquiv c z (p.1, y)
  have h4 (i : Fin 4) := D.isParallel_slicePair.deriv (hw.isDiffAt p) i
  have h5 (i : Fin 3) : D.pairs.deriv i (D.toSection (c p.1, z p.1)) p.2 =
      slicePair (D.spinc.pairs.deriv i.succ (D.pathEquiv (c, z)) p) :=
    (MetricBundle.cylinder_deriv_succ (hv.isDiffAt p) i).symm.trans (h4 i.succ)
  have h6 (c : ℝ → D.Slice → ℝ) (z : ℝ → MonopoleFloer.Field D.Slice) :
      slicePair.symm (D.toSection (c p.1, z p.1) p.2) = D.pathEquiv (c, z) p := by
    rw [← D.slicePair_pathEquiv, slicePair.symm_apply_apply]
  have h7 : slicePair.symm (D.toSection (0, x) p.2) = D.pathEquiv (0, fun _ => x) p :=
    h6 0 fun _ => x
  rw [h3, hessian_eq hx h2, Fin.sum_univ_succ, pairSymbol_zero]
  simp only [h5, slicePair.symm_apply_apply, map_add, map_sum]
  rw [h7, h6, add_assoc]
  exact congrArg (· + _) (h4 0).symm

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {l : Λ}
  {B : Lp PairSpace 2 D.metric.cylinder.volume →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume}
  (hB : (D.family Λ).IsTermDeriv l (D.pathEquiv (0, fun _ => x)) B)
include hB

/-- The derivative of the perturbation at a constant path. -/
private theorem ae_eq_fieldDerivative (hx : IsSmoothField x) {J : D.spinc.pairs.jets}
    {c : ℝ → D.Slice → ℝ} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hJ : D.spinc.pairs.IsJet J.1 (D.pathEquiv (c, z))) :
    ∀ᵐ p ∂D.metric.cylinder.volume, B (D.spinc.pairs.jetValue J) p =
      D.pathEquiv (0, fun t => fieldDerivative D.perturbation ![z t] x) p := by
  filter_upwards [hB J _ hJ] with p hp
  have h1 := D.neck.hasDerivAt_term 1 (D.isSmooth_pathEquiv_const hx) hJ.isSmooth
    (t := p.1) (mem_univ _) p.2
  have h2 : Unique (D.family Λ).Index := inferInstanceAs (Unique Unit)
  have h3 (v : ℝ → D.Slice → ℝ) (w : ℝ → MonopoleFloer.Field D.Slice) :
      D.neck.slice (D.pathEquiv (v, w)) = w :=
    congrArg Prod.snd (D.pathEquiv.symm_apply_apply (v, w))
  rw [h3, h3] at h1
  refine (hp.unique (h1.congr_of_eventuallyEq (.of_forall fun s => ?_))).trans (one_smul ℝ _)
  exact (zero_add _).trans ((Fintype.sum_unique _).trans (one_smul ℝ _))

variable (hm : MemLp (fun p => (pairProduct (D.pathEquiv (0, fun _ => x) p)).toContinuousLinearMap)
  ∞ D.metric.cylinder.volume)

/-- **The linearised equation at a constant path** is `d/dt + H` with the extended Hessian `H`. -/
theorem isCylinderOperator_family (hx : IsSmoothField x) :
    IsCylinderOperator (D.hessian hx) slicePair slicePair
      (D.spinc.pairs.diracOperator pairSymbol (fieldMulL _ _ hm + B)) := by
  intro J w hJ _ hv
  obtain ⟨⟨c, z⟩, rfl⟩ := D.pathEquiv.surjective w
  filter_upwards [hJ.coeFn_diracOperator_fieldMulL pairSymbol hm B, ae_eq_fieldDerivative hB hx hJ]
    with p h1 h2
  rw [h1, h2]
  exact slicePair_linearised hx hJ.isSmooth hv p

/-- **The linearised equation at a constant path** is an isomorphism if the monopole on the slice is
non-degenerate. -/
theorem isInvertible_family (hx : D.IsNondegenerate x)
    (hB' : PropertyP.IsLayered D.cylinder.time B) :
    (D.spinc.pairs.diracOperator pairSymbol (fieldMulL _ _ hm + B)).IsInvertible := by
  have h : IsEndSystem D.cylinder.time fun k => (D.cylinder.toEnd k).toMetricEnd :=
    D.cylinder.isEndSystem
  obtain ⟨c, hc, hD⟩ := exists_isSliceOperator_hessian hx.1 hx.2
  obtain ⟨R, hR⟩ := h.exists_isCurvatureBound fun k => (D.cylinder.toEnd k).isSliceBundle_pairs
  obtain ⟨R', hR'⟩ := h.exists_isCurvatureBound fun k => (D.cylinder.toEnd k).isSliceBundle_targets
  exact D.spinc.isParallelSymbol_pairSymbol.isInvertible_of_isCylinderOperator
    isDiracSymbol_pairSymbol hR hR' h.isExhaustion ((PropertyP.isLayered_fieldMulL hm _).add hB')
      D.isParallel_slicePair D.isParallel_slicePair_targets
        (isCylinderOperator_family hB hm hx.1.smooth) hD hc

end FurtherProofs.MonopoleKnot.SliceDatum
