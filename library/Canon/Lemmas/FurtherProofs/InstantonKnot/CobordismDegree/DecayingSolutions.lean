/-
Square integrable solutions of the adjoint of the deformation operator on real one-forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.FormEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.LocallyConstant
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.WeightedKernel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Harmonic

/-!
# Square integrable solutions of the adjoint equation

The operator `(d*, d⁺)` on the real one-forms of a four-manifold has its values in pairs of a
function and a self-dual two-form.  The self-dual part of a closed two-form is a smooth section of
this kind.  On a manifold with cylindrical ends, one at least on each component, the function of a
square integrable solution of the adjoint equation is zero.

## Main results

* `FurtherProofs.InstantonKnot.IsClosedTwo.isSmooth_selfDualPart`: self-dual parts.
* `FurtherProofs.InstantonKnot.IsEndSystem.apply_zero_eq_zero_of_memLp`: the function vanishes.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

/-- **The self-dual part of a closed two-form** is smooth. -/
theorem IsClosedTwo.isSmooth_selfDualPart {F : M → Fin 4 → Fin 4 → ℝ} (hF : IsClosedTwo T F) :
    (trivial T ℝ).values.IsSmooth fun x => (WithLp.toLp 2 (Fin.cons 0 fun i : Fin 3 =>
      F x 0 i.succ + F x (i + 1).succ (i + 2).succ) : PiLp 2 fun _ : Fin 4 => ℝ) := by
  refine isSmooth_iff.2 fun x => ?_
  obtain ⟨a, ha, haF⟩ := hF x
  have h1 := (isParallelSymbol_iff.1 (trivial T ℝ).isParallelSymbol_valueSymbol).isSmooth
    (isSmooth_gradient ha)
  have h2 := (trivial T ℝ).isParallel_values_proj.isSmooth h1
  have h3 := (IsParallel.adjoint (L := PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0)
    (trivial T ℝ).isParallel_values_proj).isSmooth h2
  have h4 := (h1.add (h3.const_smul (-1))).isSmoothAt x
  have h5 (r : ℝ) (j : Fin 4) : (ContinuousLinearMap.adjoint
      (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0 : (PiLp 2 fun _ : Fin 4 => ℝ) →L[ℝ] ℝ) r) j =
        if j = 0 then r else 0 := by
    have h6 := ContinuousLinearMap.adjoint_inner_left
      (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0 : (PiLp 2 fun _ : Fin 4 => ℝ) →L[ℝ] ℝ)
        (EuclideanSpace.single j (1 : ℝ)) r
    rw [EuclideanSpace.inner_single_right] at h6
    simpa [Pi.single_apply, eq_comm] using h6
  refine h4.congr_of_eventuallyEq (haF.mono fun y hy => ?_)
  have h6 : symbolMap (valueSymbol ℝ) ((trivial T ℝ).forms.gradient a y) =
      ∑ k, valueSymbol ℝ k ((trivial T ℝ).forms.deriv k a y) := symbolMap_apply _ _
  refine PiLp.ext fun j => Eq.trans ?_ (congrArg₂ (fun u v : ℝ => u + -1 * v)
    (congrArg (fun p : PiLp 2 fun _ : Fin 4 => ℝ => p j) h6.symm) (h5 _ j).symm)
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [if_pos rfl, ← h6, neg_one_mul]
    exact (add_neg_cancel _).symm
  · rw [if_neg i.succ_ne_zero, mul_zero, add_zero, sum_valueSymbol_deriv_succ, hy, hy]
    rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M]
  [T2Space M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {τ : M → ℝ}
  {Φ : κ → T.End J}

/-- **The function of a square integrable solution** of the adjoint equation is zero. -/
theorem IsEndSystem.apply_zero_eq_zero_of_memLp (h : IsEndSystem τ Φ)
    (hc : ∀ k, ConnectedSpace (Φ k).Slice) (hM : ∀ x : M, ∃ y ∈ connectedComponent x, 0 < τ y)
    {b : M → PiLp 2 fun _ : Fin 4 => ℝ} (hb : (trivial T ℝ).values.IsSmooth b)
    (heq : ∀ x, ∑ k, ContinuousLinearMap.adjoint (valueSymbol ℝ k)
      ((trivial T ℝ).values.deriv k b x) = 0)
    (hL : MemLp b 2 T.volume) (x : M) : b x 0 = 0 := by
  have hf : (trivial T ℝ).IsSmooth fun x => b x 0 :=
    (trivial T ℝ).isParallel_values_proj.isSmooth hb
  have hg : (trivial T ℝ).gradient (fun x => b x 0) = 0 :=
    gradient_eq_zero_of_inner_divergence h.isExhaustion hf (hL.eval_piLp 0) fun x => by
      rw [divergence_gradient_eq_zero hb heq, Pi.zero_apply, inner_zero_right]
  have h1 : IsLocallyConstant fun x => b x 0 :=
    isLocallyConstant_iff_gradient_eq_zero.2 ⟨isSmooth_trivial.1 hf, hg⟩
  obtain ⟨y, hyx, hy⟩ := hM x
  obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq hy
  have hp' := ((Φ k).mem_source_map p).1 hp
  -- the function is constant on the component of `x`, which contains a slice
  have h2 : Continuous fun y => (Φ k).map (p.1, y) :=
    (Φ k).map.continuousOn.comp_continuous (by fun_prop) fun y => ((Φ k).mem_source_map _).2 hp'
  have h3 (y : (Φ k).Slice) : b ((Φ k).map (p.1, y)) 0 = b x 0 :=
    ((h1.comp_continuous h2).apply_eq_of_preconnectedSpace y p.2).trans
      (h1.apply_eq_of_isPreconnected isPreconnected_connectedComponent hyx mem_connectedComponent)
  have hG : (trivial (Φ k).frame ℝ).cylinder.forms.IsIdentification (trivial T ℝ).values
      (Φ k).map := by
    rw [← cylinder_values, cylinder_trivial]
    exact (Φ k).isIdentification.trivial.values
  have h4 := h.integral_inner_zero_eq_zero hG hb
    (fun x => sum_adjoint_valueSymbol_eq_zero_iff.1 (heq x))
    (hL.indicator (Φ k).map.open_target.measurableSet) hp' (f := fun _ => 1)
    (isSmooth_trivial.2 contMDiff_const)
    (isLocallyConstant_iff_gradient_eq_zero.1 (IsLocallyConstant.const 1)).2
  have h5 : (Φ k).frame.volume.real univ ≠ 0 :=
    (ENNReal.toReal_pos (isOpen_univ.measure_ne_zero _ ⟨p.2, mem_univ _⟩) (measure_ne_top _ _)).ne'
  simp only [h3] at h4
  simpa [h5] using h4

end FurtherProofs.InstantonKnot
