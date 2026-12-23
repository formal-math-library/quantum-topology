/-
The index of the linearised equation of anti-self-duality on closed four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Deformation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.MetricProblem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.MovingMetric
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.OtherMetrics
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Vanishing

/-!
# The index on closed manifolds

On a closed four-manifold the linearised equation of anti-self-duality with gauge fixing is a
Fredholm operator.  Its index is the same for equivalent bundles.  So it does not depend on the
metric and on the connection.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isDeformation`: the operator for any metric
  at any connection.
* `FurtherProofs.InstantonKnot.QuaternionBundle.isDeformation_diracOperator`: the operator at the
  reference connection.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.index_imaginaryForms_eq`: **the
  index depends on the bundle only**.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

/-- Isomorphisms keep the index. -/
private theorem index_eq_of_forall {X Y X' Y' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] {D : X →L[ℝ] Y} {D' : X' →L[ℝ] Y'} {a : X ≃L[ℝ] X'}
    {b : Y ≃L[ℝ] Y'} (hD : D.IsFredholm) (h : ∀ x, D' (a x) = b (D x)) :
    D'.toLinearMap.index = D.toLinearMap.index := by
  have h1 : (b : Y →L[ℝ] Y') ∘L D ∘L (a.symm : X' →L[ℝ] X) = D' :=
    ContinuousLinearMap.ext fun x => (h _).symm.trans (congrArg D' (a.apply_symm_apply x))
  exact h1 ▸ (FloerAnalysis.isFredholm_equiv_comp hD a.symm b).2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- The linearised equation at the reference connection. -/
theorem isDeformation_diracOperator :
    F.IsDeformation 1 0 (F.imaginaryForms.diracOperator imaginarySymbol 0) := fun J w hJ => by
  filter_upwards [hJ.coeFn_diracOperator imaginarySymbol] with x hx
  have ha := (isConnection_toForm hJ.isSmooth).1.isSmoothAt x
  have h1 (i : Fin 4) := isParallel_toForm.deriv (hJ.isSmooth.isDiffAt x) i
  rw [deformation_stretch isOpen_univ (fun _ _ => rfl) (mem_univ x) 0 ha, hx, deformation_eq,
    map_sum, Pi.zero_apply, map_zero]
  simp only [toForm_imaginarySymbol]
  exact (Finset.sum_congr rfl fun i _ => congrArg _ (h1 i).symm).trans (add_zero _).symm

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

variable (F) in
/-- The linearised equation on a closed manifold. -/
theorem exists_isDeformation (G : T.Stretch) {A : M → FormSpace} (hA : F.IsConnection A) :
    ∃ D, F.IsDeformation G A D := by
  obtain ⟨-, D, -, -, hD⟩ := F.exists_contDiff_deformation (Λ := ℝ)
    (MetricFrame.isSmoothFamily_const G) isCompact_univ (fun _ x hx => absurd (mem_univ x) hx)
      hA.1.isSmoothFamily (fun _ => hA) hA
        ((isCompact_range hA.1.continuous_norm).bddAbove.imp fun _ h x => h ⟨x, rfl⟩)
          fun _ x hx => absurd (mem_univ x) hx
  exact ⟨D 0, hD 0⟩

/-- The index is the same for all metrics and all connections on the bundle. -/
private theorem IsDeformation.index_eq {G : T.Stretch} (hG : ∀ x, (G.toFun x).PosDef)
    {A : M → FormSpace} (hA : F.IsConnection A)
    {D : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} (hD : F.IsDeformation G A D) :
    D.toLinearMap.index = (F.imaginaryForms.diracOperator imaginarySymbol 0).toLinearMap.index := by
  have hf := F.isParallelSymbol_imaginarySymbol.isFredholm_of_compactSpace
    isDiracSymbol_imaginarySymbol
  have h1 := F.isFredholm_index_eq_of_posDef isCompact_univ (fun x hx => absurd (mem_univ x) hx) hG
    hA ((isCompact_range hA.1.continuous_norm).bddAbove.imp fun _ h x => h ⟨x, rfl⟩) (B := 0)
      (MetricBundle.isLowerTerm_of_isCompactOperator isCompactOperator_zero) (D := D)
        (fun J w hJ => by
          filter_upwards [hD J w hJ, Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x hx hx'
          rw [hx, zero_apply, hx', Pi.zero_apply, map_zero, add_zero])
        (by rw [add_zero]; exact (hf _).1)
  rw [h1.2, add_zero]
  exact (hf _).2.trans (hf 0).2.symm

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [I'.Boundaryless] [T2Space N]
  [CompactSpace N] {T' : MetricFrame I' N 4} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] [I'.Boundaryless] [T2Space N] in
/-- Isomorphic bundles over closed manifolds are equivalent. -/
theorem IsEquivalence.of_compactSpace (hs : j.source = univ) (ht : j.target = univ)
    (hj : T'.IsPositive T j) (hm : ∀ x p q, U x (p * q) = U x p * U x q)
    (hU : F'.IsCovered F.toMetricBundle j U) : F'.IsEquivalence F j U univ where
  source_eq := hs
  target_eq := ht
  isPositive := hj
  map_mul := hm
  isCovered := hU
  isCompact := isCompact_univ
  isIdentification :=
    have h0 (x : N) : x ∉ (j.restr univᶜ).source := by simp
    { contMDiffOn := hj.contMDiffOn.mono fun _ hx => hx.1
      contMDiffOn_symm := hj.contMDiffOn_symm.mono fun _ hx => hx.1
      mfderiv_frame := fun _ x hx => absurd hx (h0 x)
      contMDiffAt_transition := fun hx => absurd hx (h0 _)
      transition_form := fun _ _ hx => absurd hx (h0 _) }
  lift_eq hx := absurd (mem_univ _) hx

/-- **The index of the linearised equation on a closed four-manifold** depends on the bundle only:
it is the same for equivalent bundles. -/
theorem IsEquivalence.index_imaginaryForms_eq (h : F'.IsEquivalence F j U K) :
    (F'.imaginaryForms.diracOperator imaginarySymbol 0).toLinearMap.index =
      (F.imaginaryForms.diracOperator imaginarySymbol 0).toLinearMap.index := by
  set G := (1 : T.Stretch).comap h.contMDiff h.det_derivMatrix_pos with hG
  have hA : F'.IsConnection (h.carry 0) := h.isConnection_carry.2 isConnection_zero
  obtain ⟨D, hD⟩ := F'.exists_isDeformation G hA
  have hP := h.isImage_comap fun _ : ℝ => (1 : T.Stretch)
  have hc (x : M) : Continuous fun l =>
      ((F.metricProblem fun _ : ℝ => (1 : T.Stretch)).metric l).toFun x :=
    continuous_const (y := (1 : T.Stretch).toFun x)
  have hc' (x : N) : Continuous fun l => ((F'.metricProblem fun _ : ℝ => G).metric l).toFun x :=
    continuous_const (y := G.toFun x)
  refine (hD.index_eq ((1 : T.Stretch).posDef_comap _ _) hA).symm.trans (index_eq_of_forall ?_
    (hP.deformation_jets hc hc' (l := 0) isConnection_zero isDeformation_diracOperator hD))
  exact (F.isParallelSymbol_imaginarySymbol.isFredholm_of_compactSpace
    isDiracSymbol_imaginarySymbol 0).1

end FurtherProofs.InstantonKnot.QuaternionBundle
