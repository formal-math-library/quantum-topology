/-
The index of the deformation operator on the four-sphere and on the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Symmetric.ValueCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Deformation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Vanishing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Symmetric.CurvatureMatrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Symmetric.Lift

/-!
# The deformation operator on spheres and projective planes

On the four-sphere and on the projective plane with the orientation opposite to the complex one the
curvature terms in the formulas of Weitzenböck for the operator `(d*, d⁺)` are positive on one-forms
and on self-dual forms.  So its index is minus the number of the parallel sections, for every bundle
whose curvature is a small multiple of the Kähler form.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.index_valueSymbol_of_riemann`: the index.
* `FurtherProofs.InstantonKnot.ProjectiveCover.riemann_eq`: the Riemannian curvature.
-/

open scoped InnerProductSpace Manifold ContDiff
open RCLike Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {T : MetricFrame I M 4}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [BoundarylessManifold I M] in
/-- The projection of the pairs to the sections, and its adjoint. -/
private theorem exists_isParallel_proj (F : MetricBundle T V) :
    ∃ L : (PiLp 2 fun _ : Fin 4 => V) →L[ℝ] V, IsParallel F.values F (L : _ →ₗ[ℝ] V) ∧
      (∀ p, L p = p 0) ∧ ∀ v, ContinuousLinearMap.adjoint L v = WithLp.toLp 2 (Pi.single 0 v) := by
  refine ⟨PiLp.proj 2 (fun _ : Fin 4 => V) 0, F.isParallel_values_proj, fun _ => rfl, fun v =>
    ext_inner_right ℝ fun u => ?_⟩
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm
    simp [hm]
  · simp

section Curvature

variable {κ : Matrix (Fin 4) (Fin 4) ℤ} (hκ : κ = 0 ∨ κ = kaehlerMatrix)
  (hT : ∀ k x, x ∈ T.source k → ∀ i j m l, T.riemann k i j x m l = symmetricCurvature κ i j m l)
  {F : MetricBundle T V} (hF : ∀ k x, x ∈ T.source k → ∃ J : V →L[ℝ] V,
    (∀ v, ‖J v‖ ≤ 2 * ‖v‖) ∧ ∀ i j, F.gaugeCurvature k i j x = (κ i j : ℝ) • J)
include hT hF

/-- The curvature on one-forms and on the values. -/
private theorem exists_gaugeCurvature_eq {k : T.Index} {x : M} (hk : x ∈ T.source k) :
    ∃ J : V →L[ℝ] V, (∀ v, ‖J v‖ ≤ 2 * ‖v‖) ∧ (∀ i j a m, F.forms.gaugeCurvature k i j x a m =
        (κ i j : ℝ) • J (a m) + ∑ l, (symmetricCurvature κ i j m l : ℝ) • a l) ∧
      ∀ i j a, F.values.gaugeCurvature k i j x a = F.forms.gaugeCurvature k i j x a +
        ∑ m, (symmetricCurvature κ i j m 0 : ℝ) • valueSymbol V m a := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨J, hJ, h2⟩ := hF k x hk
  refine ⟨J, hJ, fun i j a m => ?_, fun i j a => ?_⟩
  · rw [F.forms_gaugeCurvature_apply hk, h2]
    simp only [hT k x hk]
    rfl
  · simp only [F.values_gaugeCurvature_apply hk, hT k x hk]

include hκ

/-- The curvature term of the deformation operator is not negative. -/
theorem isNonneg_valueSymbol : F.forms.IsNonneg (valueSymbol V) := fun x =>
  ⟨T.index x, T.mem_source_index x, fun a => by
    obtain ⟨J, hJ, hK, -⟩ := exists_gaugeCurvature_eq hT hF (T.mem_source_index x)
    exact sum_inner_valueSymbol_nonpos hκ hK hJ a⟩

/-- The curvature term of the adjoint operator is not negative. -/
theorem isNonneg_adjoint_valueSymbol :
    F.values.IsNonneg fun i => -ContinuousLinearMap.adjoint (valueSymbol V i) := fun x =>
  ⟨T.index x, T.mem_source_index x, fun a => by
    obtain ⟨J, -, hK, hK'⟩ := exists_gaugeCurvature_eq hT hF (T.mem_source_index x)
    exact sum_inner_adjoint_valueSymbol_nonpos hκ hK hK' a⟩

/-- Parallel one-forms are zero. -/
theorem eq_zero_of_mem_parallelSections_forms {w : M → PiLp 2 fun _ : Fin 4 => V}
    (hw : w ∈ F.forms.parallelSections) : w = 0 := by
  funext x
  obtain ⟨J, -, hK, -⟩ := exists_gaugeCurvature_eq hT hF (T.mem_source_index x)
  have h5 := eq_zero_of_forall_curvature hκ hK fun i j =>
    gaugeCurvature_eq_zero hw.1 hw.2 (T.mem_source_index x) i j
  exact (map_eq_zero_iff _ (F.forms.turn (T.index x) x).injective).1 h5

/-- The self-dual parts of parallel pairs are zero. -/
theorem eq_single_of_mem_parallelSections_values {w : M → PiLp 2 fun _ : Fin 4 => V}
    (hw : w ∈ F.values.parallelSections) (x : M) : w x = WithLp.toLp 2 (Pi.single 0 (w x 0)) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hk := T.mem_source_index x
  obtain ⟨J, -, hK, hK'⟩ := exists_gaugeCurvature_eq hT hF hk
  have h1 := eq_zero_of_forall_valueCurvature hκ hK hK' fun i j =>
    gaugeCurvature_eq_zero hw.1 hw.2 hk i j
  apply (F.values.turn (T.index x) x).injective
  obtain ⟨L, hL, -, hL'⟩ := F.exists_isParallel_proj
  have h2 := hL.adjoint.turn hk (w x 0)
  simp only [ContinuousLinearMap.coe_coe, hL'] at h2
  refine Eq.trans ?_ h2.symm
  rw [show F.turn (T.index x) x (w x 0) = F.values.turn (T.index x) x (w x) 0 from
    F.isParallel_values_proj.turn hk (w x)]
  ext m
  obtain rfl | hm := eq_or_ne m 0
  · simp
  · simp [hm, h1 m hm]

end Curvature

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] {κ : Matrix (Fin 4) (Fin 4) ℤ}

/-- **The index of the deformation operator** for the curvature of the sphere or of the projective
plane. -/
theorem index_valueSymbol_of_riemann (hκ : κ = 0 ∨ κ = kaehlerMatrix)
    (hT : ∀ k x, x ∈ T.source k → ∀ i j m l, T.riemann k i j x m l = symmetricCurvature κ i j m l)
    {F : MetricBundle T V} (hF : ∀ k x, x ∈ T.source k → ∃ J : V →L[ℝ] V,
      (∀ v, ‖J v‖ ≤ 2 * ‖v‖) ∧ ∀ i j, F.gaugeCurvature k i j x = (κ i j : ℝ) • J)
    (B : Lp (PiLp 2 fun _ : Fin 4 => V) 2 T.volume →L[ℝ]
      Lp (PiLp 2 fun _ : Fin 4 => V) 2 T.volume) :
    (F.forms.diracOperator (valueSymbol V) B).toLinearMap.index =
      -finrank ℝ F.parallelSections := by
  have h1 : F.forms.parallelSections = ⊥ := (Submodule.eq_bot_iff _).2 fun _ hw =>
    eq_zero_of_mem_parallelSections_forms hκ hT hF hw
  have h2 : finrank ℝ F.parallelSections = finrank ℝ F.values.parallelSections := by
    obtain ⟨L, hL, hL0, hL'⟩ := F.exists_isParallel_proj
    refine (hL.finrank_parallelSections (fun v => ?_) fun w hw x => ?_).symm
    · rw [hL', hL0]
      simp
    · rw [hL', hL0]
      exact (eq_single_of_mem_parallelSections_values hκ hT hF hw x).symm
  rw [F.isParallelSymbol_valueSymbol.index_eq_of_isNonneg isDiracSymbol_valueSymbol
    (isNonneg_valueSymbol hκ hT hF) (isNonneg_adjoint_valueSymbol hκ hT hF) B, h1, h2, finrank_bot]
  simp

end MetricBundle

/-- The Riemannian curvature of four-dimensional spheres and projective planes. -/
theorem ProjectiveCover.riemann_eq {𝕜 : Type*} [RCLike 𝕜] {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace 𝕜 W] [NormedSpace ℝ W] [IsScalarTower ℝ 𝕜 W] [FiniteDimensional ℝ W]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {B : ProjectiveBasis 𝕜 W 4} {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [BoundarylessManifold I M] (C : ProjectiveCover B I M) (hE : finrank ℝ E = 4)
    {κ : Matrix (Fin 4) (Fin 4) ℤ} (hκ : ∀ i j, im ⟪B.vec i, B.vec j⟫_𝕜 = κ i j)
    {k : C.Index} {x : M} (hk : x ∈ C.source k) (i j m l : Fin 4) :
    (C.toMetricFrame hE).riemann k i j x m l = symmetricCurvature κ i j m l := by
  have h1 (i j : Fin 4) : κ j i = -κ i j := by
    have h2 := hκ j i
    rw [← inner_conj_symm, conj_im, hκ] at h2
    exact_mod_cast h2.symm
  rw [C.riemann_toMetricFrame hk]
  simp only [inner_add_right, inner_sub_right, inner_smul_right, map_add, map_sub, mul_re, hκ,
    B.re_inner_vec, symmetricCurvature, h1 i j]
  simp [Matrix.one_apply, eq_comm (a := j) (b := i)]
  ring

end FurtherProofs.InstantonKnot
