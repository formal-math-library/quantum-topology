/-
Flat connections over the product of a surface and a flat plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.ParallelVector
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.PlaneFactor

/-!
# Flat connections over the product of a surface and a plane

Over a four-manifold which is locally the product of a surface and a flat plane, a flat connection
has the dimension zero if it is regular.  The surface may have any curvature and any ends.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.HasPlaneFactor.injective_deformationOperator`: the
  theorem.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace IsExhaustion)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {κ : M → ℝ}

/-- The vectors of the plane are parallel. -/
theorem MetricFrame.HasPlaneFactor.isParallelVector (hT : T.HasPlaneFactor κ) {j : Fin 4}
    (hj : 2 ≤ j) : T.IsParallelVector j where
  turn hk i := hT.turn hk i hj
  connection hk i m := hT.connection hk i m hj

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The area form of the surface on the one-forms. -/
private def planeMap (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : (PiLp 2 fun _ : Fin 4 => V) →L[ℝ] PiLp 2 fun _ : Fin 4 => V :=
  LinearMap.toContinuousLinearMap
    { toFun a := WithLp.toLp 2 fun m => ∑ l, planeForm 0 1 m l • a l
      map_add' a b := by ext m; simp [Finset.sum_add_distrib]
      map_smul' c a := by ext m; simp [Finset.smul_sum, smul_comm c] }

namespace MetricFrame.HasPlaneFactor

variable (hT : T.HasPlaneFactor κ) {G : MetricBundle T V}
  (hG : ∀ i j x p, G.curvatureMap i j x p = 0)
include hT hG

/-- The curvature of the one-forms with values in a flat bundle, in a gauge. -/
private theorem forms_gaugeCurvature {k : T.Index} {x : M} (hk : x ∈ T.source k) (i j : Fin 4) :
    G.forms.gaugeCurvature k i j x = (κ x * planeForm 0 1 i j) • planeMap V := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h (p : V) : G.gaugeCurvature k i j x p = 0 := by
    obtain ⟨q, rfl⟩ := (G.turn k x).surjective p
    rw [← G.sum_turn_curvatureMap hk]
    simp [hG]
  refine ContinuousLinearMap.ext fun a => PiLp.ext fun m => ?_
  rw [G.forms_gaugeCurvature_apply hk, h, zero_add, hT.riemann hk]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_smul (κ x * planeForm 0 1 i j),
    ← Finset.smul_sum]
  rfl

/-- The curvature of the one-forms with values in a flat bundle. -/
private theorem exists_forms_curvatureMap (j i : Fin 4) (x : M) : ∃ c : ℝ, |c| ≤ 2 * |κ x| ∧
    (2 ≤ j → c = 0) ∧ ∀ p, G.forms.turn (T.index x) x (G.forms.curvatureMap j i x p) =
      c • planeMap V (G.forms.turn (T.index x) x p) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hk := T.mem_source_index x
  set R := T.turn (T.index x) x
  have hR (a b : Fin 4) : |R a b| ≤ 1 := T.abs_turn_le_one _ x a b
  refine ⟨κ x * (R 0 j * R 1 i - R 1 j * R 0 i), ?_, fun hj => ?_, fun p => ?_⟩
  · rw [abs_mul, mul_comm 2]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
    rw [abs_mul, abs_mul, ← one_add_one_eq_two]
    exact add_le_add (mul_le_one₀ (hR _ _) (abs_nonneg _) (hR _ _))
      (mul_le_one₀ (hR _ _) (abs_nonneg _) (hR _ _))
  · have h (a : Fin 4) (ha : a < 2) : R a j = 0 :=
      (hT.turn hk a hj).trans (Matrix.one_apply_ne (ha.trans_le hj).ne)
    rw [h 0 (by decide), h 1 (by decide)]
    simp
  · simp only [MetricBundle.curvatureMap, hT.forms_gaugeCurvature hG hk]
    simp [Fin.sum_univ_four, planeForm, Matrix.single_apply, smul_smul]
    module

omit hG in
/-- The curvature of the one-forms with imaginary values. -/
private theorem imaginaryForms_curvatureMap {G : QuaternionBundle T}
    (hG : ∀ i j x p, G.curvatureMap i j x p = 0) (j i : Fin 4) (x : M) :
    ‖G.imaginaryForms.curvatureMap j i x‖ ≤ 2 * |κ x| * ‖planeMap ℍ[ℝ]‖ ∧
      (2 ≤ j → ∀ p, G.imaginaryForms.curvatureMap j i x p = 0) := by
  obtain ⟨c, hc, hj, h⟩ := hT.exists_forms_curvatureMap hG j i x
  have h0 (p : ImaginaryForm 4) : ‖(toForm (n := 4)).toLinearMap p‖ = ‖p‖ := toForm.norm_map p
  have h1 (p : ImaginaryForm 4) : ‖G.imaginaryForms.curvatureMap j i x p‖ =
      ‖c • planeMap ℍ[ℝ] (G.forms.turn (T.index x) x ((toForm (n := 4)).toLinearMap p))‖ := by
    rw [← h, LinearIsometryEquiv.norm_map,
      (QuaternionBundle.isParallel_toForm (F := G)).curvatureMap, h0]
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_, fun h2 p => ?_⟩
  · rw [h1, norm_smul, mul_assoc]
    refine mul_le_mul hc ((ContinuousLinearMap.le_opNorm _ _).trans_eq ?_) (norm_nonneg _)
      (by positivity)
    rw [LinearIsometryEquiv.norm_map, h0]
  · rw [← norm_eq_zero, h1, hj h2, zero_smul, norm_zero]

end MetricFrame.HasPlaneFactor

variable [MeasurableSpace E] [BorelSpace E] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {F : QuaternionBundle T} {A : M → FormSpace} (hA : F.IsConnection A)
  (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The deformation operator at smooth forms. -/
private theorem coeFn_deformationOperator {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4}
    (hJ : F.imaginaryForms.IsJet J.1 w) : F.deformationOperator hA hb J =ᵐ[T.volume]
      fun x => ∑ i, imaginarySymbol i ((F.recentre hA.1).imaginaryForms.deriv i w x) := by
  filter_upwards [F.toForm_deformationOperator hA hb hJ] with x hx
  refine toForm.injective (hx.trans ?_)
  rw [← QuaternionBundle.sum_valueSymbol_recentre hA.1, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toForm_imaginarySymbol]
  exact congrArg _ (QuaternionBundle.isParallel_toForm.deriv
    (F := (F.recentre hA.1).imaginaryForms) (hJ.isSmooth.isDiffAt x) i)

/-- Forms of class `L²_1` are weak solutions for the new reference connection. -/
private theorem isWeakSolution_jetValue (J : F.imaginaryForms.jets) :
    (F.recentre hA.1).imaginaryValues.IsWeakSolution imaginarySymbol
      (F.imaginaryForms.jetValue J) (F.deformationOperator hA hb J) := fun ψ hψ hc => by
  set F' := F.recentre hA.1
  set γ := fun i => -ContinuousLinearMap.adjoint (imaginarySymbol i)
  obtain ⟨K, hK⟩ := hψ.exists_isJet hc
  have h1 (f : Lp (ImaginaryForm 4) 2 T.volume) {h : M → ImaginaryForm 4} (hf : f =ᵐ[T.volume] h) :
      ⟪f, F'.imaginaryValues.jetValue K⟫ = ∫ x, ⟪h x, ψ x⟫ ∂T.volume := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf, hK.fst_ae_eq] with x h2 h3
    rw [h2]
    exact congrArg _ h3
  have h2 (f : Lp (ImaginaryForm 4) 2 T.volume) {h : M → ImaginaryForm 4} (hf : f =ᵐ[T.volume] h) :
      ⟪f, F'.imaginaryValues.diracOperator γ 0 K⟫ =
        -∫ x, ∑ i, ⟪imaginarySymbol i (h x), F'.imaginaryValues.deriv i ψ x⟫ ∂T.volume := by
    rw [L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hf, hK.coeFn_diracOperator γ] with x h2 h3
    rw [h2, h3, inner_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [neg_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
  rw [← h1 _ (ae_eq_refl _), ← h2 _ (ae_eq_refl _)]
  refine MetricBundle.jets_induction (isClosed_eq
    ((F.deformationOperator hA hb).continuous.inner continuous_const)
      (F.imaginaryForms.jetValue.continuous.inner continuous_const)) (fun J w _ hJ => ?_) J
  rw [h1 _ (coeFn_deformationOperator hA hb hJ), h2 (F.imaginaryForms.jetValue J) hJ.fst_ae_eq]
  exact QuaternionBundle.isParallelSymbol_imaginarySymbol.isWeakSolution (F := F'.imaginaryForms)
    hJ.isSmooth ψ hψ hc

/-- **Regular flat connections** over the product of a surface and a flat plane have the dimension
zero. -/
theorem MetricFrame.HasPlaneFactor.injective_deformationOperator (hT : T.HasPlaneFactor κ)
    {τ : M → ℝ} (hτ : IsExhaustion T.frame τ) {N : ℝ} (hκ : ∀ x, |κ x| ≤ N)
    (h0 : ∀ i j x, F.curvature A i j x = 0)
    (hs : Function.Surjective (F.deformationOperator hA hb)) :
    Function.Injective (F.deformationOperator hA hb) := by
  set F' := F.recentre hA.1
  set D := F.deformationOperator hA hb
  have h := QuaternionBundle.isParallelSymbol_imaginarySymbol (F := F')
  have hγ := isDiracSymbol_imaginarySymbol
  have hG (i j x p) : F'.curvatureMap i j x p = 0 := by
    rw [QuaternionBundle.curvatureMap_recentre, h0, Ring.lie_def, zero_mul, mul_zero, sub_zero]
  have hN : F'.imaginaryForms.IsCurvatureBound (2 * |N| * ‖planeMap ℍ[ℝ]‖) :=
    MetricBundle.isCurvatureBound_of_curvatureMap (by positivity) fun x i j =>
      (hT.imaginaryForms_curvatureMap hG i j x).1.trans (by
        gcongr 2 * ?_ * _
        exact (hκ x).trans (le_abs_self N))
  refine (injective_iff_map_eq_zero D).2 fun J hJ => ?_
  have hw := (isWeakSolution_jetValue hA hb J).congr (ae_eq_refl _)
    (h' := 0) (by rw [show F.deformationOperator hA hb J = 0 from hJ]; exact Lp.coeFn_zero _ _ _)
  obtain ⟨K, hK, hK0⟩ := hw.exists_jet h hγ hτ hN (Lp.memLp _) MemLp.zero
  set q := (imaginarySymbol 2).compLpL 2 T.volume (F'.imaginaryForms.jetValue K)
  have h2 (L : F.imaginaryForms.jets) : ⟪q, D L⟫ = 0 := by
    refine MetricBundle.jets_induction (isClosed_eq (continuous_const.inner D.continuous)
      continuous_const) (fun L w hc hL => ?_) L
    obtain ⟨L', hL'⟩ := MetricBundle.IsSmooth.exists_isJet (F := F'.imaginaryForms) hL.isSmooth hc
    refine Eq.trans (congrArg (⟪q, ·⟫) (Lp.ext ?_)) (h.inner_diracOperator_eq_zero hγ
      (hT.isParallelVector le_rfl) (fun i x => (hT.imaginaryForms_curvatureMap hG 2 i x).2 le_rfl)
      (hK0.trans rfl) L')
    exact (coeFn_deformationOperator hA hb hL).trans (hL'.coeFn_diracOperator _).symm
  obtain ⟨L, hL⟩ := hs q
  have h3 : q = 0 := inner_self_eq_zero (𝕜 := ℝ).1 ((congrArg (⟪q, ·⟫) hL.symm).trans (h2 L))
  refine F.imaginaryForms.injective_jetValue ((Lp.ext ?_).trans (map_zero _).symm)
  rw [← (hK.trans (Lp.toLp_coeFn _ _) :)]
  filter_upwards [(imaginarySymbol 2).coeFn_compLpL (F'.imaginaryForms.jetValue K),
    Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x h4 h5
  rw [h5, Pi.zero_apply, ← norm_eq_zero, ← hγ.norm_map 2, ← h4]
  exact (congrArg (fun f : Lp (ImaginaryForm 4) 2 T.volume => ‖f x‖) h3).trans
    ((congrArg norm h5).trans norm_zero)

end FurtherProofs.InstantonKnot
