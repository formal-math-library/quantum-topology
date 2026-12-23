/-
Regular solutions over four-manifolds with a parallel vector are flat.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SlowLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.SliceMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.RecentreCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.ParallelVector
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.SmoothJet
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Bianchi

/-!
# Regular solutions over four-manifolds with a parallel vector

Let a vector of the frame of a four-manifold be parallel.  The contraction of the curvature of an
anti-self-dual connection with this vector solves the linearised equation: it is the velocity of the
connection under translations, up to a change of the gauge.  So the connection is flat if the
linearised equation has no solutions.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.IsParallelVector.curvature_eq_zero`: the theorem.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace IsExhaustion)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The derivative of an anti-self-dual closed form, contracted with a vector. -/
private theorem sum_deformationSymbol_eq_zero {D : Fin 4 → Fin 4 → Fin 4 → ℍ[ℝ]}
    (hs : ∀ k i j, D k i j = -D k j i) (ha : ∀ k i, PropertyP.selfDual (D k) i = 0)
    (hb : ∀ i j l, D i j l + D j l i + D l i j = 0) :
    ∑ k, PropertyP.deformationSymbol k (WithLp.toLp 2 (D k 2)) = 0 := by
  have h1 (j l : Fin 4) : D j 2 l - D l 2 j = D 2 j l := by
    rw [hs l, sub_neg_eq_add, eq_comm, hs 2, ← sub_eq_zero]
    linear_combination (norm := abel) -hb j 2 l
  ext i : 1
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · have h2 : D 2 2 2 = 0 := by simpa using (h1 2 2).symm
    have h3 : D 0 2 0 = D 0 3 1 := by
      rw [hs 0 2]
      exact neg_eq_of_add_eq_zero_right (ha 0 1)
    have h4 : D 1 2 1 = D 1 0 3 := by
      rw [hs 1 2]
      exact neg_eq_of_add_eq_zero_left (ha 1 2)
    have h5 : D 3 2 3 = D 3 1 0 := by
      rw [hs 3 1]
      exact eq_neg_of_add_eq_zero_right (ha 3 0)
    simp only [PropertyP.deformationSymbol_apply_zero, Fin.sum_univ_four, h2, h3, h4, h5]
    linear_combination (norm := (simp; abel)) hb 0 3 1
  · rw [PiLp.zero_apply, ← ha 2 i]
    simp only [PropertyP.deformationSymbol_apply_succ, PropertyP.selfDual,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      h1]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} [FiniteDimensional ℝ E] [BoundarylessManifold I M]
  {F : QuaternionBundle T} {A : M → FormSpace}

/-- The self-dual part of a two-form, from the symbol of the deformation operator. -/
private theorem sum_valueSymbol_apply {a : PiLp 2 fun _ : Fin 4 => FormSpace}
    (hs : ∀ i j, a i j = -a j i) (i : Fin 3) :
    symbolMap (valueSymbol ℍ[ℝ]) a i.succ = (2 : ℝ) • PropertyP.selfDual (fun j k => a j k) i := by
  simp only [symbolMap_apply, valueSymbol_quaternion, WithLp.ofLp_sum, Finset.sum_apply,
    PropertyP.deformationSymbol_apply_succ, PropertyP.selfDual, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hs i.succ 0, hs (i + 2).succ]
  module

private theorem symbolMap_apply_zero {a : PiLp 2 fun _ : Fin 4 => FormSpace}
    (hs : ∀ i j, a i j = -a j i) : symbolMap (valueSymbol ℍ[ℝ]) a 0 = 0 := by
  simp only [symbolMap_apply, valueSymbol_quaternion, WithLp.ofLp_sum, Finset.sum_apply,
    PropertyP.deformationSymbol_apply_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h := hs i i
  rwa [eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at h

omit [BoundarylessManifold I M] in
/-- The diagonal terms of the curvature. -/
private theorem QuaternionBundle.curvature_self (F : QuaternionBundle T) (i : Fin 4) (x : M) :
    F.curvature A i i x = 0 := by
  have h := F.curvature_swap A i i x
  rwa [eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at h

/-- Translations along a parallel vector solve the linearised equation. -/
private theorem deformation_curvature (hT : T.IsParallelVector 2) (hA : F.IsConnection A)
    (h0 : ∀ i x, F.selfDualCurvature A i x = 0) (x : M) :
    F.deformation A (fun y => F.curvatureForm A y 2) x = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set F' := F.recentre hA.1 with hF'
  have hW : F'.curvatureForm 0 = F.curvatureForm A := by
    funext y
    have h := QuaternionBundle.curvature_recentre hA 0
    rw [add_zero] at h
    exact PiLp.ext fun i => PiLp.ext fun j => congrFun (congrFun (congrFun h i) j) y
  have hd : F'.forms.forms.IsDiffAt (F.curvatureForm A) x := by
    rw [← hW]
    exact (QuaternionBundle.isSmooth_curvatureForm MetricBundle.isSmooth_zero).isDiffAt x
  let D (k i j : Fin 4) : ℍ[ℝ] := F'.forms.forms.deriv k (F.curvatureForm A) x i j
  have hs (k i j : Fin 4) : D k i j = -D k j i := by
    have h1 := F'.isParallel_swapForm.deriv hd k
    have h2 : (fun y => swapForm (F.curvatureForm A y)) = fun y => -F.curvatureForm A y :=
      funext fun y => PiLp.ext fun i => PiLp.ext fun j => F.curvature_swap A j i y
    rw [h2, MetricBundle.deriv_neg hd] at h1
    exact neg_eq_iff_eq_neg.1 (congrArg (fun a : PiLp 2 fun _ : Fin 4 => FormSpace => a i j) h1)
  have ha (k : Fin 4) (i : Fin 3) : PropertyP.selfDual (D k) i = 0 := by
    have h1 := (isParallelSymbol_iff.1 F'.isParallelSymbol_valueSymbol).deriv hd k
    have h2 : (fun y => symbolMap (valueSymbol ℍ[ℝ]) (F.curvatureForm A y)) =
        fun y => (0 : ℝ) • symbolMap (valueSymbol ℍ[ℝ]) (F.curvatureForm A y) := by
      funext y
      rw [zero_smul]
      exact PiLp.ext (Fin.cases (symbolMap_apply_zero fun i j => F.curvature_swap A i j y) fun i =>
        (sum_valueSymbol_apply (fun i j => F.curvature_swap A i j y) i).trans
          ((congrArg ((2 : ℝ) • ·) (h0 i y)).trans (smul_zero _)))
    have h3 := MetricBundle.deriv_const_smul (i := k) ((isParallelSymbol_iff.1
      F'.isParallelSymbol_valueSymbol).isDiffAt hd) 0
    rw [zero_smul] at h3
    have h4 := (congrArg (fun f => F'.values.deriv k f x) h2).trans h3
    exact (smul_eq_zero.1 ((sum_valueSymbol_apply (hs k) i).symm.trans
      (congrArg (fun a : FormSpace => a i.succ) (h1.symm.trans h4)))).resolve_left two_ne_zero
  rw [← QuaternionBundle.sum_valueSymbol_recentre hA.1]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (sum_deformationSymbol_eq_zero hs ha
    fun i j l => ?_)
  · rw [valueSymbol_quaternion]
    exact congrArg _ ((hT.isParallel_proj F'.forms).deriv hd k)
  · have h := F'.deriv_curvatureForm_add i j l x
    rwa [hW] at h

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M]

/-- **Regular solutions are flat** if a vector of the frame is parallel. -/
theorem MetricFrame.IsParallelVector.curvature_eq_zero (hT : T.IsParallelVector 2) {τ : M → ℝ}
    (hτ : IsExhaustion T.frame τ) {N : ℝ} (hN : F.imaginaryForms.IsCurvatureBound N)
    (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
    (h0 : ∀ i x, F.selfDualCurvature A i x = 0) (hE : Integrable (F.energyDensity A) T.volume)
    (hD : Function.Injective (F.deformationOperator hA hb)) (i j : Fin 4) (x : M) :
    F.curvature A i j x = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨a, ha⟩ : ∃ a : M → FormSpace, a = fun y => F.curvatureForm A y 2 := ⟨_, rfl⟩
  have h1 : F.IsConnection a := by
    rw [ha]
    refine ⟨?_, fun x j => ?_⟩
    · have h := (hT.isParallel_proj F.forms).isSmooth (QuaternionBundle.isSmooth_curvatureForm hA.1)
      exact h
    · have h := QuaternionBundle.re_curvature hA.2 (hA.1.isDiffAt x) 2 j
      exact h
  obtain ⟨w, hw⟩ : ∃ w : M → ImaginaryForm 4, w = fun y => imaginaryPart (a y) := ⟨_, rfl⟩
  have hwa (x : M) : toForm (w x) = a x := by
    rw [hw]
    exact toForm_imaginaryPart (h1.2 x)
  have h2 : F.imaginaryForms.IsSmooth w := hw ▸ h1.isSmooth_imaginaryPart
  have h3 : MemLp w 2 T.volume := by
    refine (memLp_two_iff_integrable_sq_norm h2.stronglyMeasurable.aestronglyMeasurable).2
      (hE.mono' (h2.stronglyMeasurable.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_))
    have h' (i j : Fin 4) : ‖F.curvature A i j x‖ = ‖F.curvature A j i x‖ := by
      rw [F.curvature_swap, norm_neg]
    have h4 : ‖w x‖ ^ 2 = ∑ l, ‖F.curvature A 2 l x‖ ^ 2 := by
      rw [← toForm.norm_map, hwa, PiLp.norm_sq_eq_of_L2, ha]
      rfl
    rw [norm_pow, norm_norm, h4, QuaternionBundle.energyDensity, Fin.sum_univ_four,
      Fin.sum_univ_three, F.curvature_self, h' 2 0, h' 2 1]
    have h5 (a b c d e f : ℝ) : a ^ 2 + b ^ 2 + ‖(0 : ℍ[ℝ])‖ ^ 2 + c ^ 2 ≤
        d ^ 2 + c ^ 2 + (a ^ 2 + e ^ 2) + (f ^ 2 + b ^ 2) := by
      rw [norm_zero]
      nlinarith [sq_nonneg d, sq_nonneg e, sq_nonneg f]
    exact h5 _ _ _ _ _ _
  obtain ⟨K, hK⟩ := hb
  have h4 : MemLp (fun x => ∑ i, imaginarySymbol i (F.imaginaryForms.deriv i w x)) 2 T.volume := by
    have h := (isParallelSymbol_iff.1 F.isParallelSymbol_imaginarySymbol).isSmooth
      (MetricBundle.isSmooth_gradient h2)
    simp only [ContinuousLinearMap.coe_coe, symbolMap_apply] at h
    refine h3.of_le_mul (c := 32 * K) h.stronglyMeasurable.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have h5 := F.deformation_eq A a x
    rw [ha, deformation_curvature hT hA h0 x, ← ha, eq_comm, ← eq_neg_iff_add_eq_zero] at h5
    have h6 : toForm (∑ i, imaginarySymbol i (F.imaginaryForms.deriv i w x)) =
        ∑ i, valueSymbol ℍ[ℝ] i (F.forms.deriv i a x) := by
      rw [map_sum, ← funext hwa]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [toForm_imaginarySymbol]
      exact congrArg _ (QuaternionBundle.isParallel_toForm.deriv (h2.isDiffAt x) i).symm
    rw [← toForm.norm_map, h6, h5, norm_neg, ← toForm.norm_map (w x), hwa, mul_assoc]
    exact (PropertyP.norm_formBracket_le _ _).trans (by gcongr; exact hK x)
  obtain ⟨J, hJ, -⟩ := QuaternionBundle.isParallelSymbol_imaginarySymbol.exists_isJet_norm_le
    isDiracSymbol_imaginarySymbol hτ hN h2 h3.coeFn_toLp h4.coeFn_toLp
  have h5 : J = 0 := hD (by
    rw [map_zero]
    refine Lp.ext ?_
    filter_upwards [F.toForm_deformationOperator hA ⟨K, hK⟩ hJ, Lp.coeFn_zero (ImaginaryForm 4) 2
      T.volume] with x h5 h6
    refine toForm.injective (h5.trans ?_)
    rw [funext hwa, ha, deformation_curvature hT hA h0, h6, Pi.zero_apply, map_zero])
  have h6 (x : M) : w x = 0 := by
    refine MetricBundle.eqOn_of_ae_eq isOpen_univ (g := 0) (fun x _ => h2.isSmoothAt x)
      (fun x _ => MetricBundle.isSmooth_zero.isSmoothAt x) ?_ (mem_univ x)
    have h := hJ.fst_ae_eq
    rw [h5] at h
    filter_upwards [h, Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x h6 h7 _
    exact h6.symm.trans h7
  have h7 (j : Fin 4) (x : M) : F.curvature A 2 j x = 0 := by
    have h8 := hwa x
    rw [h6, map_zero, ha] at h8
    exact (congrArg (fun b : FormSpace => b j) h8).symm
  have h8 (j : Fin 4) : F.curvature A j 2 x = 0 := by rw [F.curvature_swap, h7, neg_zero]
  have h9 {i j : Fin 4} (h : F.curvature A i j x = 0) : F.curvature A j i x = 0 := by
    rw [F.curvature_swap, h, neg_zero]
  have h01 : F.curvature A 0 1 x = 0 := (eq_neg_of_add_eq_zero_left (h0 0 x)).trans (by simp [h7])
  have h31 : F.curvature A 3 1 x = 0 := (eq_neg_of_add_eq_zero_right (h0 1 x)).trans (by simp [h8])
  have h03 : F.curvature A 0 3 x = 0 := (eq_neg_of_add_eq_zero_left (h0 2 x)).trans (by simp [h8])
  have h (i : Fin 4) : F.curvature A i i x = 0 := F.curvature_self i x
  fin_cases i <;> fin_cases j
  exacts [h 0, h01, h8 0, h03, h9 h01, h 1, h8 1, h9 h31, h7 0 x, h7 1 x, h 2, h7 3 x, h9 h03, h31,
    h8 3, h 3]

end FurtherProofs.InstantonKnot
