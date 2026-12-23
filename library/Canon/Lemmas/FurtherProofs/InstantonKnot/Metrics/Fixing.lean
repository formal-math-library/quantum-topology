/-
The equation which fixes the gauge, for another Riemannian metric.
-/
import Canon.Lemmas.MeasureTheory.FieldMulL
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Forms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Divergence

/-!
# Gauge fixing for another metric

Let a Riemannian metric be changed on a compact set.  The terms which fix the gauge near a
connection for the two metrics differ by a bounded operator from the one-forms of class `L²_1` to
`L²`.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.exists_fixingPart`: the operator.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MeasureTheory Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The bracket of quaternions. -/
private def lieL : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  ContinuousLinearMap.mul ℝ ℍ[ℝ] - (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip

/-- One component of a one-form with imaginary values. -/
private def component (i : Fin 4) : ImaginaryForm 4 →L[ℝ] ℍ[ℝ] :=
  PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) i ∘L toForm.toContinuousLinearMap

/-- Functions as values of the equation. -/
private def scalarMap : ℍ[ℝ] →L[ℝ] ImaginaryForm 4 :=
  imaginaryPart ∘L (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.toContinuousLinearMap
    ∘L ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℍ[ℝ]) 0

private theorem toForm_scalarMap {q : ℍ[ℝ]} (hq : q.re = 0) :
    toForm (scalarMap q) = WithLp.toLp 2 (Fin.cons q 0) := by
  refine (toForm_imaginaryPart fun i => ?_).trans (PiLp.ext fun i => ?_)
  · refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hq
    · simp
  · refine Fin.cases ?_ (fun i => ?_) i <;> simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {A a : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {x : M}

/-- The products of the matrices of another metric, less those of the given one. -/
private def product (G : T.Stretch) (l m : Fin 4) (x : M) : ℝ :=
  ∑ i, G.toFun x i l * G.toFun x i m - (1 : Matrix (Fin 4) (Fin 4) ℝ) l m

omit [FiniteDimensional ℝ E] in
private theorem product_eq_zero {G : T.Stretch} (h : G.toFun x = 1) (l m : Fin 4) :
    product G l m x = 0 := by
  simp [product, h, Matrix.one_apply, eq_comm]

/-- The terms which fix the gauge for two metrics, at a point. -/
private theorem deformation_stretch_sub {G : T.Stretch}
    {R : Fin 4 → (PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) →L[ℝ] PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
    (h : ∀ i, (F.stretch G).forms.deriv i (G.components a) x =
      ∑ l, G.toFun x i l • G.componentMap ℍ[ℝ] x (F.forms.deriv l a x) + R i (a x)) :
    (F.stretch G).deformation (G.components A) (G.components a) x 0 - F.deformation A a x 0 =
      ∑ l, ∑ m, product G l m x • (F.forms.deriv l a x m + ⁅A x l, a x m⁆) +
        ∑ i, R i (a x) i := by
  have h1 (u : Fin 4 → Fin 4 → ℍ[ℝ]) : ∑ i, ∑ l, ∑ m, (G.toFun x i l * G.toFun x i m) • u l m =
      ∑ l, ∑ m, product G l m x • u l m + ∑ i, u i i := by
    have h2 : ∑ i, u i i = ∑ l, ∑ m, (1 : Matrix (Fin 4) (Fin 4) ℝ) l m • u l m := by
      simp [Matrix.one_apply]
    rw [h2, ← Finset.sum_add_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_smul, ← add_smul, product, sub_add_cancel]
  have h3 : (F.stretch G).divergence (G.components a) x =
      ∑ i, ∑ l, ∑ m, (G.toFun x i l * G.toFun x i m) • F.forms.deriv l a x m +
        ∑ i, R i (a x) i := by
    rw [MetricBundle.divergence, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h i, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [PiLp.smul_apply, G.componentMap_apply fun _ => F.forms.deriv l a x, G.components_apply,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ => smul_smul _ _ _
  have h4 : ∑ i, ⁅G.components A x i, G.components a x i⁆ =
      ∑ i, ∑ l, ∑ m, (G.toFun x i l * G.toFun x i m) • ⁅A x l, a x m⁆ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    show lieL (∑ l, G.toFun x i l • A x l) (∑ m, G.toFun x i m • a x m) = _
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
      smul_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by rw [mul_comm]; rfl
  rw [QuaternionBundle.deformation_apply_zero, QuaternionBundle.deformation_apply_zero, h3, h4,
    h1, h1]
  simp only [smul_add, Finset.sum_add_distrib, MetricBundle.divergence]
  abel

/-- The product of a bounded function and the image of a bounded field. -/
private theorem memLp_smul_map {X V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) {B : X → V} (hB : MemLp B ∞ μ) {φ : X → ℝ} (hφ : MemLp φ ∞ μ) :
    MemLp (fun x => φ x • L (B x)) ∞ μ :=
  (L.comp_memLp' hB).smul hφ

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The products are bounded. -/
private theorem memLp_product (G : T.Stretch) {K : Set M} (hK : IsCompact K)
    (h : ∀ x ∉ K, G.toFun x = 1) (l m : Fin 4) : MemLp (product G l m) ∞ T.volume := by
  obtain ⟨C, hC⟩ := G.exists_abs_le hK
  refine memLp_top_of_bound ((Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    (G.stronglyMeasurable_apply i l).mul (G.stronglyMeasurable_apply i m)).sub
      stronglyMeasurable_const).aestronglyMeasurable (4 * C ^ 2 + 1) (.of_forall fun x => ?_)
  have h1 : |(1 : Matrix (Fin 4) (Fin 4) ℝ) l m| ≤ 1 := by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  by_cases hx : x ∈ K
  · refine (abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => ?_).trans_eq (by simp : ∑ _i : Fin 4, C ^ 2 = _))) h1)
    rw [abs_mul, sq]
    exact mul_le_mul (hC x hx i l) (hC x hx i m) (abs_nonneg _)
      ((abs_nonneg _).trans (hC x hx i l))
  · rw [product_eq_zero (h x hx), norm_zero]
    positivity

/-- The bracket with a one-form, followed by the choice of a component. -/
private def bracketMap (l m : Fin 4) : (PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) →L[ℝ]
    ImaginaryForm 4 →L[ℝ] ℍ[ℝ] :=
  (ContinuousLinearMap.compL ℝ _ _ _).flip (component m) ∘L lieL ∘L
    PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) l

/-- One component of the value of a field of linear maps. -/
private def valueMap (i : Fin 4) :
    ((PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) →L[ℝ] PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) →L[ℝ]
      ImaginaryForm 4 →L[ℝ] ℍ[ℝ] :=
  ContinuousLinearMap.compL ℝ _ _ _ (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) i) ∘L
    (ContinuousLinearMap.compL ℝ _ _ _).flip toForm.toContinuousLinearMap

/-- The choice of two components. -/
private def gradientMap (l m : Fin 4) : (PiLp 2 fun _ : Fin 4 => ImaginaryForm 4) →L[ℝ] ℍ[ℝ] :=
  component m ∘L PiLp.proj 2 (fun _ : Fin 4 => ImaginaryForm 4) l

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **The terms which fix the gauge** for two metrics which are equal off a compact set. -/
theorem MetricFrame.Stretch.exists_fixingPart (G : T.Stretch) {K : Set M} (hK : IsCompact K)
    (h : ∀ x ∉ K, G.toFun x = 1) (hA : F.IsConnection A) :
    ∃ B : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume,
      ∀ (J : F.imaginaryForms.jets) (w : M → ImaginaryForm 4), F.imaginaryForms.IsJet J.1 w →
        ∀ᵐ x ∂T.volume, toForm (B J x) = F.theory.fixing G A (fun y => toForm (w y)) x -
          WithLp.toLp 2 (Fin.cons (F.divergence (fun y => toForm (w y)) x +
            ∑ k, ⁅A x k, toForm (w x) k⁆) 0) := by
  obtain ⟨R, hR, ⟨C, hC⟩, -, hd⟩ := F.exists_deriv_components (V := ℍ[ℝ]) hK h
  have hp := memLp_product G hK h
  have hA' : MemLp (K.indicator A) ∞ T.volume :=
    (memLp_indicator_iff_restrict hK.measurableSet).2 (hA.1.memLp_restrict ∞ hK)
  let Y (x : M) : (PiLp 2 fun _ : Fin 4 => ImaginaryForm 4) →L[ℝ] ℍ[ℝ] :=
    ∑ l, ∑ m, product G l m x • gradientMap l m
  let Z (x : M) : ImaginaryForm 4 →L[ℝ] ℍ[ℝ] :=
    ∑ l, ∑ m, product G l m x • bracketMap l m (K.indicator A x) + ∑ i, valueMap i (R i x)
  have hY : MemLp Y ∞ T.volume := memLp_finsetSum _ fun l _ => memLp_finsetSum _ fun m _ =>
    (ContinuousLinearMap.toSpanSingleton ℝ (gradientMap l m)).comp_memLp' (hp l m)
  have hZ : MemLp Z ∞ T.volume := by
    have h1 : MemLp (fun x => ∑ l, ∑ m, product G l m x • bracketMap l m (K.indicator A x)) ∞
        T.volume := memLp_finsetSum _ fun l _ => memLp_finsetSum _ fun m _ =>
      memLp_smul_map (bracketMap l m) hA' (hp l m)
    have h2 : MemLp (fun x => ∑ i, valueMap i (R i x)) ∞ T.volume := memLp_finsetSum _ fun i _ =>
      (valueMap i).comp_memLp' (memLp_top_of_bound (hR i).aestronglyMeasurable C
        (.of_forall fun x => hC x i))
    exact h1.add h2
  refine ⟨scalarMap.compLpL 2 T.volume ∘L (fieldMulL T.volume Y hY ∘L F.imaginaryForms.jetGradient +
    fieldMulL T.volume Z hZ ∘L F.imaginaryForms.jetValue), fun J w hJ => ?_⟩
  have hw := QuaternionBundle.isConnection_toForm hJ.isSmooth
  filter_upwards [scalarMap.coeFn_compLpL (μ := T.volume) (p := 2)
      (fieldMulL T.volume Y hY (F.imaginaryForms.jetGradient J) +
        fieldMulL T.volume Z hZ (F.imaginaryForms.jetValue J)),
    Lp.coeFn_add (fieldMulL T.volume Y hY (F.imaginaryForms.jetGradient J))
      (fieldMulL T.volume Z hZ (F.imaginaryForms.jetValue J)),
    coeFn_fieldMulL hY (F.imaginaryForms.jetGradient J),
    coeFn_fieldMulL hZ (F.imaginaryForms.jetValue J), hJ.fst_ae_eq, hJ.snd_ae_eq]
    with x h1 h2 h3 h4 h5 h6
  have e1 : F.imaginaryForms.jetValue J x = w x := h5
  have e2 : F.imaginaryForms.jetGradient J x = F.imaginaryForms.gradient w x := h6
  set a := fun y => toForm (w y) with ha
  have e3 : Y x (F.imaginaryForms.gradient w x) + Z x (w x) =
      (F.stretch G).deformation (G.components A) (G.components a) x 0 - F.deformation A a x 0 := by
    rw [deformation_stretch_sub fun i => hd x a (hw.1.isDiffAt x) i]
    have e4 (l m) : product G l m x • gradientMap l m (F.imaginaryForms.gradient w x) +
        product G l m x • bracketMap l m (K.indicator A x) (w x) =
          product G l m x • (F.forms.deriv l a x m + ⁅A x l, a x m⁆) := by
      by_cases hx : x ∈ K
      · have h7 : F.forms.deriv l a x = toForm (F.imaginaryForms.deriv l w x) :=
          QuaternionBundle.isParallel_toForm.deriv (hJ.isSmooth.isDiffAt x) l
        rw [← smul_add, indicator_of_mem hx, h7]
        rfl
      · rw [product_eq_zero (h x hx), zero_smul, zero_smul, zero_smul, add_zero]
    simp only [Y, Z, _root_.add_apply, _root_.sum_apply, _root_.smul_apply]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    refine congrArg₂ _ (Finset.sum_congr rfl fun l _ => ?_) rfl
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => e4 l m
  refine (congrArg toForm (h1.trans (congrArg _ (h2.trans ?_)))).trans ((toForm_scalarMap
    (q := (F.stretch G).deformation (G.components A) (G.components a) x 0 -
      F.deformation A a x 0) ?_).trans ?_)
  · rw [Pi.add_apply, h3, h4, e1, e2, e3]
  · rw [Quaternion.re_sub, QuaternionBundle.re_deformation_zero hw,
      QuaternionBundle.re_deformation_zero ((F.isConnection_components G).2 hw), sub_zero]
  · refine PiLp.ext fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · exact (sub_zero (0 : ℍ[ℝ])).symm

end FurtherProofs.InstantonKnot
