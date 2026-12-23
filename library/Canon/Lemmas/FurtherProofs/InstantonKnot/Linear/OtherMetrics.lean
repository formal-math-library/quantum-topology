/-
The linearised equation of anti-self-duality for another Riemannian metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.SliceMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.LowerTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Stretch
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Forms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Perturbation

/-!
# The linearised equation for another metric

Let the Riemannian metric of a four-manifold be changed on a compact set.  The linearised equation
of anti-self-duality with gauge fixing for the new metric is an operator on the same one-forms.  If
the change is by positive matrices, it is a Fredholm operator whenever that for the old metric is
one, and the index is the same.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.isFredholm_index_eq_of_posDef`: the index.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle (gradientMap gradientMap_apply)

section Fields

variable {X U V W : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup U]
  [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- Compositions of bounded fields of linear maps. -/
private theorem memLp_comp {f : X → V →L[ℝ] W} {g : X → U →L[ℝ] V} (hf : MemLp f ∞ μ)
    (hg : MemLp g ∞ μ) : MemLp (fun x => f x ∘L g x) ∞ μ :=
  hf.of_bilin (fun a b => a ∘L b) 1 hg
    (isBoundedBilinearMap_comp.continuous.comp_aestronglyMeasurable (hf.1.prodMk hg.1))
    (ae_of_all _ fun x => by simpa using (f x).opNNNorm_comp_le (g x))

omit [NormedSpace ℝ V] in
private theorem memLp_add_sub {f g k : X → V} (hf : MemLp f ∞ μ) (hg : MemLp g ∞ μ)
    (hk : MemLp k ∞ μ) : MemLp (fun x => f x + g x - k x) ∞ μ := (hf.add hg).sub hk

private theorem coeFn_sum (u v b z : U →L[ℝ] Lp V 2 μ) (J : U) :
    ∀ᵐ x ∂μ, (u + (v + b) + z) J x = u J x + (v J x + b J x) + z J x := by
  filter_upwards [Lp.coeFn_add (u J + (v J + b J)) (z J), Lp.coeFn_add (u J) (v J + b J),
    Lp.coeFn_add (v J) (b J)] with x h1 h2 h3
  exact h1.trans (by rw [Pi.add_apply, h2, Pi.add_apply, h3, Pi.add_apply])

end Fields

/-- The one-form whose components are combinations of those of the given one. -/
private def changeForm (m : Matrix (Fin 4) (Fin 4) ℝ) : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4 :=
  imaginaryPart ∘L gradientMap m (.id ℝ ℍ[ℝ]) ∘L toForm.toContinuousLinearMap

private theorem toForm_changeForm (m : Matrix (Fin 4) (Fin 4) ℝ) (a : ImaginaryForm 4)
    (i : Fin 4) : toForm (changeForm m a) i = ∑ j, m i j • toForm a j := by
  have h (i : Fin 4) : gradientMap m (.id ℝ ℍ[ℝ]) (toForm a) i = ∑ j, m i j • toForm a j :=
    gradientMap_apply ..
  have h' (i : Fin 4) : (∑ j, m i j • toForm a j).re = 0 :=
    imaginary.sum_mem fun j _ => imaginary.smul_mem _ (re_toForm a j)
  exact (congrArg (fun b : FormSpace => b i) (toForm_imaginaryPart fun k =>
    (congrArg (fun q : ℍ[ℝ] => q.re) (h k)).trans (h' k))).trans (h i)

private theorem continuous_changeForm : Continuous changeForm := by
  refine continuous_clm_apply.2 fun a => imaginaryPart.continuous.comp ?_
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).toHomeomorph.comp_continuous_iff.1
    (continuous_pi fun i => ?_)
  refine (continuous_finsetSum Finset.univ fun j _ =>
    (continuous_apply_apply i j).smul (continuous_const (y := toForm a j))).congr fun m => ?_
  exact (gradientMap_apply m (.id ℝ ℍ[ℝ]) (toForm a) i).symm

private theorem changeForm_one : changeForm 1 = .id ℝ _ :=
  ContinuousLinearMap.ext fun a => toForm.injective (PiLp.ext fun i => by
    rw [toForm_changeForm]
    simp [Matrix.one_apply])

/-- The symbol of the equation for another metric. -/
private def metricSymbol (m : Matrix (Fin 4) (Fin 4) ℝ) :
    (PiLp 2 fun _ : Fin 4 => ImaginaryForm 4) →L[ℝ] ImaginaryForm 4 :=
  symbolMap imaginarySymbol ∘L gradientMap m (changeForm m)

private theorem metricSymbol_one : metricSymbol 1 = symbolMap imaginarySymbol := by
  refine ContinuousLinearMap.ext fun b =>
    congrArg (symbolMap imaginarySymbol) (PiLp.ext fun i => ?_)
  refine (gradientMap_apply 1 (changeForm 1) b i).trans ?_
  rw [changeForm_one]
  simp [Matrix.one_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {G : T.Stretch} {K : Set M}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [SigmaCompactSpace M] [T2Space M] in
private theorem stronglyMeasurable_changeForm (G : T.Stretch) :
    StronglyMeasurable fun x => changeForm (G.toFun x) :=
  continuous_changeForm.comp_stronglyMeasurable (measurable_pi_lambda _ fun i =>
    measurable_pi_lambda _ fun j => (G.stronglyMeasurable_apply i j).measurable).stronglyMeasurable

/-- **One-forms with imaginary values for another metric.** -/
private theorem isChange_stretch (F : QuaternionBundle T) (hK : IsCompact K)
    (h : ∀ x ∉ K, G.toFun x = 1) : MetricBundle.IsChange F.imaginaryForms
      (F.stretch G).imaginaryForms (fun x => changeForm (G.toFun x))
        (fun x => changeForm (G.inv.toFun x))
          (fun x => gradientMap (G.toFun x) (changeForm (G.toFun x))) K := by
  have h1 {T : MetricFrame I M 4} (G : T.Stretch) : (fun x => changeForm (G.toFun x)) =
      (G.componentMapIn imaginary : M → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4) := by
    refine funext fun x => ContinuousLinearMap.ext fun a =>
      toForm.injective (PiLp.ext fun i => (toForm_changeForm _ _ i).trans ?_)
    exact congrArg (fun b : FormSpace => b i) (G.coe_componentMapIn_apply (fun _ => a) x).symm
  obtain ⟨⟨C, hC⟩, C', hC'⟩ :=
    MetricBundle.exists_isJetField_componentsIn F.isInvariant_imaginary hK h
  obtain ⟨R, -, -, hR, hd⟩ :=
    MetricBundle.exists_deriv_componentsIn F.isInvariant_imaginary hK h
  rw [← h1] at hC hC'
  refine MetricBundle.isChange_gradientMap hK h (fun _ hu => hC.isSmooth hu)
    (fun _ hu => hC'.isSmooth hu) (fun x a => ?_) (fun x a => ?_) ?_
    (fun x _ => (hC.norm_le x).trans (le_max_left _ _))
    (fun x _ => (hC'.norm_le x).trans (le_max_right _ _))
    fun x hx => ⟨fun a => ?_, fun u hu i => ?_⟩
  · refine toForm.injective (PiLp.ext fun i => ?_)
    simp only [toForm_changeForm]
    exact congrArg (fun b : FormSpace => b i) (congrFun (G.components_inv fun _ => toForm a) x)
  · refine toForm.injective (PiLp.ext fun i => ?_)
    simp only [toForm_changeForm]
    exact congrArg (fun b : FormSpace => b i)
      (congrFun (G.components_components_inv fun _ => toForm a) x)
  · exact stronglyMeasurable_changeForm G
  · rw [h x hx, changeForm_one]
    rfl
  · have h2 := hd x u (hu.isDiffAt x) i
    rw [← h1, hR x hx, h x hx] at h2
    refine h2.trans ((add_zero _).trans ?_)
    simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    rfl

/-- The symbol of the equation for another metric is bounded. -/
private theorem memLp_metricSymbol (F : QuaternionBundle T) (hK : IsCompact K)
    (h : ∀ x ∉ K, G.toFun x = 1) : MemLp (fun x => metricSymbol (G.toFun x)) ∞ T.volume := by
  have h1 := isChange_stretch F hK h
  obtain ⟨C, hC⟩ := h1.exists_norm_le
  have h2 := (ContinuousLinearMap.compL ℝ _ _ _
    (symbolMap imaginarySymbol)).continuous.comp_stronglyMeasurable h1.stronglyMeasurable
  exact memLp_top_of_bound (E := (PiLp 2 fun _ : Fin 4 => ImaginaryForm 4) →L[ℝ] ImaginaryForm 4)
    h2.aestronglyMeasurable (‖symbolMap imaginarySymbol‖ * C) (ae_of_all _ fun x =>
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact hC x))

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- The bracket with a bounded form. -/
private theorem memLp_bracket {A : M → FormSpace} (hA : StronglyMeasurable A)
    (hb : ∃ C, ∀ x, ‖A x‖ ≤ C) :
    MemLp (fun x => imaginaryBracket (imaginaryPart (A x))) ∞ T.volume := by
  obtain ⟨C, hC⟩ := hb
  exact (imaginaryBracket ∘L imaginaryPart).comp_memLp'
    (memLp_top_of_bound hA.aestronglyMeasurable C (ae_of_all _ hC))

/-- The linearised equation for another metric at a point. -/
private theorem exists_deformation_stretch (hK : IsCompact K) (h : ∀ x ∉ K, G.toFun x = 1)
    {A : M → FormSpace} (hA : F.IsConnection A) (hb : ∃ C, ∀ x, ‖A x‖ ≤ C) :
    ∃ β : M → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4, MemLp β ∞ T.volume ∧ (∀ x ∉ K, β x = 0) ∧
      ∀ w x, F.imaginaryForms.IsSmooth w →
        (F.stretch G).deformation (G.components A) (G.components fun y => toForm (w y)) x =
          toForm (metricSymbol (G.toFun x) (F.imaginaryForms.gradient w x) +
            imaginaryBracket (imaginaryPart (A x)) (w x) + β x (w x)) := by
  have h0 := isChange_stretch F hK h
  obtain ⟨Q, hQ, ⟨C, hC⟩, hQ0, hd⟩ := h0.exists_gradient_eq
  obtain ⟨C', hC'⟩ := h0.exists_isJetField
  have hA' := (F.isConnection_components G).2 hA
  have hc (w : M → ImaginaryForm 4) : (G.components fun y => toForm (w y)) =
      fun y => toForm (changeForm (G.toFun y) (w y)) :=
    funext fun y => PiLp.ext fun i => (toForm_changeForm _ _ i).symm
  refine ⟨fun x => symbolMap imaginarySymbol ∘L Q x +
    imaginaryBracket (imaginaryPart (G.components A x)) ∘L changeForm (G.toFun x) -
      imaginaryBracket (imaginaryPart (A x)), ?_, fun x hx => ?_, fun w x hw => ?_⟩
  · have h1 := memLp_top_of_bound (E := ImaginaryForm 4 →L[ℝ] PiLp 2 fun _ : Fin 4 =>
      ImaginaryForm 4) (μ := T.volume) hQ.aestronglyMeasurable C (ae_of_all _ hC)
    have h2 : MemLp (fun _ : M => symbolMap imaginarySymbol) ∞ T.volume :=
      memLp_top_const (symbolMap imaginarySymbol)
    have h3 : MemLp (fun x => changeForm (G.toFun x)) ∞ T.volume := memLp_top_of_bound
      (stronglyMeasurable_changeForm G).aestronglyMeasurable C' (ae_of_all _ hC'.norm_le)
    have h4 : ∃ C, ∀ x, ‖G.components A x‖ ≤ C := by
      obtain ⟨B, hB⟩ := hb
      obtain ⟨D, hD⟩ := G.exists_enorm_components_le ℍ[ℝ] hK h
      refine ⟨D * B, fun x => ?_⟩
      have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top enorm_ne_top) (hD A x)
      rw [ENNReal.toReal_mul, toReal_enorm, toReal_enorm, ENNReal.coe_toReal] at h4
      exact h4.trans (mul_le_mul_of_nonneg_left (hB x) D.2)
    exact memLp_add_sub (memLp_comp h2 h1) (memLp_comp (memLp_bracket hA'.1.stronglyMeasurable h4)
      h3) (memLp_bracket hA.1.stronglyMeasurable hb)
  · simp only [hQ0 x hx, h x hx, changeForm_one, G.components_of_eq_one A (h x hx),
      ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_id, zero_add, sub_self]
  · have h1 (a : ImaginaryForm 4) : PropertyP.formBracket (G.components A x) (toForm a) =
        toForm (imaginaryBracket (imaginaryPart (G.components A x)) a) := by
      rw [toForm_imaginaryBracket, toForm_imaginaryPart (hA'.2 x)]
    have h2 (k : Fin 4) : (F.stretch G).forms.deriv k
        (fun y => toForm (changeForm (G.toFun y) (w y))) x =
          toForm ((F.stretch G).imaginaryForms.gradient
            (fun y => changeForm (G.toFun y) (w y)) x k) :=
      QuaternionBundle.isParallel_toForm.deriv ((hC'.isSmooth hw).isDiffAt x) k
    rw [hc, QuaternionBundle.deformation_eq, h1]
    simp only [h2, ← toForm_imaginarySymbol]
    rw [← map_sum, ← map_add, ← symbolMap_apply, hd w x hw]
    refine congrArg toForm ?_
    simp only [map_add, metricSymbol, _root_.sub_apply, _root_.add_apply,
      ContinuousLinearMap.comp_apply]
    abel

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- Operators of first order are determined by their values at smooth forms. -/
private theorem eq_of_forall_isJet
    {B D : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    {S : M → (PiLp 2 fun _ : Fin 4 => ImaginaryForm 4) →L[ℝ] ImaginaryForm 4}
    {α β : M → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4} (hS : MemLp S ∞ T.volume)
    (hα : MemLp α ∞ T.volume) (hβ : MemLp β ∞ T.volume)
    (h : ∀ (J : F.imaginaryForms.jets) (w : M → ImaginaryForm 4), F.imaginaryForms.IsJet J.1 w →
      ∀ᵐ x ∂T.volume, D J x = S x (F.imaginaryForms.gradient w x) + (α x (w x) + B J x) +
        β x (w x)) :
    D = fieldMulL T.volume S hS ∘L F.imaginaryForms.jetGradient +
      (fieldMulL T.volume α hα ∘L F.imaginaryForms.jetValue + B) +
        fieldMulL T.volume β hβ ∘L F.imaginaryForms.jetValue := by
  refine ContinuousLinearMap.ext (MetricBundle.jets_induction (P := fun J => D J = _)
    (isClosed_eq D.continuous (ContinuousLinearMap.continuous _)) fun J w _ hJ => Lp.ext ?_)
  have h1 := coeFn_sum (fieldMulL T.volume S hS ∘L F.imaginaryForms.jetGradient)
    (fieldMulL T.volume α hα ∘L F.imaginaryForms.jetValue) B
      (fieldMulL T.volume β hβ ∘L F.imaginaryForms.jetValue) J
  have h2 := coeFn_fieldMulL hS (F.imaginaryForms.jetGradient J)
  have h3 := coeFn_fieldMulL hα (F.imaginaryForms.jetValue J)
  have h4 := coeFn_fieldMulL hβ (F.imaginaryForms.jetValue J)
  have h5 : F.imaginaryForms.jetValue J =ᵐ[T.volume] w := hJ.fst_ae_eq
  have h6 : F.imaginaryForms.jetGradient J =ᵐ[T.volume] F.imaginaryForms.gradient w :=
    hJ.snd_ae_eq
  filter_upwards [h J w hJ, h1, h2, h3, h4, h5, h6] with x h0 h1 h2 h3 h4 h5 h6
  exact h0.trans (h1.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h2.trans (congrArg _ h6))
    (congrArg (· + B J x) (h3.trans (congrArg _ h5)))) (h4.trans (congrArg _ h5)))).symm

/-- **The linearised equation for another metric** is a Fredholm operator, of the same index. -/
theorem QuaternionBundle.isFredholm_index_eq_of_posDef (hK : IsCompact K)
    (h : ∀ x ∉ K, G.toFun x = 1) (hG : ∀ x, (G.toFun x).PosDef) {A : M → FormSpace}
    (hA : F.IsConnection A) (hb : ∃ C, ∀ x, ‖A x‖ ≤ C)
    {B D : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hB : F.imaginaryForms.IsLowerTerm B)
    (hD : ∀ (J : F.imaginaryForms.jets) (w : M → ImaginaryForm 4), F.imaginaryForms.IsJet J.1 w →
      ∀ᵐ x ∂T.volume, toForm (D J x) = (F.stretch G).deformation (G.components A)
        (G.components fun y => toForm (w y)) x + toForm (B J x))
    (hf : (F.deformationOperator hA hb + B).IsFredholm) : D.IsFredholm ∧
      D.toLinearMap.index = (F.deformationOperator hA hb + B).toLinearMap.index := by
  obtain ⟨β, hβ, hβ0, hd⟩ := exists_deformation_stretch hK h hA hb
  obtain ⟨hm, e⟩ : ∃ hm : MemLp (fun x => imaginaryBracket (imaginaryPart (A x))) ∞ T.volume,
      F.deformationOperator hA hb =
        F.imaginaryForms.diracOperator imaginarySymbol (fieldMulL T.volume _ hm) := ⟨_, rfl⟩
  have hA₁ : MemLp (fun _ : M => metricSymbol 1) ∞ T.volume := memLp_top_const (metricSymbol 1)
  have e0 : (symbolMap imaginarySymbol).compLpL 2 T.volume = fieldMulL T.volume _ hA₁ :=
    ContinuousLinearMap.ext fun u => Lp.ext (((symbolMap imaginarySymbol).coeFn_compLpL u).trans
      ((coeFn_fieldMulL hA₁ u).trans (ae_of_all _ fun x =>
        congrArg (fun L => L (u x)) metricSymbol_one)).symm)
  have e1 : F.deformationOperator hA hb + B =
      fieldMulL T.volume _ hA₁ ∘L F.imaginaryForms.jetGradient +
        (fieldMulL T.volume _ hm ∘L F.imaginaryForms.jetValue + B) := by
    rw [e, MetricBundle.diracOperator, e0, add_assoc]
  rw [e1] at hf ⊢
  obtain ⟨h1, h2⟩ := MetricBundle.isFredholm_index_eq_of_posDef continuous_changeForm
    (fun G h => isChange_stretch F hK h)
    (fun G => QuaternionBundle.isParallelSymbol_imaginarySymbol) isDiracSymbol_imaginarySymbol hK hG
    h (memLp_metricSymbol F hK h) hA₁ ((MetricBundle.isLowerTerm_fieldMulL hm).add hB) hf
  obtain ⟨h3, h4⟩ := FloerAnalysis.isFredholm_add_compact h1
    (F.imaginaryForms.isCompactOperator_fieldMulL hβ hK hβ0)
  rw [eq_of_forall_isJet (D := D) (B := B) (memLp_metricSymbol F hK h) hm hβ fun J w hJ => ?_]
  · exact ⟨h3, h4.trans h2⟩
  filter_upwards [hD J w hJ] with x h5
  refine toForm.injective (h5.trans ((congrArg (· + toForm (B J x)) (hd w x hJ.isSmooth)).trans
    ((map_add toForm _ _).symm.trans (congrArg toForm ?_))))
  abel

end FurtherProofs.InstantonKnot
