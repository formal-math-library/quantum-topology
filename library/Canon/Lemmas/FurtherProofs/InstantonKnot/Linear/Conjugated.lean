/-
The linearised equation in terms of other identifications of the fibres.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SlowLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.ValueDeriv
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.FormAction
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.SliceZero

/-!
# The linearised equation and conjugation

A connection of a bundle of quaternion algebras can be made the reference connection, and the fibres
can be identified with the quaternions in another way.  Then the linearised equation at the
connection becomes an operator of Dirac type with a constant symbol, whose part of order zero is the
derivative of the perturbation.

## Main result

* `FurtherProofs.InstantonKnot.Perturbation.exists_diracOperator`
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace twistForm norm_twistForm_apply)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Field

variable {X : Type*} {v : X → ℍ[ℝ]} (hv : ∀ x, ‖v x‖ = 1)
include hv

private theorem ne_zero (x : X) : v x ≠ 0 := norm_ne_zero_iff.1 ((hv x).trans_ne one_ne_zero)

variable [MeasurableSpace X] {μ : Measure X} (hm : StronglyMeasurable v)
include hm

/-- Inverses of functions of norm one are measurable. -/
private theorem stronglyMeasurable_inv : StronglyMeasurable fun x => (v x)⁻¹ := by
  have h (x : X) : (v x)⁻¹ = star (v x) := inv_eq_of_mul_eq_one_right <| by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hv, mul_one,
      Quaternion.coe_one]
  simpa only [h] using continuous_star.comp_stronglyMeasurable hm

/-- Conjugation is bounded. -/
private theorem memLp_conjugate : MemLp (conjugate v) ∞ μ := by
  have h1 : Continuous fun p : ℍ[ℝ] × ℍ[ℝ] => imaginaryPart (n := 4) ∘L
      PropertyP.mapForm (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] p.1 p.2) ∘L
        toForm.toContinuousLinearMap :=
    continuous_const.clm_comp ((PropertyP.isBoundedLinearMap_mapForm.continuous.comp
      (((ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ]).continuous.comp continuous_fst).clm_apply
        continuous_snd)).clm_comp continuous_const)
  refine memLp_top_of_bound (h1.comp_stronglyMeasurable
    (hm.prodMk (stronglyMeasurable_inv hv hm))).aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a =>
    (norm_conjugate_apply (hv x) a).trans_le (one_mul _).ge

/-- Conjugates of square integrable functions. -/
private theorem exists_lpEquiv : ∃ ι : Lp (ImaginaryForm 4) 2 μ ≃L[ℝ] Lp (ImaginaryForm 4) 2 μ,
    ∀ f, ι f =ᵐ[μ] fun x => conjugate v x (f x) := by
  have h1 := memLp_conjugate (μ := μ) hv hm
  have h2 := memLp_conjugate (μ := μ) (v := fun x => (v x)⁻¹)
    (fun x => by rw [norm_inv, hv, inv_one]) (stronglyMeasurable_inv hv hm)
  refine ⟨.equivOfInverse (fieldMulL μ _ h1) (fieldMulL μ _ h2) (fun f => Lp.ext ?_)
    fun f => Lp.ext ?_, coeFn_fieldMulL h1⟩
  · filter_upwards [coeFn_fieldMulL h2 (fieldMulL μ _ h1 f), coeFn_fieldMulL h1 f] with x h3 h4
    rw [h3, h4, conjugate_inv_conjugate (ne_zero hv)]
  · filter_upwards [coeFn_fieldMulL h1 (fieldMulL μ _ h2 f), coeFn_fieldMulL h2 f] with x h3 h4
    rw [h3, h4, conjugate_conjugate_inv (ne_zero hv)]

end Field

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F F' : QuaternionBundle T}
  {A : M → FormSpace} {v : M → ℍ[ℝ]} {K : ℝ≥0}

/-- The covariant derivatives of conjugate one-forms. -/
private theorem norm_gradient_le (hA : F.IsConnection A) (hK : ∀ x, ‖A x‖ ≤ K) (hv : ∀ x, ‖v x‖ = 1)
    {a : M → FormSpace} {x : M}
    (hd : ∀ i, F'.forms.deriv i (fun y => twistForm v y (a y)) x =
      twistForm v x ((F.recentre hA.1).forms.deriv i a x)) :
    ‖F'.forms.gradient (fun y => twistForm v y (a y)) x‖ ≤
        (1 + 8 * K) * (‖F.forms.gradient a x‖ + ‖a x‖) ∧
      ‖F.forms.gradient a x‖ ≤ (1 + 8 * K) *
        (‖F'.forms.gradient (fun y => twistForm v y (a y)) x‖ + ‖a x‖) := by
  have h1 : ‖F'.forms.gradient (fun y => twistForm v y (a y)) x‖ =
      ‖(F.recentre hA.1).forms.gradient a x‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2)
      ((congrArg norm (hd i)).trans (norm_twistForm_apply (hv x) _)))
  have h2 (c : PiLp 2 fun _ : Fin 4 => FormSpace) {r : ℝ} (hr : 0 ≤ r) (h : ∀ i j, ‖c i j‖ ≤ r) :
      ‖c‖ ≤ 4 * r := by
    have h3 : √((4 : ℕ) : ℝ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    refine (MetricBundle.norm_le_of_forall (by positivity) fun i =>
      MetricBundle.norm_le_of_forall hr (h i)).trans_eq ?_
    rw [h3]
    ring
  have h3 : ‖(F.recentre hA.1).forms.gradient a x - F.forms.gradient a x‖ ≤ 8 * K * ‖a x‖ := by
    refine (h2 _ (r := 2 * K * ‖a x‖) (by positivity) fun i j => ?_).trans_eq (by ring)
    have h4 : ((F.recentre hA.1).forms.gradient a x - F.forms.gradient a x) i j =
        ⁅A x i, a x j⁆ :=
      sub_eq_of_eq_add' (QuaternionBundle.forms_deriv_recentre hA.1 i a x j)
    rw [h4, Ring.lie_def]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h5 := (PiLp.norm_apply_le (A x) i).trans (hK x)
    have h6 := mul_le_mul h5 (PiLp.norm_apply_le (a x) j) (norm_nonneg _) K.coe_nonneg
    linarith [mul_comm ‖A x i‖ ‖a x j‖]
  rw [h1]
  have h4 := norm_sub_norm_le ((F.recentre hA.1).forms.gradient a x) (F.forms.gradient a x)
  have h5 := norm_sub_norm_le (F.forms.gradient a x) ((F.recentre hA.1).forms.gradient a x)
  rw [norm_sub_rev] at h5
  have h6 := mul_nonneg K.coe_nonneg (norm_nonneg (F.forms.gradient a x))
  have h7 := mul_nonneg K.coe_nonneg (norm_nonneg ((F.recentre hA.1).forms.gradient a x))
  constructor <;> nlinarith [norm_nonneg (a x)]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  (hA : F.IsConnection A) (hv : ∀ x, ‖v x‖ = 1)
  (hs : ∀ a : M → FormSpace,
    F'.forms.IsSmooth (fun x => twistForm v x (a x)) ↔ F.forms.IsSmooth a)
  (hd : ∀ a : M → FormSpace, F.forms.IsSmooth a → ∀ i x, F'.forms.deriv i
    (fun y => twistForm v y (a y)) x = twistForm v x ((F.recentre hA.1).forms.deriv i a x))
include hv hs hd

/-- Conjugation acts on one-forms of class `L²_1`. -/
private theorem isJetField (hK : ∀ x, ‖A x‖ ≤ K) :
    MetricBundle.IsJetField F.imaginaryForms F'.imaginaryForms (conjugate v) (1 + 8 * K) ∧
    MetricBundle.IsJetField F'.imaginaryForms F.imaginaryForms (conjugate fun x => (v x)⁻¹)
      (1 + 8 * K) := by
  have h1 : (1 : ℝ≥0) ≤ 1 + 8 * K := le_add_of_nonneg_right zero_le
  have h2 : T.volume ≤ ((1 + 8 * K : ℝ≥0) : ℝ≥0∞) • T.volume := Measure.le_iff'.2 fun s => by
    rw [Measure.smul_apply]
    exact le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2 h1)
  have hv' (x : M) : ‖(v x)⁻¹‖ = 1 := by rw [norm_inv, hv, inv_one]
  have hn {w : M → ℍ[ℝ]} (hw : ∀ x, ‖w x‖ = 1) (x : M) : ‖twistForm w x‖ ≤ (1 + 8 * K : ℝ≥0) :=
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by
      rw [norm_twistForm_apply (hw x), one_mul]).trans h1
  have hi (a : M → FormSpace) :
      (fun x => twistForm v x (twistForm (fun y => (v y)⁻¹) x (a x))) = a :=
    funext fun x => PropertyP.twistForm_twistForm_inv (ne_zero hv) x (a x)
  refine ⟨MetricBundle.IsJetField.imaginaryForms (F := F) (F' := F') (Y := twistForm v)
    ⟨h2, h1, (hs _).2, hn hv, fun {a} x ha => ?_⟩ (toForm_conjugate v),
    MetricBundle.IsJetField.imaginaryForms (F := F') (F' := F) (Y := twistForm fun x => (v x)⁻¹)
      ⟨h2, h1, fun {a} ha => (hs _).1 ((hi a).symm ▸ ha), hn hv', fun {a} x ha => ?_⟩
      (toForm_conjugate fun x => (v x)⁻¹)⟩
  · exact (norm_gradient_le hA hK hv fun i => hd a ha i x).1
  · have h3 := (norm_gradient_le hA hK hv (F' := F') (x := x) fun i =>
      hd _ ((hs _).1 ((hi a).symm ▸ ha)) i x).2
    rw [hi, norm_twistForm_apply (u := fun y => (v y)⁻¹) (hv' x)] at h3
    exact h3

omit hv hs in
/-- The deformation operator at conjugate forms. -/
private theorem coeFn_diracOperator (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {J : F.imaginaryForms.jets}
    {J' : F'.imaginaryForms.jets} {w : M → ImaginaryForm 4} (hJ : F.imaginaryForms.IsJet J.1 w)
    (hJ' : F'.imaginaryForms.IsJet J'.1 fun x => conjugate v x (w x)) :
    F'.imaginaryForms.diracOperator imaginarySymbol 0 J' =ᵐ[T.volume] fun x =>
      conjugate v x (F.deformationOperator hA hb J x) := by
  filter_upwards [hJ'.coeFn_diracOperator imaginarySymbol,
    QuaternionBundle.toForm_deformationOperator hA hb hJ] with x h3 h5
  refine toForm.injective ?_
  have h6 : F.forms.IsSmooth fun y => toForm (w y) :=
    QuaternionBundle.isParallel_toForm.isSmooth hJ.isSmooth
  rw [h3, toForm_conjugate, h5, map_sum, ← QuaternionBundle.sum_valueSymbol_recentre hA.1, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toForm_imaginarySymbol]
  have h7 : toForm (F'.imaginaryForms.deriv i (fun x => conjugate v x (w x)) x) =
      F'.forms.deriv i (fun y => toForm (conjugate v y (w y))) x :=
    (QuaternionBundle.isParallel_toForm.deriv (hJ'.isSmooth.isDiffAt x) i).symm
  simp only [toForm_conjugate] at h7
  rw [h7, hd _ h6, valueSymbol_quaternion]
  exact PropertyP.deformationSymbol_mapForm _ _ _

variable [BoundarylessManifold I M] [T2Space M] (hm : StronglyMeasurable v)
include hm

/-- Conjugation of jets and of square integrable functions. -/
private theorem exists_equiv (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) :
    ∃ (e : F.imaginaryForms.jets ≃L[ℝ] F'.imaginaryForms.jets)
      (ι : Lp (ImaginaryForm 4) 2 T.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T.volume),
      (∀ f, ι f =ᵐ[T.volume] fun x => conjugate v x (f x)) ∧
      (∀ (J : F.imaginaryForms.jets) (w : M → ImaginaryForm 4), F.imaginaryForms.IsJet J.1 w →
        F'.imaginaryForms.IsJet (e J).1 fun x => conjugate v x (w x)) ∧
      (∀ (J : F'.imaginaryForms.jets) (w : M → ImaginaryForm 4), F'.imaginaryForms.IsJet J.1 w →
        F.imaginaryForms.IsJet (e.symm J).1 fun x => conjugate (fun y => (v y)⁻¹) x (w x)) ∧
      ∀ J, F'.imaginaryForms.jetValue (e J) = ι (F.imaginaryForms.jetValue J) := by
  obtain ⟨K, hK⟩ := hb
  obtain ⟨h1, h2⟩ := isJetField hA hv hs hd (K := K.toNNReal) fun x =>
    (hK x).trans (Real.le_coe_toNNReal K)
  obtain ⟨e, -, -, he, he', hev⟩ := h1.exists_jetEquiv h2
    (fun x => conjugate_inv_conjugate (ne_zero hv)) fun x => conjugate_conjugate_inv (ne_zero hv)
  obtain ⟨ι, hι⟩ := exists_lpEquiv (μ := T.volume) hv hm
  exact ⟨e, ι, hι, he, he', fun J => Lp.ext ((hev J).trans (hι _).symm)⟩

/-- The deformation operator and a term of order zero in terms of other identifications. -/
private theorem exists_equiv_of_conjugate (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) :
    ∃ (e : F.imaginaryForms.jets ≃L[ℝ] F'.imaginaryForms.jets)
      (ι : Lp (ImaginaryForm 4) 2 T.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T.volume),
      (∀ f, ι f =ᵐ[T.volume] fun x => conjugate v x (f x)) ∧
      (∀ (J : F'.imaginaryForms.jets) (w : M → ImaginaryForm 4), F'.imaginaryForms.IsJet J.1 w →
        F.imaginaryForms.IsJet (e.symm J).1 fun x => conjugate (fun y => (v y)⁻¹) x (w x)) ∧
      (∀ J, F'.imaginaryForms.jetValue (e J) = ι (F.imaginaryForms.jetValue J)) ∧
      ∀ (B : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) J,
        F'.imaginaryForms.diracOperator imaginarySymbol (ι.toContinuousLinearMap ∘L B ∘L
          ι.symm.toContinuousLinearMap) (e J) =
            ι (F.deformationOperator hA hb J + B (F.imaginaryForms.jetValue J)) := by
  obtain ⟨e, ι, h1, h2, h3, h4⟩ := exists_equiv hA hv hs hd hm hb
  refine ⟨e, ι, h1, h3, h4, fun B J => ?_⟩
  have h5 : F'.imaginaryForms.diracOperator imaginarySymbol 0 (e J) =
      ι (F.deformationOperator hA hb J) := by
    have h6 : Continuous fun J => F'.imaginaryForms.diracOperator imaginarySymbol 0 (e J) :=
      (F'.imaginaryForms.diracOperator imaginarySymbol 0).continuous.comp e.continuous
    have h7 : Continuous fun J => ι (F.deformationOperator hA hb J) :=
      ι.continuous.comp (F.deformationOperator hA hb).continuous
    exact MetricBundle.jets_induction (isClosed_eq h6 h7) (fun J w _ hJ => Lp.ext
      ((coeFn_diracOperator hA hd hb hJ (h2 J w hJ)).trans (h1 _).symm)) J
  rw [MetricBundle.diracOperator_eq_add, h5, h4, map_add]
  exact congrArg (fun f => ι (F.deformationOperator hA hb J) + ι (B f)) (ι.symm_apply_apply _)

/-- **The linearised equation** in terms of other identifications of the fibres is an operator of
Dirac type.  The derivative of the perturbation is its part of order zero. -/
theorem Perturbation.exists_diracOperator [SigmaCompactSpace M] (P : Perturbation F)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C) :
    ∃ B : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume,
      ((P.sliceDeriv hA hb hC 0).IsFredholm →
        (F'.imaginaryForms.diracOperator imaginarySymbol B).IsFredholm ∧
        (F'.imaginaryForms.diracOperator imaginarySymbol B).toLinearMap.index =
          (P.sliceDeriv hA hb hC 0).toLinearMap.index) ∧
      ∀ (J : F'.imaginaryForms.jets) (w : M → ImaginaryForm 4), F'.imaginaryForms.IsJet J.1 w →
        ∃ a : M → FormSpace, F.IsConnection a ∧ (∀ x, toForm (w x) = twistForm v x (a x)) ∧
          ∀ᵐ x ∂T.volume, P.majorant.toFun (fun y => ‖a y‖ₑ) x ≠ ⊤ ∧
            toForm (B (F'.imaginaryForms.jetValue J) x) = twistForm v x (P.deriv A a x) := by
  obtain ⟨e, ι, h1, h2, h3, h4⟩ := exists_equiv_of_conjugate hA hv hs hd hm hb
  refine ⟨ι.toContinuousLinearMap ∘L P.valueDeriv hA hC ∘L ι.symm.toContinuousLinearMap,
    fun hf => ?_, fun J w hJ => ?_⟩
  · have h5 := FloerAnalysis.isFredholm_equiv_comp hf e.symm ι
    have h6 : F'.imaginaryForms.diracOperator imaginarySymbol (ι.toContinuousLinearMap ∘L
        P.valueDeriv hA hC ∘L ι.symm.toContinuousLinearMap) = ι.toContinuousLinearMap ∘L
          P.sliceDeriv hA hb hC 0 ∘L e.symm.toContinuousLinearMap := by
      refine ContinuousLinearMap.ext fun J => ?_
      have h7 : P.sliceDeriv hA hb hC 0 (e.symm J) = F.deformationOperator hA hb (e.symm J) +
          P.valueDeriv hA hC (F.imaginaryForms.jetValue (e.symm J)) := by
        rw [P.valueDeriv_jetValue]
        simp [sliceDeriv]
      have h8 := h4 (P.valueDeriv hA hC) (e.symm J)
      rw [e.apply_symm_apply, ← h7] at h8
      exact h8
    rw [h6]
    exact h5
  · have h5 := h2 J w hJ
    refine ⟨_, QuaternionBundle.isConnection_toForm h5.isSmooth, fun x => ?_, ?_⟩
    · rw [toForm_conjugate, PropertyP.twistForm_twistForm_inv (ne_zero hv)]
    · have h6 : F'.imaginaryForms.jetValue J = ι (F.imaginaryForms.jetValue (e.symm J)) := by
        rw [← h3, e.apply_symm_apply]
      filter_upwards [P.ae_majorant_toForm_ne_top h5, h1 (P.valueDeriv hA hC
        (F.imaginaryForms.jetValue (e.symm J))), toForm_valueDeriv hA hC h5] with x h7 h8 h9
      refine ⟨h7, ?_⟩
      rw [h6, ← h9, ← toForm_conjugate, ← h8]
      exact congrArg (fun f => toForm (ι (P.valueDeriv hA hC f) x)) (ι.symm_apply_apply _)

end FurtherProofs.InstantonKnot
