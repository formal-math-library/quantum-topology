/-
The equation of anti-self-duality on the quaternion algebras of a line bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.SliceMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.JetBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.LineForms

/-!
# The equation on one-forms with values in `ℂ + L j`

The one-forms with values in the quaternion algebras of a line bundle `L` are sums of real forms and
of forms with values in `L`.  The equation near the connection of the line bundle is a system for
the two parts: the first equation is linear in the real form and quadratic in the other one, and the
second is linear in each of them.

## Main definitions

* `FurtherProofs.InstantonKnot.realBracket`, `FurtherProofs.InstantonKnot.lineBracket`: the
  quadratic terms of the two equations.

## Main results

* `FurtherProofs.InstantonKnot.realBracket_self`: the first term on the forms of one type.
* `FurtherProofs.InstantonKnot.LineBundle.coeFn_sliceMap_add`: the system.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace formBracket)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The coefficients of the imaginary unit. -/
def realPart : ImaginaryForm 4 →L[ℝ] PiLp 2 fun _ : Fin 4 => ℝ :=
  (mapForm 4 (QuaternionAlgebra.imIₗ (-1 : ℝ) 0 (-1)) ∘ₗ toForm.toLinearMap).toContinuousLinearMap

/-- The coefficients of `j`. -/
def linePart : ImaginaryForm 4 →L[ℝ] PiLp 2 fun _ : Fin 4 => ℂ :=
  (mapForm 4 partJ ∘ₗ toForm.toLinearMap).toContinuousLinearMap

/-- Half of the bracket with values in the real forms. -/
def realBracket : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4 →L[ℝ] PiLp 2 fun _ : Fin 4 => ℝ :=
  (1 / 2 : ℝ) • ContinuousLinearMap.compL ℝ _ _ _ realPart ∘L imaginaryBracket

/-- Half of the symmetric part of the bracket with values in the line bundle. -/
def lineBracket : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4 →L[ℝ] PiLp 2 fun _ : Fin 4 => ℂ :=
  (1 / 2 : ℝ) • ContinuousLinearMap.compL ℝ _ _ _ linePart ∘L
    (imaginaryBracket + imaginaryBracket.flip)

variable (a : PiLp 2 fun _ : Fin 4 => ℝ) (b : PiLp 2 fun _ : Fin 4 => ℂ) (v : ImaginaryForm 4)

/-- The values of a sum of both parts. -/
private theorem toForm_add (i : Fin 4) :
    toForm (realForm a + lineForm b) i = ofPair ⟨0, a i⟩ (b i) := by
  rw [map_add, PiLp.add_apply, toForm_realForm, toForm_lineForm]
  exact QuaternionAlgebra.ext (add_zero _) (add_zero _) (zero_add _) (zero_add _)

/-- The coefficients of the imaginary unit in a sum. -/
theorem realPart_add : realPart (realForm a + lineForm b) = a :=
  PiLp.ext fun i => congrArg (·.imI) (toForm_add a b i)

/-- The coefficients of `j` in a sum. -/
theorem linePart_add : linePart (realForm a + lineForm b) = b :=
  PiLp.ext fun i => congrArg partJ (toForm_add a b i)

/-- Every one-form is the sum of its parts. -/
theorem realForm_realPart_add : realForm (realPart v) + lineForm (linePart v) = v :=
  toForm.injective <| PiLp.ext fun i => (toForm_add _ _ i).trans
    (QuaternionAlgebra.ext (re_toForm v i).symm rfl rfl rfl)

/-- **The symbol of the deformation operator** acts on both parts. -/
theorem imaginarySymbol_add (k : Fin 4) : imaginarySymbol k (realForm a + lineForm b) =
    realForm (valueSymbol ℝ k a) + lineForm (valueSymbol ℂ k b) := by
  refine toForm.injective (PiLp.ext fun i => ?_)
  rw [toForm_imaginarySymbol, toForm_add, valueSymbol_apply, valueSymbol_apply, valueSymbol_apply]
  simp only [toForm_add]
  ext <;> simp [Fin.sum_univ_four]

/-- Linear equations for commutators hold for the bracket. -/
private theorem map_formBracket_eq_zero {W : Type*} [AddCommGroup W] [Module ℝ W]
    {L : ℍ[ℝ] →ₗ[ℝ] W} {a b : FormSpace} (h : ∀ i j, L (a i * b j - b j * a i) = 0) (i : Fin 4) :
    L (formBracket a b i) = 0 := by
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [PropertyP.formBracket_apply_zero, map_sum]
    exact Finset.sum_eq_zero fun k _ => h k k
  · simp only [PropertyP.formBracket_apply_succ, PropertyP.selfDual, Ring.lie_def, map_add,
      map_sub (L) (_ - _) (_ - _), h, sub_self, add_zero]

/-- The real part of a bracket vanishes if that of the commutators does. -/
private theorem realPart_bracket {v w : ImaginaryForm 4}
    (h : ∀ i j, (toForm v i * toForm w j - toForm w j * toForm v i).imI = 0) :
    realPart (imaginaryBracket v w) = 0 :=
  PiLp.ext fun i => (congrArg (fun p : FormSpace => (p i).imI) (toForm_imaginaryBracket _ _)).trans
    (map_formBracket_eq_zero (L := QuaternionAlgebra.imIₗ (-1 : ℝ) 0 (-1)) h i)

/-- The other part of a bracket vanishes if that of the commutators does. -/
private theorem linePart_bracket {v w : ImaginaryForm 4}
    (h : ∀ i j, partJ (toForm v i * toForm w j - toForm w j * toForm v i) = 0) :
    linePart (imaginaryBracket v w) = 0 :=
  PiLp.ext fun i => (congrArg (fun p : FormSpace => partJ (p i))
    (toForm_imaginaryBracket _ _)).trans (map_formBracket_eq_zero (L := partJ) h i)

/-- **Half of the bracket** of a form with itself. -/
theorem half_smul_imaginaryBracket :
    (1 / 2 : ℝ) • imaginaryBracket (realForm a + lineForm b) (realForm a + lineForm b) =
      realForm (realBracket (lineForm b) (lineForm b)) +
        lineForm (lineBracket (realForm a) (lineForm b)) := by
  have ha (i : Fin 4) : toForm (realForm a) i = ofPair ⟨0, a i⟩ 0 := toForm_realForm a i
  have hb (i : Fin 4) : toForm (lineForm b) i = ofPair 0 (b i) := toForm_lineForm b i
  have h1 : realPart (imaginaryBracket (realForm a) (realForm a)) = 0 :=
    realPart_bracket fun i j => by simp [ha, mul_comm]
  have h2 : realPart (imaginaryBracket (realForm a) (lineForm b)) = 0 :=
    realPart_bracket fun i j => by simp [ha, hb]
  have h3 : realPart (imaginaryBracket (lineForm b) (realForm a)) = 0 :=
    realPart_bracket fun i j => by simp [ha, hb]
  have h4 : linePart (imaginaryBracket (realForm a) (realForm a)) = 0 :=
    linePart_bracket fun i j => by simp [ha, partJ]; rfl
  have h5 : linePart (imaginaryBracket (lineForm b) (lineForm b)) = 0 :=
    linePart_bracket fun i j => by simp [hb, partJ]; rfl
  rw [← realForm_realPart_add ((1 / 2 : ℝ) • _)]
  refine congrArg₂ (fun p q => realForm p + lineForm q) ?_ ?_
  · simp [realBracket, h1, h2, h3]
  · simp [lineBracket, h4, h5]

/-- The bracket of a form with itself has no component on the first vector. -/
theorem realBracket_self_zero : realBracket v v 0 = 0 := by
  have h : toForm (imaginaryBracket v v) 0 = 0 := by
    rw [toForm_imaginaryBracket, PropertyP.formBracket_apply_zero]
    exact Finset.sum_eq_zero fun k _ => sub_self _
  show (1 / 2 : ℝ) • (toForm (imaginaryBracket v v) 0).imI = 0
  simp [h]

variable {b}

/-- **The bracket is positive** on the forms of one type. -/
theorem realBracket_self (h0 : b 0 = 0) (h1 : b 1 = 0) (h3 : b 3 = Complex.I * b 2) :
    realBracket (lineForm b) (lineForm b) = ‖b‖ ^ 2 • EuclideanSpace.single 1 1 := by
  have hb (i : Fin 4) : toForm (lineForm b) i = ofPair 0 (b i) := toForm_lineForm b i
  refine PiLp.ext fun i => Fin.cases ?_ (fun i => ?_) i
  · simp [realBracket_self_zero]
  have h : realBracket (lineForm b) (lineForm b) i.succ = (1 / 2 : ℝ) •
      (formBracket (toForm (lineForm b)) (toForm (lineForm b)) i.succ).imI :=
    congrArg (fun p : FormSpace => (1 / 2 : ℝ) • (p i.succ).imI) (toForm_imaginaryBracket _ _)
  rw [h, PropertyP.formBracket_apply_succ, PropertyP.selfDual]
  simp only [hb, Ring.lie_def, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, h0, h1, h3]
  fin_cases i <;> simp [h1, h3, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}

/-- The deformation operator of the reference connection. -/
theorem QuaternionBundle.coeFn_deformationOperator_zero {F : QuaternionBundle T}
    (hb : ∃ K, ∀ x, ‖(0 : M → FormSpace) x‖ ≤ K) (J : F.imaginaryForms.jets) :
    F.deformationOperator F.isConnection_zero hb J =ᵐ[T.volume] fun x =>
      ∑ i, imaginarySymbol i (F.imaginaryForms.jetGradient J x i) := by
  rw [QuaternionBundle.deformationOperator, MetricBundle.diracOperator_eq_add]
  refine ((Lp.coeFn_add _ _).trans ((MetricBundle.coeFn_diracOperator_zero J).add
    (coeFn_fieldMulL _ _))).trans (ae_of_all _ fun x => ?_)
  simp

/-- The equation near a connection without perturbation. -/
theorem QuaternionBundle.coeFn_sliceMap_zero {F : QuaternionBundle T} {C : ℝ≥0}
    (hb : ∃ K, ∀ x, ‖(0 : M → FormSpace) x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C)
    (J : F.imaginaryForms.jets) :
    (0 : Perturbation F).sliceMap F.isConnection_zero hb hC J =ᵐ[T.volume] fun x =>
      F.deformationOperator F.isConnection_zero hb J x +
        (1 / 2 : ℝ) • imaginaryBracket (F.imaginaryForms.jetValue J x)
          (F.imaginaryForms.jetValue J x) := by
  have h0 : (0 : Perturbation F).jetMap F.isConnection_zero hC J = 0 := by
    refine MetricBundle.jets_induction (isClosed_eq (continuous_iff_continuousAt.2 fun J =>
      (Perturbation.hasFDerivAt_jetMap F.isConnection_zero hC J).continuousAt) continuous_const)
        (fun J w _ h => Lp.ext ?_) J
    filter_upwards [Perturbation.toForm_jetMap (P := 0) F.isConnection_zero hC h,
      Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x h1 h2
    rw [h2]
    exact toForm.injective (h1.trans ((sub_self (0 : FormSpace)).trans (map_zero toForm).symm))
  rw [Perturbation.sliceMap, h0, add_zero]
  exact (Lp.coeFn_add _ _).trans ((ae_eq_refl _).add
    ((Lp.coeFn_smul _ _).trans ((MetricBundle.coeFn_jetProduct hC _ J J).const_smul _)))

/-- The values of the equation at a point. -/
private theorem add_half_smul_imaginaryBracket (p a : PiLp 2 fun _ : Fin 4 => ℝ)
    (q b : PiLp 2 fun _ : Fin 4 => ℂ) : realForm p + lineForm q +
        (1 / 2 : ℝ) • imaginaryBracket (realForm a + lineForm b) (realForm a + lineForm b) =
      realForm (p + realBracket (lineForm b) (lineForm b)) +
        lineForm (q + lineBracket (realForm a) (lineForm b)) := by
  rw [half_smul_imaginaryBracket, map_add realForm, map_add lineForm, add_add_add_comm]

/-- The values of the deformation operator at a point. -/
private theorem sum_imaginarySymbol (da : PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ)
    (db : PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℂ) :
    ∑ i, imaginarySymbol i (mapForm 4 realForm.toLinearMap da i +
      mapForm 4 lineForm.toLinearMap db i) =
      realForm (∑ i, valueSymbol ℝ i (da i)) + lineForm (∑ i, valueSymbol ℂ i (db i)) := by
  rw [map_sum, map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => imaginarySymbol_add _ _ i

namespace LineBundle

variable (L : LineBundle T) {C : ℝ≥0} (hC : L.toQuaternionBundle.imaginaryForms.IsEmbedded C)

/-- The quadratic term of the real part of the equation. -/
def realProduct : L.toMetricBundle.forms.jets →L[ℝ] L.toMetricBundle.forms.jets →L[ℝ]
    Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume :=
  (MetricBundle.jetProduct hC realBracket).bilinearComp (MetricBundle.mapJets L.isParallel_lineForm)
    (MetricBundle.mapJets L.isParallel_lineForm)

/-- The quadratic term of the part of the equation with values in the line bundle. -/
def lineProduct : (MetricBundle.trivial T ℝ).forms.jets →L[ℝ] L.toMetricBundle.forms.jets →L[ℝ]
    Lp (PiLp 2 fun _ : Fin 4 => ℂ) 2 T.volume :=
  (MetricBundle.jetProduct hC lineBracket).bilinearComp (MetricBundle.mapJets L.isParallel_realForm)
    (MetricBundle.mapJets L.isParallel_lineForm)

variable (a : (MetricBundle.trivial T ℝ).forms.jets) (φ : L.toMetricBundle.forms.jets)

/-- The values of the first term. -/
theorem coeFn_realProduct : L.realProduct hC φ φ =ᵐ[T.volume] fun x =>
    realBracket (lineForm (L.toMetricBundle.forms.jetValue φ x))
      (lineForm (L.toMetricBundle.forms.jetValue φ x)) :=
  have hφ := MetricBundle.coeFn_jetValue_mapJets L.isParallel_lineForm φ
  (MetricBundle.coeFn_jetProduct hC realBracket _ _).trans
    (hφ.comp₂ (fun v w => realBracket v w) hφ)

/-- The values of the second term. -/
private theorem coeFn_lineProduct : L.lineProduct hC a φ =ᵐ[T.volume] fun x =>
    lineBracket (realForm ((MetricBundle.trivial T ℝ).forms.jetValue a x))
      (lineForm (L.toMetricBundle.forms.jetValue φ x)) :=
  (MetricBundle.coeFn_jetProduct hC lineBracket _ _).trans
    ((MetricBundle.coeFn_jetValue_mapJets L.isParallel_realForm a).comp₂
      (fun v w => lineBracket v w) (MetricBundle.coeFn_jetValue_mapJets L.isParallel_lineForm φ))

/-- The norm of real forms in the sum. -/
private theorem norm_mapJets_realForm_le :
    ‖MetricBundle.mapJets L.isParallel_realForm a‖ ≤ ‖a‖ :=
  (MetricBundle.norm_mapJets_le (c := 1) L.isParallel_realForm
    (fun p => (realForm.norm_map p).trans_le (one_mul ‖p‖).ge) a).trans_eq (one_mul _)

/-- The norm of forms with values in the line bundle in the sum. -/
private theorem norm_mapJets_lineForm_le :
    ‖MetricBundle.mapJets L.isParallel_lineForm φ‖ ≤ ‖φ‖ :=
  (MetricBundle.norm_mapJets_le (c := 1) L.isParallel_lineForm
    (fun p => (lineForm.norm_map p).trans_le (one_mul ‖p‖).ge) φ).trans_eq (one_mul _)

/-- The bound of the first term. -/
theorem norm_realProduct_le : ‖L.realProduct hC‖ ≤ ‖realBracket‖ * C ^ 2 :=
  ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun φ φ' =>
    (MetricBundle.jetProduct hC realBracket).le_of_opNorm₂_le_of_le
      (MetricBundle.norm_jetProduct_le hC _) (L.norm_mapJets_lineForm_le φ)
        (L.norm_mapJets_lineForm_le φ')

/-- The bound of the second term. -/
theorem norm_lineProduct_le : ‖L.lineProduct hC‖ ≤ ‖lineBracket‖ * C ^ 2 :=
  ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun a φ =>
    (MetricBundle.jetProduct hC lineBracket).le_of_opNorm₂_le_of_le
      (MetricBundle.norm_jetProduct_le hC _) (L.norm_mapJets_realForm_le a)
        (L.norm_mapJets_lineForm_le φ)

/-- **The deformation operator** acts on both parts. -/
theorem coeFn_deformationOperator_add (hb : ∃ K, ∀ x, ‖(0 : M → FormSpace) x‖ ≤ K) :
    L.toQuaternionBundle.deformationOperator L.toQuaternionBundle.isConnection_zero hb
      (MetricBundle.mapJets L.isParallel_realForm a +
        MetricBundle.mapJets L.isParallel_lineForm φ) =ᵐ[T.volume] fun x =>
      realForm ((MetricBundle.trivial T ℝ).formDeformation a x) +
        lineForm (L.toMetricBundle.formDeformation φ x) := by
  have hg : L.toQuaternionBundle.imaginaryForms.jetGradient
      (MetricBundle.mapJets L.isParallel_realForm a +
        MetricBundle.mapJets L.isParallel_lineForm φ) =ᵐ[T.volume] fun x =>
      mapForm 4 realForm.toLinearMap ((MetricBundle.trivial T ℝ).forms.jetGradient a x) +
        mapForm 4 lineForm.toLinearMap (L.toMetricBundle.forms.jetGradient φ x) := by
    rw [map_add]
    exact (Lp.coeFn_add _ _).trans ((MetricBundle.coeFn_jetGradient_mapJets _ a).add
      (MetricBundle.coeFn_jetGradient_mapJets _ φ))
  filter_upwards [QuaternionBundle.coeFn_deformationOperator_zero hb _, hg,
    MetricBundle.coeFn_diracOperator_zero (γ := valueSymbol ℝ) a,
    MetricBundle.coeFn_diracOperator_zero (γ := valueSymbol ℂ) φ] with x h1 h2 h3 h4
  refine h1.trans ((congrArg (fun g : PiLp 2 fun _ : Fin 4 => ImaginaryForm 4 =>
    ∑ i, imaginarySymbol i (g i)) h2).trans ((sum_imaginarySymbol _ _).trans ?_))
  exact (congrArg₂ (fun p q => realForm p + lineForm q) h3 h4).symm

/-- **The equation for a line bundle** has a real part and a part with values in the line bundle. -/
theorem coeFn_sliceMap_add (hb : ∃ K, ∀ x, ‖(0 : M → FormSpace) x‖ ≤ K) :
    (0 : Perturbation L.toQuaternionBundle).sliceMap L.toQuaternionBundle.isConnection_zero hb hC
      (MetricBundle.mapJets L.isParallel_realForm a +
        MetricBundle.mapJets L.isParallel_lineForm φ) =ᵐ[T.volume] fun x =>
      realForm (((MetricBundle.trivial T ℝ).formDeformation a + L.realProduct hC φ φ) x) +
        lineForm ((L.toMetricBundle.formDeformation φ + L.lineProduct hC a φ) x) := by
  filter_upwards [QuaternionBundle.coeFn_sliceMap_zero hb hC _,
    L.coeFn_deformationOperator_add a φ hb, (Lp.coeFn_add _ _).trans
      ((MetricBundle.coeFn_jetValue_mapJets L.isParallel_realForm a).add
        (MetricBundle.coeFn_jetValue_mapJets L.isParallel_lineForm φ)),
    (Lp.coeFn_add _ _).trans ((ae_eq_refl _).add (L.coeFn_realProduct hC φ)),
    (Lp.coeFn_add _ _).trans ((ae_eq_refl _).add (L.coeFn_lineProduct hC a φ))]
    with x h1 h2 h3 h4 h5
  refine h1.trans ((congrArg₂ (fun (v : ImaginaryForm 4) w =>
    v + (1 / 2 : ℝ) • imaginaryBracket w w) h2 h3).trans
      ((add_half_smul_imaginaryBracket _ _ _ _).trans ?_))
  exact (congrArg₂ (fun p q => realForm p + lineForm q) h4 h5).symm

/-- **The equation for a line bundle** with a constant real right side is a system. -/
theorem sliceMap_add_ae_eq_iff [IsFiniteMeasure T.volume]
    (hb : ∃ K, ∀ x, ‖(0 : M → FormSpace) x‖ ≤ K) {c : PiLp 2 fun _ : Fin 4 => ℝ} :
    (0 : Perturbation L.toQuaternionBundle).sliceMap L.toQuaternionBundle.isConnection_zero hb hC
      (MetricBundle.mapJets L.isParallel_realForm a +
        MetricBundle.mapJets L.isParallel_lineForm φ) =ᵐ[T.volume] (fun _ => realForm c) ↔
      (MetricBundle.trivial T ℝ).formDeformation a + L.realProduct hC φ φ =
        Lp.const 2 T.volume c ∧
      L.toMetricBundle.formDeformation φ + L.lineProduct hC a φ = 0 := by
  have hf := L.coeFn_sliceMap_add hC a φ hb
  constructor
  · intro h
    refine ⟨Lp.ext ?_, Lp.ext ?_⟩
    · filter_upwards [hf, h, Lp.coeFn_const 2 T.volume c] with x h1 h2 h3
      refine (realPart_add _ _).symm.trans ((congrArg realPart (h1.symm.trans h2)).trans ?_)
      exact ((congrArg realPart (by simp)).trans (realPart_add c 0)).trans h3.symm
    · filter_upwards [hf, h, Lp.coeFn_zero (PiLp 2 fun _ : Fin 4 => ℂ) 2 T.volume] with x h1 h2 h3
      refine (linePart_add _ _).symm.trans ((congrArg linePart (h1.symm.trans h2)).trans ?_)
      exact ((congrArg linePart (by simp)).trans (linePart_add c 0)).trans h3.symm
  · rintro ⟨h1, h2⟩
    rw [h1, h2] at hf
    filter_upwards [hf, Lp.coeFn_const 2 T.volume c,
      Lp.coeFn_zero (PiLp 2 fun _ : Fin 4 => ℂ) 2 T.volume] with x h3 h4 h5
    rw [h3, h4, h5]
    simp

end LineBundle

end FurtherProofs.InstantonKnot
