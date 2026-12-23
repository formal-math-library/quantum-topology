/-
Values of the linearised equation over a cobordism of links in Sobolev spaces.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.GaugedDeriv
import Canon.Lemmas.FurtherProofs.SingularCobordism.ReadLimits
import Canon.Lemmas.FurtherProofs.SingularCobordism.SobolevLimits
import Canon.Lemmas.FurtherProofs.SingularCobordism.TensorReading
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismLinearised

/-!
# The linearised equation in Sobolev spaces over a cobordism

Over a cobordism of links the linearised operator `D_A` of the perturbed equation of
anti-self-duality acts on sections of class `L²_k`, at connections of class `L²_k`, through its
values at smooth sections and connections.  These are the values of the linearised equation over the
orbifold of the cobordism, which is continuous.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.sobolevNormSq_zero`: the norm in `L²`.
* `FurtherProofs.Orbifold.IsCobordism.toForm_gaugedDeriv`: the values at smooth forms.
* `FurtherProofs.Orbifold.IsCobordism.tendsto_cobordismOperator_iff`: **limits of values.**
-/

open scoped Quaternion ENNReal NNReal Topology RealInnerProductSpace
open SingularInstanton MeasureTheory Filter
open Quaternion (linearIsometryEquivTuple)
open FurtherProofs.InstantonKnot (ImaginaryForm component imaginaryPart readPath readValue
  toForm_imaginaryPart)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4}
  {A₀ A u : PairPath} {r : X → ℝ × ℍ[ℝ]}

/-- Values of operators which depend continuously on a parameter. -/
private theorem tendsto_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {D : X → X →L[ℝ] Y} (hD : Continuous D) {J K : ℕ → X}
    {J' K' : X} (hJ : Tendsto J atTop (𝓝 J')) (hK : Tendsto K atTop (𝓝 K')) :
    Tendsto (fun n => D (J n) (K n)) atTop (𝓝 (D J' K')) :=
  (((hD.comp continuous_fst).clm_apply continuous_snd).tendsto (J', K')).comp (hJ.prodMk_nhds hK)

namespace IsCobordism

omit [MeasurableSpace X] [BorelSpace X] in
/-- The length of a one-form in the orthonormal frame. -/
private theorem derivNormSq_zero (h : IsCobordism V G A₀ R F r) {x : X}
    (hx : (r x).2 ∈ V (r x).1) :
    derivNormSq G A u 0 (r x).1 (r x).2 = ‖readPath R r u x‖ ^ 2 := by
  have hc (ν : Fin 4) : component u ν = formComponent u ν := Fin.cases rfl (fun _ => rfl) ν
  have h1 := (h.isReading.isTensorReading.forms h.isReading).inner_eq (y := lift x)
    (by rwa [Function.comp_apply, proj_lift]) (fun i => formComponent u (i 0) (r x).1 (r x).2)
      fun i => formComponent u (i 0) (r x).1 (r x).2
  rw [real_inner_self_eq_norm_sq] at h1
  simp only [Function.comp_apply, proj_lift] at h1
  refine h1.symm.trans (congrArg (‖·‖ ^ 2) (PiLp.ext fun j => ?_))
  simp only [readPath, hc, InstantonKnot.formsReading, Function.comp_apply, proj_lift]
  rfl

/-- **The norm in `L²`** of a one-form over the complement of surface and sheet. -/
theorem sobolevNormSq_zero (h : IsCobordism V G A₀ R F r) {y : Lp (ImaginaryForm 4) 2 T.volume}
    (hy : ∀ᵐ x ∂T.volume, InstantonKnot.toForm (y x) = readPath R r u x) :
    sobolevNormSq G A V 0 u = ‖y‖ₑ ^ 2 := by
  have h0 (x : X) : toQuaternion (linearIsometryEquivTuple (r x).2) = (r x).2 :=
    linearIsometryEquivTuple.symm_apply_apply _
  have h1 : (fun x => ENNReal.ofReal (derivNormSq G A u 0 (r x).1 (r x).2)) =ᵐ[T.volume]
      fun x => ‖y x‖ₑ ^ 2 := by
    filter_upwards [hy, h.ae_mem] with x e hx
    rw [h.derivNormSq_zero hx, ← e, InstantonKnot.toForm.norm_map,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h3 := h.isVolume.setLIntegral_eq
    (g := fun p => ENNReal.ofReal (derivNormSq G A u 0 p.1 (toQuaternion p.2)))
    (by simpa only [h0] using ((Lp.aestronglyMeasurable y).enorm.pow_const 2).congr h1.symm)
  simp only [h0] at h3
  rw [sobolevNormSq, zero_add, Finset.sum_range_one]
  simp only [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine h3.trans ((lintegral_congr_ae h1).trans ?_)
  rw [Lp.enorm_def]
  simpa using (eLpNorm_nnreal_pow_eq_lintegral (μ := T.volume) (f := y) (p := 2) two_ne_zero).symm

variable {P : ℝ → Form → Form} {Q : Perturbation F} {a : X → FormSpace} {C : ℝ≥0}
  (h : IsCobordism V G A₀ R F r) (hQ : IsPathTermOf F V R A₀ r P Q.toFun) (ha : F.IsConnection a)
  (haA : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x) (hb : ∃ K, ∀ x, ‖a x‖ ≤ K)
  (hC : F.imaginaryForms.IsEmbedded C)
include h hQ haA

/-- **The linearised equation** at smooth forms. -/
theorem toForm_gaugedDeriv {w v : X → FormSpace} (hw : F.IsConnection w) (hv : F.IsConnection v)
    {J K : F.imaginaryForms.jets} (hJ : F.imaginaryForms.IsJet J.1 fun x => imaginaryPart (w x))
    (hK : F.imaginaryForms.IsJet K.1 fun x => imaginaryPart (v x)) : ∀ᵐ x ∂T.volume,
      InstantonKnot.toForm (Q.gaugedDeriv ha hb hC J K x) = readValue R r
        (cobordismOperator V G P (A + ofPath V R r w) (ofPath V R r v)) x := by
  have h1 := Perturbation.toForm_gaugedDeriv (P := Q) ha hb hC hJ hK
  simp only [toForm_imaginaryPart (hw.2 _), toForm_imaginaryPart (hv.2 _)] at h1
  have h2 : eLpNorm v 2 T.volume ≠ ⊤ := by
    rw [← eLpNorm_congr_norm_ae (ae_of_all _ fun x => (InstantonKnot.toForm.norm_map _).symm.trans
      (congrArg norm (toForm_imaginaryPart (hv.2 x)))), ← eLpNorm_congr_ae hK.fst_ae_eq]
    exact Lp.eLpNorm_ne_top _
  filter_upwards [h1, h.ae_mem, Perturbation.ae_majorant_ne_top (P := Q) hv.1 h2] with x e hx e1
  rw [e]
  refine (h.readValue_cobordismOperator hQ (ha.add hw) (fun x hx => ?_) hv
    (fun x hx => (h.readPath_ofPath hx).symm)
    (h.isSmoothOver_component_of_isConnection hv fun x hx => (h.readPath_ofPath hx).symm) hx
    (Perturbation.hasDerivAt_toFun (ha.add hw) hv x e1)).symm
  rw [Pi.add_apply, haA x hx, add_sub_right_comm, InstantonKnot.readPath_add, h.readPath_ofPath hx]

/-- **Limits of values** of the linearised equation, for a metric such that one-forms are pairs of a
function and a self-dual form of the same length. -/
theorem tendsto_cobordismOperator_iff
    (hR : ∀ u x, (r x).2 ∈ V (r x).1 → readValue R r u x = readPath R r u x)
    {w v : ℕ → X → FormSpace} (hw : ∀ n, F.IsConnection (w n)) (hv : ∀ n, F.IsConnection (v n))
    {J K : ℕ → F.imaginaryForms.jets}
    (hJ : ∀ n, F.imaginaryForms.IsJet (J n).1 fun x => imaginaryPart (w n x))
    (hK : ∀ n, F.imaginaryForms.IsJet (K n).1 fun x => imaginaryPart (v n x))
    {J' K' : F.imaginaryForms.jets} (hJ' : Tendsto J atTop (𝓝 J')) (hK' : Tendsto K atTop (𝓝 K'))
    {y : Lp (ImaginaryForm 4) 2 T.volume}
    (hy : ∀ᵐ x ∂T.volume, InstantonKnot.toForm (y x) = readPath R r u x) :
    Tendsto (fun n => sobolevNormSq G A V 0 (cobordismOperator V G P (A + ofPath V R r (w n))
      (ofPath V R r (v n)) - u)) atTop (𝓝 0) ↔ Q.gaugedDeriv ha hb hC J' K' = y := by
  set D := Q.gaugedDeriv ha hb hC
  have h1 (n : ℕ) : sobolevNormSq G A V 0 (cobordismOperator V G P (A + ofPath V R r (w n))
      (ofPath V R r (v n)) - u) = ‖D (J n) (K n) - y‖ₑ ^ 2 := by
    refine h.sobolevNormSq_zero ?_
    filter_upwards [h.toForm_gaugedDeriv hQ ha haA hb hC (hw n) (hv n) (hJ n) (hK n), hy, h.ae_mem,
      Lp.coeFn_sub (D (J n) (K n)) y] with x e1 e2 hx e3
    rw [e3, Pi.sub_apply, map_sub, e1, e2, hR _ x hx, InstantonKnot.readPath_sub]
  have h2 : Tendsto (fun n => D (J n) (K n)) atTop (𝓝 (D J' K')) :=
    tendsto_apply (Perturbation.continuous_gaugedDeriv ha hb hC) hJ' hK'
  have h3 : Tendsto (fun n => ‖D (J n) (K n) - y‖ₑ ^ 2) atTop (𝓝 (‖D J' K' - y‖ₑ ^ 2)) :=
    ENNReal.Tendsto.pow (h2.sub_const y).enorm
  simp only [h1]
  refine ⟨fun h4 => ?_, fun h4 => by simpa [h4] using h3⟩
  have h5 := tendsto_nhds_unique h3 h4
  rwa [sq_eq_zero_iff, enorm_eq_zero, sub_eq_zero] at h5

end IsCobordism

end FurtherProofs.Orbifold
