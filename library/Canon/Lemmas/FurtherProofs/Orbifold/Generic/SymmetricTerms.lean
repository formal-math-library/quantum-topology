/-
Perturbations of the equation of anti-self-duality whose derivatives are symmetric, over an
orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.ValueDeriv
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.PerturbationSpace
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.TermDerivative
import Canon.Lemmas.FurtherProofs.Orbifold.Universal.SliceGauge

/-!
# Perturbations with symmetric derivatives over orbifolds

On a cylinder the values of the equation of anti-self-duality are one-forms, and a perturbation of
the Chern-Simons function adds its gradient.  So the derivatives of such terms are symmetric.

## Main definitions

* `FurtherProofs.Orbifold.Perturbation.IsSymmetricOn P U`: the derivative of `P` is symmetric
  on the forms with support in `U`.
* `FurtherProofs.Orbifold.QuaternionBundle.IsWeightedTermAlong F j S φ O Q`: at the times in
  `O` of a part of a cylinder the term `Q` is the slice term `S` with the weight `φ`.
* `FurtherProofs.Orbifold.QuaternionBundle.End.IsWeightedTerm e S φ O Q`: this on an end.

## Main results

* `FurtherProofs.Orbifold.Perturbation.IsSymmetricOn.series`: series of symmetric terms.
* `FurtherProofs.Orbifold.Perturbation.IsSymmetricOn.inner_valueDeriv`: the derivative on
  `L²`.
* `FurtherProofs.Orbifold.QuaternionBundle.IsWeightedTermAlong.isSymmetricOn`: weighted slice
  terms are symmetric.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (ImaginaryForm headForm timeSlice toForm)
open FurtherProofs.PropertyP (FormSpace lpSmul)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {A a b : M → FormSpace}

namespace Perturbation

/-- The derivative of the perturbation `P` is symmetric on the forms with compact support in `U`. -/
def IsSymmetricOn (P : Perturbation F) (U : Set M) : Prop :=
  ∀ ⦃A a b : M → FormSpace⦄, F.IsConnection A → F.IsConnection a → F.IsConnection b →
    HasCompactSupport a → tsupport a ⊆ U → HasCompactSupport b → tsupport b ⊆ U →
      ∫ x, ⟪P.deriv A a x, b x⟫ ∂T.volume = ∫ x, ⟪a x, P.deriv A b x⟫ ∂T.volume

variable {P Q : Perturbation F} {U V : Set M}

/-- The products of the derivative with forms of compact support are integrable. -/
theorem integrable_inner_deriv [T2Space M] [SigmaCompactSpace M]
    (hA : F.IsConnection A) (ha : F.IsConnection a) (hb : F.IsConnection b)
    (hc : HasCompactSupport b) : Integrable (fun x => ⟪P.deriv A a x, b x⟫) T.volume := by
  have h1 := P.isSmooth_deriv hA ha
  refine (((h1.continuous_norm.mul hb.1.continuous_norm).integrable_of_hasCompactSupport
    hc.norm.mul_left).mono' (h1.stronglyMeasurable.aestronglyMeasurable.inner
      hb.1.stronglyMeasurable.aestronglyMeasurable) (ae_of_all _ fun x => norm_inner_le_norm _ _))

namespace IsSymmetricOn

omit [I.Boundaryless] in
/-- Smaller sets. -/
theorem mono (h : P.IsSymmetricOn V) (hU : U ⊆ V) : P.IsSymmetricOn U :=
  fun _ _ _ hA ha hb hac haU hbc hbU => h hA ha hb hac (haU.trans hU) hbc (hbU.trans hU)

omit [I.Boundaryless] in
/-- The zero perturbation. -/
theorem zero : (0 : Perturbation F).IsSymmetricOn U := fun _ _ _ _ _ _ _ _ _ _ => by
  simp [zero_deriv]

variable [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
/-- The property only depends on the values of the perturbation. -/
theorem congr (h : P.IsSymmetricOn U) (e : ∀ A, F.IsConnection A → Q.toFun A = P.toFun A) :
    Q.IsSymmetricOn U := fun A a b hA ha hb hac haU hbc hbU => by
  have h1 {a : M → FormSpace} (ha : F.IsConnection a) (hac : HasCompactSupport a) :
      Q.deriv A a =ᵐ[T.volume] P.deriv A a := by
    have h2 := (ha.1.memLp 2 hac).eLpNorm_ne_top
    filter_upwards [ae_majorant_ne_top (P := P) ha.1 h2, ae_majorant_ne_top (P := Q) ha.1 h2]
      with x h3 h4
    refine (hasDerivAt_toFun hA ha x h4).unique ?_
    simpa only [e _ (hA.add (ha.const_smul _))] using hasDerivAt_toFun hA ha x h3
  refine (integral_congr_ae ?_).trans ((h hA ha hb hac haU hbc hbU).trans (integral_congr_ae ?_))
  · filter_upwards [h1 ha hac] with x hx
    rw [hx]
  · filter_upwards [h1 hb hbc] with x hx
    rw [hx]

/-- Sums. -/
theorem add (h : P.IsSymmetricOn U) (h' : Q.IsSymmetricOn U) : (P + Q).IsSymmetricOn U :=
  fun A a b hA ha hb hac haU hbc hbU => by
    simp only [add_deriv, Pi.add_apply, inner_add_left, inner_add_right]
    rw [integral_add (integrable_inner_deriv hA ha hb hbc) (integrable_inner_deriv hA ha hb hbc),
      h hA ha hb hac haU hbc hbU, h' hA ha hb hac haU hbc hbU, integral_add]
    · simpa only [real_inner_comm] using integrable_inner_deriv (P := P) hA hb ha hac
    · simpa only [real_inner_comm] using integrable_inner_deriv (P := Q) hA hb ha hac

omit [T2Space M] [SigmaCompactSpace M] in
/-- Multiples. -/
theorem smul (h : P.IsSymmetricOn U) (c : ℝ) : (c • P).IsSymmetricOn U :=
  fun A a b hA ha hb hac haU hbc hbU => by
    simp only [smul_deriv, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right]
    rw [integral_const_mul, integral_const_mul, h hA ha hb hac haU hbc hbU]

/-- The integrals of a series. -/
private theorem hasSum_integral {R : ℕ → Perturbation F} {L : Set M} (hR : IsSummable R L)
    (hA : F.IsConnection A) (ha : F.IsConnection a) (hac : HasCompactSupport a)
    (hb : F.IsConnection b) (hbc : HasCompactSupport b) :
    HasSum (fun i => ∫ x, ⟪(R i).deriv A a x, b x⟫ ∂T.volume)
      (∫ x, ⟪(Perturbation.series hR).deriv A a x, b x⟫ ∂T.volume) := by
  obtain ⟨C, hC⟩ := ha.1.continuous_norm.bounded_above_of_compact_support hac.norm
  have h1 (i : ℕ) : ∀ᵐ x ∂T.volume, ‖⟪(R i).deriv A a x, b x⟫‖ ≤
      (R i).majorant.bound * (C.toNNReal * ‖b x‖) := by
    filter_upwards [(R i).majorant.ae_le (C := C.toNNReal)] with x hx
    refine (norm_inner_le_norm _ _).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine enorm_le_coe.1 (((R i).enorm_deriv_le x hA ha).trans
      (((R i).majorant.mono (fun y => ?_) x).trans hx))
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by simpa using hC y)
  have h2 (x : M) : ⟪(Perturbation.series hR).deriv A a x, b x⟫ =
      ∑' i, ⟪(R i).deriv A a x, b x⟫ := by
    rw [real_inner_comm]
    simp only [real_inner_comm (b x)]
    exact ((innerSL ℝ (b x)).hasSum (hasSum_deriv hR hA ha x)).tsum_eq.symm
  simp only [h2]
  have h3 : Integrable (fun x => C.toNNReal * ‖b x‖) T.volume :=
    (memLp_one_iff_integrable.1 (hb.1.memLp 1 hbc)).norm.const_mul _
  refine hasSum_integral_of_summable_integral_norm
    (fun i => integrable_inner_deriv hA ha hb hbc) (.of_nonneg_of_le
      (fun i => integral_nonneg fun x => norm_nonneg _) (fun i => (integral_mono_ae
        (integrable_inner_deriv hA ha hb hbc).norm (h3.const_mul _) (h1 i)).trans_eq
          (integral_const_mul _ _)) ?_)
  exact (NNReal.summable_coe.2 hR.summable_majorant).mul_right _

/-- **Series.** -/
theorem series {R : ℕ → Perturbation F} {L : Set M} (hR : IsSummable R L)
    (h : ∀ i, (R i).IsSymmetricOn U) : (Perturbation.series hR).IsSymmetricOn U :=
  fun A a b hA ha hb hac haU hbc hbU => by
    have h1 (P : Perturbation F) : ∫ x, ⟪a x, P.deriv A b x⟫ ∂T.volume =
        ∫ x, ⟪P.deriv A b x, a x⟫ ∂T.volume := by simp only [real_inner_comm]
    rw [h1]
    refine (hasSum_integral hR hA ha hac hb hbc).unique ?_
    rw [funext fun i => (h i hA ha hb hac haU hbc hbU).trans (h1 _)]
    exact hasSum_integral hR hA hb hbc ha hac

omit [SigmaCompactSpace M] in
/-- **The derivative on `L²`** is symmetric on the products with cut-offs. -/
theorem inner_valueDeriv (h : P.IsSymmetricOn U) (hA : F.IsConnection A) {C : ℝ≥0}
    (hC : F.imaginaryForms.IsEmbedded C) {θ : M → ℝ} (hθ : T.IsBoundedCutoff θ)
    (hc : HasCompactSupport θ) (hU : tsupport θ ⊆ U) (f g : Lp (ImaginaryForm 4) 2 T.volume) :
    ⟪P.valueDeriv hA hC (lpSmul _ hθ f), lpSmul _ hθ g⟫ =
      ⟪lpSmul _ hθ f, P.valueDeriv hA hC (lpSmul _ hθ g)⟫ := by
  have hs (u : M → ImaginaryForm 4) : HasCompactSupport (fun x => toForm (θ x • u x)) ∧
      tsupport (fun x => toForm (θ x • u x)) ⊆ U := by
    have h0 (x : M) (hx : x ∉ tsupport θ) : toForm (θ x • u x) = 0 := by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, map_zero]
    exact ⟨.intro hc h0, (closure_minimal (Function.support_subset_iff'.2 h0)
      (isClosed_tsupport θ)).trans hU⟩
  refine F.imaginaryForms.denseRange_jetValue.induction_on f
    (isClosed_eq (by fun_prop) (by fun_prop)) fun K => MetricBundle.jets_induction
      (P := fun K => ⟪P.valueDeriv hA hC (lpSmul _ hθ (F.imaginaryForms.jetValue K)), _⟫ =
        ⟪lpSmul _ hθ (F.imaginaryForms.jetValue K), _⟫)
          (isClosed_eq (by fun_prop) (by fun_prop)) (fun K u _ hK => ?_) K
  refine F.imaginaryForms.denseRange_jetValue.induction_on g
    (isClosed_eq (by fun_prop) (by fun_prop)) fun L => MetricBundle.jets_induction
      (P := fun L => ⟪_, lpSmul _ hθ (F.imaginaryForms.jetValue L)⟫ =
        ⟪_, P.valueDeriv hA hC (lpSmul _ hθ (F.imaginaryForms.jetValue L))⟫)
          (isClosed_eq (by fun_prop) (by fun_prop)) (fun L v _ hL => ?_) L
  have hK' : F.imaginaryForms.IsJet (F.imaginaryForms.jetSmul hθ K).1 _ := hK.smulJet hθ
  have hL' : F.imaginaryForms.IsJet (F.imaginaryForms.jetSmul hθ L).1 _ := hL.smulJet hθ
  rw [← MetricBundle.jetValue_jetSmul, ← MetricBundle.jetValue_jetSmul, L2.inner_def, L2.inner_def]
  refine ((integral_congr_ae ?_).trans (h hA (QuaternionBundle.isConnection_toForm hK'.isSmooth)
    (QuaternionBundle.isConnection_toForm hL'.isSmooth) (hs u).1 (hs u).2 (hs v).1 (hs v).2)).trans
      (integral_congr_ae ?_)
  · filter_upwards [P.toForm_valueDeriv hA hC hK', hL'.fst_ae_eq] with x h1 h2
    rw [← toForm.inner_map_map, h1]
    exact congrArg (fun p => ⟪_, toForm p⟫) h2
  · filter_upwards [P.toForm_valueDeriv hA hC hL', hK'.fst_ae_eq] with x h1 h2
    rw [← toForm.inner_map_map (F.imaginaryForms.jetValue _ x), h1]
    exact congrArg (fun p => ⟪toForm p, _⟫) h2.symm

end IsSymmetricOn

end Perturbation

/-- **Elements of a space of perturbations** with symmetric terms. -/
theorem PerturbationSpace.isSymmetricOn_perturbation [T2Space M]
    [SigmaCompactSpace M] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : PerturbationSpace F X) {U : Set M} (h : ∀ i, (D.term i).IsSymmetricOn U) (w : X) :
    (D.perturbation w).IsSymmetricOn U := by
  obtain ⟨R, hR, e, h1⟩ := D.exists_eq_series w
  exact e ▸ .series hR fun i => ((h i).smul _).congr fun A _ => h1 i A

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

section Cylinder

variable {N : Type*} [TopologicalSpace N] [OrbifoldSpace J N] [MeasurableSpace N] [BorelSpace N]
  {j : OpenPartialHomeomorph (ℝ × N) M}

/-- **Integrals over a part of a cylinder.** -/
theorem MetricFrame.IsIdentification.integral_eq {n : ℕ} {T : MetricFrame I M (n + 1)}
    {T' : MetricFrame J N n} (h : T'.cylinder.IsIdentification T j) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : M → W} (hf : Integrable f T.volume)
    (h0 : ∀ x ∉ j.target, f x = 0) :
    ∫ x, f x ∂T.volume = ∫ t, ∫ y, j.source.indicator (f ∘ j) (t, y) ∂T'.volume := by
  have : SecondCountableTopology N := OrbifoldSpace.secondCountableTopology_quotient J N
  have h1 := memLp_one_iff_integrable.1 (h.memLp_indicator_comp (memLp_one_iff_integrable.2 hf))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0,
    ← h.integral_comp hf.aestronglyMeasurable, ← integral_indicator j.open_source.measurableSet]
  rw [MetricFrame.volume_cylinder] at h1 ⊢
  exact integral_prod _ h1

end Cylinder

/-- The products with a form of the slice. -/
theorem QuaternionBundle.End.inner_liftForm (b : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (a : FormSpace) :
    ⟪liftForm b, a⟫ = ⟪b, (WithLp.toLp 2 fun i => a i.succ : PiLp 2 fun _ : Fin 3 => ℍ[ℝ])⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ]
  exact (congrArg (· + _) (inner_zero_left _)).trans (zero_add _)

namespace QuaternionBundle

open FurtherProofs.InstantonKnot.QuaternionBundle (sliceForm)

/-- A part of the orbifold is identified with a part of a cylinder by `j`.  At the times in `O` the
term `Q` of the equation is the slice term `S` with the weight `φ`. -/
def IsWeightedTermAlong (F : QuaternionBundle T) {N : Type*} [TopologicalSpace N]
    [OrbifoldSpace J N] [MeasurableSpace N] [BorelSpace N] {T' : MetricFrame J N 3}
    {G : QuaternionBundle T'} (j : ℝ × N → M) (S : SliceTerm G) (φ : ℝ → ℝ) (O : Set ℝ)
    (Q : (M → FormSpace) → M → FormSpace) : Prop :=
  ∀ A, F.IsConnection A → ∀ t ∈ O, ∀ y,
    Q A (j (t, y)) = φ t • liftForm (S.toFun (timeSlice (A ∘ j) t) y)

variable {N : Type*} [TopologicalSpace N] [OrbifoldSpace J N] [MeasurableSpace N] [BorelSpace N]
  {T' : MetricFrame J N 3} {G : QuaternionBundle T'} {P : Perturbation F}
  {S : SliceTerm G} {φ : ℝ → ℝ} {O : Set ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

variable [SigmaCompactSpace M] [T2Space M] [CompactSpace N]
  (h : G.toMetricBundle.cylinder.IsIdentification F.toMetricBundle j)
  (hO : ∀ t ∈ O, ∀ y, (t, y) ∈ j.source) (hP : F.IsWeightedTermAlong j S φ O P.toFun)
include h hO hP

omit [SigmaCompactSpace M] [T2Space M] [CompactSpace N] in
/-- The derivative of a weighted term. -/
private theorem deriv_eq_smul (hA : F.IsConnection A) (ha : F.IsConnection a) {t : ℝ} (ht : t ∈ O)
    {y : N} (hx : P.majorant.toFun (fun y => ‖a y‖ₑ) (j (t, y)) ≠ ⊤) :
    P.deriv A a (j (t, y)) = φ t • liftForm (S.deriv (sliceForm j t A) (sliceForm j t a) y) := by
  have h1 := Perturbation.hasDerivAt_toFun hA ha _ hx
  have h2 := S.hasDerivAt 0 y
    ((isConnection_slice h (hO t ht) hA).line (isConnection_slice h (hO t ht) ha))
  have h3 (z : N) : _root_.deriv (fun s : ℝ => (sliceForm j t A + s • sliceForm j t a) z) 0 =
      sliceForm j t a z := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (sliceForm j t a z)).const_add
      (sliceForm j t A z)).deriv
  simp only [h3, zero_smul, add_zero] at h2
  exact h1.unique ((((headForm 3 ℍ[ℝ]).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    h2).const_smul (φ t)).congr_of_eventuallyEq
      (.of_forall fun s => hP _ (hA.add (ha.const_smul s)) t ht y))

omit [CompactSpace N] in
/-- The products of the derivative of a weighted term with a form. -/
private theorem integral_inner_deriv_eq (hA : F.IsConnection A) (ha : F.IsConnection a)
    (hac : HasCompactSupport a) (hb : F.IsConnection b) (hbc : HasCompactSupport b)
    (hb0 : ∀ x, b x ≠ 0 → x ∈ j.target ∧ (j.symm x).1 ∈ O) :
    ∫ x, ⟪P.deriv A a x, b x⟫ ∂T.volume = ∫ t, O.indicator (fun t => φ t *
      ∫ y, ⟪S.deriv (sliceForm j t A) (sliceForm j t a) y, sliceForm j t b y⟫ ∂T'.volume) t := by
  have : SecondCountableTopology N := OrbifoldSpace.secondCountableTopology_quotient J N
  rw [h.toIsIdentification.integral_eq (Perturbation.integrable_inner_deriv hA ha hb hbc)
    fun x hx => by rw [not_imp_comm.1 (fun h0 => (hb0 x h0).1) hx, inner_zero_right]]
  have h1 := h.toIsIdentification.ae_comp (Perturbation.ae_majorant_ne_top (P := P) ha.1
    (ha.1.memLp 2 hac).eLpNorm_ne_top)
  rw [MetricFrame.volume_cylinder] at h1
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod h1] with t ht
  by_cases htO : t ∈ O
  · rw [indicator_of_mem htO, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ht] with y hy
    rw [indicator_of_mem (hO t htO y), Function.comp_apply,
      deriv_eq_smul h hO hP hA ha htO (hy (hO t htO y)), real_inner_smul_left, End.inner_liftForm]
    rfl
  · rw [indicator_of_notMem htO]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    by_cases hy : (t, y) ∈ j.source
    · refine (indicator_of_mem hy _).trans ?_
      rw [Function.comp_apply, not_imp_comm.1 (fun h0 => (hb0 _ h0).2) (by rwa [j.left_inv hy]),
        inner_zero_right]
      rfl
    · exact indicator_of_notMem hy _

/-- **The derivatives of weighted slice terms are symmetric.** -/
theorem IsWeightedTermAlong.isSymmetricOn :
    P.IsSymmetricOn (j.target ∩ (fun x => (j.symm x).1) ⁻¹' O) :=
  fun A a b hA ha hb hac haU hbc hbU => by
    have h1 : ∫ x, ⟪a x, P.deriv A b x⟫ ∂T.volume = ∫ x, ⟪P.deriv A b x, a x⟫ ∂T.volume := by
      simp only [real_inner_comm]
    rw [h1, integral_inner_deriv_eq h hO hP hA ha hac hb hbc fun x hx => hbU (subset_tsupport b hx),
      integral_inner_deriv_eq h hO hP hA hb hbc ha hac fun x hx => haU (subset_tsupport a hx)]
    refine congrArg _ (funext fun t => ?_)
    by_cases ht : t ∈ O
    · rw [indicator_of_mem ht, indicator_of_mem ht, S.integral_inner_deriv
        (isConnection_slice h (hO t ht) hA) (isConnection_slice h (hO t ht) ha)
          (isConnection_slice h (hO t ht) hb)]
      simp only [real_inner_comm]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht]

end QuaternionBundle

namespace QuaternionBundle.End

open FurtherProofs.InstantonKnot.QuaternionBundle (sliceForm)

/-- At the times in `O` the term `Q` of the equation is the slice term `S` with the weight `φ`. -/
def IsWeightedTerm (e : F.End J) (S : SliceTerm e.bundle) (φ : ℝ → ℝ) (O : Set ℝ)
    (Q : (M → FormSpace) → M → FormSpace) : Prop :=
  ∀ A, F.IsConnection A → ∀ t ∈ O, ∀ y,
    Q A (e.toEnd.map (t, y)) = φ t • liftForm (S.toFun (e.slice A t) y)

/-- **The derivatives of weighted slice terms on an end are symmetric.** -/
theorem IsWeightedTerm.isSymmetricOn [SigmaCompactSpace M] [T2Space M]
    {e : F.End J} {P : Perturbation F} {S : SliceTerm e.bundle} {φ : ℝ → ℝ} {O : Set ℝ}
    (h : e.IsWeightedTerm S φ O P.toFun) (hO : ∀ t ∈ O, 0 < e.toEnd.sign * t) :
    P.IsSymmetricOn (e.toEnd.map.target ∩ (fun x => (e.toEnd.map.symm x).1) ⁻¹' O) :=
  IsWeightedTermAlong.isSymmetricOn e.isIdentification
    (fun t ht y => (e.toEnd.mem_source_map (t, y)).2 (hO t ht)) h

end QuaternionBundle.End

end FurtherProofs.Orbifold
