/-
Families of equations over four-manifolds and over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Problems

/-!
# Families of equations over manifolds and orbifolds

If an orbifold of dimension four with a bundle is a manifold with a bundle, then the perturbations
of the equation of anti-self-duality over the manifold are ones over the orbifold.

## Main definitions

* `FurtherProofs.Orbifold.MetricBundle.IsPlain.ofPerturbation`: perturbations.
* `FurtherProofs.Orbifold.MetricBundle.IsPlain.family`: families for one metric.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsPlain.isPlain_family`,
  `FurtherProofs.Orbifold.isPlain_sliceFamily`: the problems are the same.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {S : InstantonKnot.MetricFrame I M 4}

namespace MetricBundle.IsPlain

theorem values {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {F : MetricBundle T V} {G : InstantonKnot.MetricBundle S V} (h : F.IsPlain G) :
    F.values.IsPlain G.values where
  isOpenEmbedding := h.isOpenEmbedding
  exists_sheet hy := by
    have := FiniteDimensional.complete ℝ E
    obtain ⟨j, h1, h2, h3, h4⟩ := h.exists_sheet hy
    exact ⟨j, h1, h2, h3, h4.values⟩
  regular_eq := h.regular_eq

variable [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SigmaCompactSpace M] {F : QuaternionBundle T} {G : InstantonKnot.QuaternionBundle S}
  (h : F.toMetricBundle.IsPlain G.toMetricBundle)
include h

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] in
private theorem orderSize_forms {A : M → FormSpace} (hA : F.IsConnection A) (m : ℕ) :
    F.forms.orderSize m A = G.forms.orderSize m A := h.forms.orderSize_eq hA.1 m

/-- **The perturbations** over the manifold are ones over the orbifold. -/
def ofPerturbation (P : InstantonKnot.Perturbation G) : Perturbation F where
  toFun := P.toFun
  deriv := P.deriv
  majorant := P.majorant.congr h.volume_eq.symm
  bound := P.bound
  support := P.support
  isSmooth hA := h.values.isSmooth_iff.2 (P.isSmooth (h.isConnection_iff.1 hA))
  apply_zero x hA := P.apply_zero x (h.isConnection_iff.1 hA)
  re_eq_zero x i hA := P.re_eq_zero x i (h.isConnection_iff.1 hA)
  eq_zero := P.eq_zero
  enorm_mul_sub_le x hA hB hf := by
    simp only [h.deriv_eq hf]
    exact P.enorm_mul_sub_le x (h.isConnection_iff.1 hA) (h.isConnection_iff.1 hB)
      (h.isSmooth_iff.1 hf)
  enorm_le x hA := P.enorm_le x (h.isConnection_iff.1 hA)
  enorm_gradient_le x hA := by
    have hA' := h.isConnection_iff.1 hA
    rw [h.values.gradient_eq (h.values.isSmooth_iff.2 (P.isSmooth hA')), h.orderSize_forms hA]
    exact P.enorm_gradient_le x hA'
  isSmooth_deriv hA ha :=
    h.values.isSmooth_iff.2 (P.isSmooth_deriv (h.isConnection_iff.1 hA) (h.isConnection_iff.1 ha))
  deriv_add hA ha hb :=
    P.deriv_add (h.isConnection_iff.1 hA) (h.isConnection_iff.1 ha) (h.isConnection_iff.1 hb)
  deriv_smul c hA ha := P.deriv_smul c (h.isConnection_iff.1 hA) (h.isConnection_iff.1 ha)
  enorm_deriv_le x hA ha := P.enorm_deriv_le x (h.isConnection_iff.1 hA) (h.isConnection_iff.1 ha)
  enorm_sub_le x hA ha := P.enorm_sub_le x (h.isConnection_iff.1 hA) (h.isConnection_iff.1 ha)
  enorm_deriv_sub_le x hA ha hb := P.enorm_deriv_sub_le x (h.isConnection_iff.1 hA)
    (h.isConnection_iff.1 ha) (h.isConnection_iff.1 hb)
  enorm_gradient_deriv_le x hA ha := by
    have hA' := h.isConnection_iff.1 hA
    have ha' := h.isConnection_iff.1 ha
    rw [h.values.gradient_eq (h.values.isSmooth_iff.2 (P.isSmooth_deriv hA' ha')),
      h.orderSize_forms hA, h.orderSize_forms ha]
    exact P.enorm_gradient_deriv_le x hA' ha'
  enorm_secondDifference_le x hA ha hb hc := P.enorm_secondDifference_le x
    (h.isConnection_iff.1 hA) (h.isConnection_iff.1 ha) (h.isConnection_iff.1 hb)
      (h.isConnection_iff.1 hc)
  exists_isCompact := P.exists_isCompact
  eLpNorm_six_le ha := by
    have h1 (f : M → ℝ≥0∞) (p : ℝ≥0∞) : eLpNorm f p T.volume = eLpNorm f p S.volume := by
      rw [h.volume_eq]
    rw [h1, h1, h.orderSize_forms ha]
    exact P.eLpNorm_six_le (h.isConnection_iff.1 ha)
  orderSize_le m := by
    obtain ⟨C, hC⟩ := P.orderSize_le m
    refine ⟨C, fun A x R hA hR h1 => ?_⟩
    have hA' := h.isConnection_iff.1 hA
    rw [h.values.orderSize_eq (h.values.isSmooth_iff.2 (P.isSmooth hA'))]
    exact hC A x R hA' hR fun i hi hi' => h.orderSize_forms hA i ▸ h1 i hi hi'
  orderSize_deriv_le m := by
    obtain ⟨C, hC⟩ := P.orderSize_deriv_le m
    refine ⟨C, fun A a x R B hA ha hR h1 h2 => ?_⟩
    have hA' := h.isConnection_iff.1 hA
    have ha' := h.isConnection_iff.1 ha
    rw [h.values.orderSize_eq (h.values.isSmooth_iff.2 (P.isSmooth_deriv hA' ha'))]
    exact hC A a x R B hA' ha' hR (fun i hi hi' => h.orderSize_forms hA i ▸ h1 i hi hi')
      fun i hi => h.orderSize_forms ha i ▸ h2 i hi

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- **The families** over the manifold for the metric of the frames as ones over the orbifold. -/
def family (P : InstantonKnot.Family G Λ) : Family F Λ where
  metric _ := 1
  isSmoothFamily_metric := MetricFrame.isSmoothFamily_const 1
  core := P.core
  isCompact_core := P.isCompact_core
  metric_eq_one _ _ _ := rfl
  fixedTerm := h.ofPerturbation P.fixedTerm
  Index := P.Index
  localTerm m := h.ofPerturbation (P.localTerm m)
  hasCompactDomain := P.hasCompactDomain
  support_subset := P.support_subset
  coefficient := P.coefficient
  contDiff_coefficient := P.contDiff_coefficient

variable {P : InstantonKnot.Family G Λ} (hP : ∀ l, P.metric l = 1) {Φ : Type*}
include hP

/-- **The problems** are the same. -/
theorem isPlain_family {C : Λ → (M → FormSpace) → Φ} :
    ((h.family P).problem C).IsPlain (P.problem C) where
  metric_eq_one _ := rfl
  metric_eq_one' := hP
  term_eq _ _ _ := rfl
  condition_eq _ _ _ := rfl

end MetricBundle.IsPlain

section Slice

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {N : InstantonKnot.SliceDatum J} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {Φ : Type*}

attribute [local instance] plainSpace

/-- **The equation on a cylinder** is the same. -/
theorem isPlain_sliceFamily {C : Λ → (ℝ × N.Slice → FormSpace) → Φ} :
    (((plainSlice N).family Λ).problem C).IsPlain ((N.family Λ).problem C) where
  metric_eq_one _ := rfl
  metric_eq_one' _ := rfl
  term_eq l A _ := by
    refine (congrFun ((plainSlice N).perturbation.family_term l) A).trans
      (Eq.trans (funext fun p => ?_) (congrFun (N.perturbation.family_term l) A).symm)
    exact congrArg (fun a : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] =>
      (1 : ℝ) • InstantonKnot.headForm 3 ℍ[ℝ] (a p.2))
        (isPlain_plainSlice.ofTerm_toFun N.term (InstantonKnot.timeSlice A p.1))
  condition_eq _ _ _ := rfl

end Slice

end FurtherProofs.Orbifold
