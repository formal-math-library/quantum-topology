/-
Perturbations of the Chern-Simons function over manifolds and over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.ExtendedTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Connections

/-!
# Slice terms over manifolds and orbifolds

If an orbifold of dimension three with a bundle is a manifold with a bundle, then the perturbations
of the Chern-Simons function are the same.

## Main definitions

* `FurtherProofs.Orbifold.MetricBundle.IsPlain.ofTerm`: terms over the manifold as terms over the
  orbifold.
* `FurtherProofs.Orbifold.MetricBundle.IsPlain.toTerm`: terms over the orbifold as terms over the
  manifold.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsPlain.isSmoothTerm_ofTerm`: smooth terms.
* `FurtherProofs.Orbifold.MetricBundle.IsPlain.isCritical_iff`: the critical connections.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (Majorant)

noncomputable section

namespace FurtherProofs

/-- Averages for equal measures. -/
def PropertyP.Majorant.congr {M : Type*} [MeasurableSpace M] {μ ν : Measure M} (J : Majorant μ)
    (h : μ = ν) : Majorant ν where
  toFun := J.toFun
  bound := J.bound
  mono := J.mono
  add_le := J.add_le
  smul := J.smul
  measurable := J.measurable
  eLpNorm_le := h ▸ J.eLpNorm_le

namespace Orbifold.MetricBundle.IsPlain

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [ChartedSpace H N]
  [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] [SigmaCompactSpace N]
  {T : MetricFrame I N 3} {S : InstantonKnot.MetricFrame I N 3} {F : QuaternionBundle T}
  {G : InstantonKnot.QuaternionBundle S} (h : F.toMetricBundle.IsPlain G.toMetricBundle)
include h

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [SigmaCompactSpace N] in
private theorem orderSize_path {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : F.IsConnectionPath A) (i : ℕ) : F.forms.cylinder.orderSize i (fun p => A p.1 p.2) =
      G.forms.cylinder.orderSize i fun p => A p.1 p.2 := h.forms.cylinder.orderSize_eq hA.1 i

/-- A field over the orbifold as one over the manifold. -/
def toField (P : SliceField F) : InstantonKnot.SliceField G where
  toFun := P.toFun
  deriv := P.deriv
  majorant := P.majorant.congr h.volume_eq
  bound := P.bound
  isConnectionPath hA :=
    h.isConnectionPath_iff.1 (P.isConnectionPath (h.isConnectionPath_iff.2 hA))
  isConnectionPath_deriv hA ha := h.isConnectionPath_iff.1
    (P.isConnectionPath_deriv (h.isConnectionPath_iff.2 hA) (h.isConnectionPath_iff.2 ha))
  hasDerivAt t x hA := P.hasDerivAt t x (h.isConnectionPath_iff.2 hA)
  deriv_add hA ha hb :=
    P.deriv_add (h.isConnection_iff.2 hA) (h.isConnection_iff.2 ha) (h.isConnection_iff.2 hb)
  deriv_smul c hA ha := P.deriv_smul c (h.isConnection_iff.2 hA) (h.isConnection_iff.2 ha)
  enorm_le x hA := P.enorm_le x (h.isConnection_iff.2 hA)
  enorm_mul_sub_le x hA hB hf := by
    have hf' := h.isSmooth_iff.2 hf
    simp only [← h.deriv_eq hf']
    exact P.enorm_mul_sub_le x (h.isConnection_iff.2 hA) (h.isConnection_iff.2 hB) hf'
  enorm_deriv_le x hA ha := P.enorm_deriv_le x (h.isConnection_iff.2 hA) (h.isConnection_iff.2 ha)
  enorm_deriv_sub_le x hA ha hb := P.enorm_deriv_sub_le x (h.isConnection_iff.2 hA)
    (h.isConnection_iff.2 ha) (h.isConnection_iff.2 hb)
  enorm_secondDifference_le x hA ha hb hc := P.enorm_secondDifference_le x
    (h.isConnection_iff.2 hA) (h.isConnection_iff.2 ha) (h.isConnection_iff.2 hb)
      (h.isConnection_iff.2 hc)
  measurable_majorant := P.measurable_majorant
  majorant_one_le := P.majorant_one_le
  eLpNorm_six_le {a} ha := by
    have ha' := (IsPlain.isConnection_iff (F := F.cylinder) (G := G.cylinder) h.cylinder).2 ha
    have h1 : F.cylinder.forms.orderSize 1 a = G.cylinder.forms.orderSize 1 a :=
      h.cylinder.forms.orderSize_eq ha'.1 1
    rw [← h1, ← h.cylinder.volume_eq]
    exact P.eLpNorm_six_le ha'
  orderSize_le m := by
    obtain ⟨C, hC⟩ := P.orderSize_le m
    refine ⟨C, fun A t x R hA hR h1 => ?_⟩
    have hA' := h.isConnectionPath_iff.2 hA
    rw [← h.orderSize_path (P.isConnectionPath hA')]
    exact hC A t x R hA' hR fun i hi hi' => (h.orderSize_path hA' i).symm ▸ h1 i hi hi'
  orderSize_deriv_le m := by
    obtain ⟨C, hC⟩ := P.orderSize_deriv_le m
    refine ⟨C, fun A a t x R B hA ha hR h1 h2 => ?_⟩
    have hA' := h.isConnectionPath_iff.2 hA
    have ha' := h.isConnectionPath_iff.2 ha
    rw [← h.orderSize_path (P.isConnectionPath_deriv hA' ha')]
    exact hC A a t x R B hA' ha' hR
      (fun i hi hi' => (h.orderSize_path hA' i).symm ▸ h1 i hi hi')
      fun i hi => (h.orderSize_path ha' i).symm ▸ h2 i hi

/-- **The perturbations** over the orbifold as ones over the manifold. -/
def toTerm (P : SliceTerm F) : InstantonKnot.SliceTerm G where
  toSliceField := h.toField P.toSliceField
  function := P.function
  abs_function_le hA := P.abs_function_le (h.isConnection_iff.2 hA)
  function_gaugeTransform hA hu := by
    have hu' := h.gaugeGroup_eq.symm ▸ hu
    rw [← h.gaugeTransform_eq hu']
    exact P.function_gaugeTransform (h.isConnection_iff.2 hA) hu'
  hasDerivAt_function t hA := by
    rw [← h.volume_eq]
    exact P.hasDerivAt_function t (h.isConnectionPath_iff.2 hA)

section Compact

variable [CompactSpace N] [T2Space N]

/-- **The perturbations** over the manifold as ones over the orbifold. -/
def ofTerm (P : InstantonKnot.SliceTerm G) : SliceTerm F :=
  h.toIsWindow.extendTerm P isCompact_univ (dependsOn_univ _)

theorem ofTerm_toFun (P : InstantonKnot.SliceTerm G) (A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    (h.ofTerm P).toFun A = P.toFun A :=
  funext fun x => Function.injective_id.extend_apply (P.toFun A) 0 x

theorem ofTerm_deriv (P : InstantonKnot.SliceTerm G) (A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    (h.ofTerm P).deriv A a = P.deriv A a :=
  funext fun x => Function.injective_id.extend_apply (P.deriv A a) 0 x

theorem isSmoothTerm_ofTerm {P : InstantonKnot.SliceTerm G} (hP : P.IsSmoothTerm) :
    (h.ofTerm P).IsSmoothTerm :=
  h.toIsWindow.isSmoothTerm_extendField hP isCompact_univ (dependsOn_univ _)

end Compact

omit [SigmaCompactSpace N] in
/-- **The critical connections** are the same. -/
theorem isCritical_iff {P : InstantonKnot.SliceTerm G} {Q : SliceTerm F}
    (hPQ : ∀ A, F.IsConnection A → Q.toFun A = P.toFun A)
    {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} : Q.IsCritical A ↔ P.IsCritical A :=
  (and_congr_right fun hA => by rw [h.curvature_eq hA, hPQ A hA]).trans
    (and_congr_left' h.isConnection_iff)

end Orbifold.MetricBundle.IsPlain

end FurtherProofs
