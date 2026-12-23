/-
Smooth families of connections and the variation of the Chern–Simons functional.
-/
import Canon.Gauge.ChernSimons
import Canon.Lemmas.Gauge.ChernSimons.TraceForm
import Canon.Lemmas.Gauge.KirkKlassen.Variation
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth
import Canon.Lemmas.Manifold.Integral.ChartWeights
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Manifold.Orientation.Prod
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Smooth families of connections

A family `A t`, `t ∈ [0, 1]`, of connections on `M` is smooth when the one-form it gives on
`[0, 1] × M` is.  Then it is smooth in every chart of `M`, jointly in the time and the point.

* `Gauge.familyInChart`: the family read in a chart, with a real time.
* `Gauge.velocity`: its time derivative, a smooth one-form at each time.
* `Gauge.chernSimons_sub_eq_intervalIntegral`: along flat connections the Chern–Simons functional
  changes by minus the integral of `trace (A ∧ Ȧ)` differentiated, divided by `8 π²`.
-/

open Set Filter Module MeasureTheory Manifold
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

omit [IsManifold I ∞ M] in
/-- Within the image of a chart the exterior derivative can be taken within that image. -/
theorem extDerivWithin_target_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    {η : E → E [⋀^Fin k]→L[ℝ] V} {x₀ : M} {z : E} (hz : z ∈ (extChartAt I x₀).target)
    (h : DifferentiableWithinAt ℝ η (range I) z) :
    extDerivWithin η (extChartAt I x₀).target z = extDerivWithin η (range I) z := by
  rw [extDerivWithin, extDerivWithin]
  congr 1
  exact fderivWithin_subset (extChartAt_target_subset_range x₀)
    (uniqueDiffOn_extChartAt_target x₀ z hz) h

/-- The curvature read in a chart. -/
theorem formInChart_curvature (B : Connection I M G) {x₀ : M} {z : E}
    (hz : z ∈ (extChartAt I x₀).target) :
    formInChartB I x₀ B.curvature z =
      extDerivWithin (formInChartB I x₀ B.toFun) (extChartAt I x₀).target z +
        Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
          (formInChartB I x₀ B.toFun z) (formInChartB I x₀ B.toFun z) := by
  have h : formInChartB I x₀ B.curvature z = formInChartB I x₀ (Manifold.extDeriv I B.toFun) z +
      formInChartB I x₀ (wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
        B.toFun B.toFun) z := rfl
  rw [h, formInChart_extDeriv B.smooth' x₀ hz,
    ← extDerivWithin_target_eq hz (B.smooth'.differentiableWithinAt_of_mem_target x₀ hz),
    formInChart_wedgeOne]

set_option maxSynthPendingDepth 3 in
/-- The Chern–Simons form read in a chart is the density of any family through the connection. -/
theorem formInChart_chernSimons_form {P : Type*}
    (a : P × E → E [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) {B : Connection I M G} {x₀ : M}
    {p : P} (ha : ∀ y, a (p, y) = formInChartB I x₀ B.toFun y) {z : E}
    (hz : z ∈ (extChartAt I x₀).target) :
    formInChartB I x₀ (chernSimons.form B) z =
      csDensity (traceCLM n) a (extChartAt I x₀).target (p, z) := by
  set μ := ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)
  have h : formInChartB I x₀ (chernSimons.form B) z =
      (traceCLM n).compContinuousAlternatingMap
        (formInChartB I x₀ (wedgeOne I μ B.toFun (Manifold.extDeriv I B.toFun)) z +
          (2 / 3 : ℝ) • formInChartB I x₀ (wedgeOne I μ B.toFun (wedgeOne I μ B.toFun B.toFun))
            z) :=
    rfl
  rw [h, formInChart_wedgeOne, formInChart_wedgeOne, formInChart_wedgeOne,
    formInChart_extDeriv B.smooth' x₀ hz,
    ← extDerivWithin_target_eq hz (B.smooth'.differentiableWithinAt_of_mem_target x₀ hz),
    csDensity, funext ha, ha z]

/-- A form on `P × M` that sees the `M`-component of tangent vectors only, read in a product
chart on the vectors `(0, v)`. -/
theorem formInChart_comp_snd {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold J ∞ P]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} (a : P) (x₀ : M)
    (B : P × M → E [⋀^Fin k]→L[ℝ] V) {u : E'} {y : E} (hu : u ∈ (extChartAt J a).target)
    (hy : y ∈ (extChartAt I x₀).target) :
    (formInChartB (J.prod I) (a, x₀)
        (fun p => (B p).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E' E)) (u, y)
      ).compContinuousLinearMap (ContinuousLinearMap.inr ℝ E' E) =
      (B ((extChartAt J a).symm u, (extChartAt I x₀).symm y)).compContinuousLinearMap
        (tangentCoordChange I x₀ ((extChartAt I x₀).symm y) ((extChartAt I x₀).symm y)) := by
  have hs : (extChartAt (J.prod I) (a, x₀)).symm (u, y) =
      ((extChartAt J a).symm u, (extChartAt I x₀).symm y) := by
    rw [extChartAt_prod]; rfl
  have h := tangentCoordChange_prod (I := J) (J := I) (p := (a, x₀))
    (q := ((extChartAt J a).symm u, (extChartAt I x₀).symm y))
    (z := ((extChartAt J a).symm u, (extChartAt I x₀).symm y))
    ⟨(extChartAt J a).map_target hu, mem_extChartAt_source _⟩
    ⟨(extChartAt I x₀).map_target hy, mem_extChartAt_source _⟩
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [formInChartB, hs, h]
  rfl

variable (A : Icc (0 : ℝ) 1 → Connection I M G)

/-- The family read in the chart at `x₀`, as a function of a real time and a point. -/
def familyInChart (x₀ : M) (p : ℝ × E) : E [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  formInChartB I x₀ (A (projIcc 0 1 zero_le_one p.1)).toFun p.2

/-- The time derivative of the family. -/
def velocity (t : ℝ) (x : M) : TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  show E [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ from
    derivWithin (fun r => (show E [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ from
      A (projIcc 0 1 zero_le_one r) x)) (Icc 0 1) t

/-- The two-form `trace (A ∧ Ȧ)` at a time. -/
def transgressionForm (t : ℝ) : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ :=
  wedgeOne I (mulForm (traceCLM n)) (A (projIcc 0 1 zero_le_one t)).toFun (velocity A t)

variable {A}
  (hA : IsSmoothForm ((𝓡∂ 1).prod I)
    (fun p : Icc (0 : ℝ) 1 × M => (A p.1 p.2).compContinuousLinearMap
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) E)))

include hA

set_option maxSynthPendingDepth 3 in
/-- A smooth family is smooth in every chart, jointly in the time and the point. -/
theorem contDiffOn_familyInChart (x₀ : M) :
    ContDiffOn ℝ ∞ (familyInChart A x₀) (Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target) := by
  rintro ⟨t, z⟩ ⟨ht, hz⟩
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  set proj : ℝ → Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one
  set t₀ : Icc (0 : ℝ) 1 := proj t
  set e := extChartAt (𝓡∂ 1) t₀
  set U : Set ℝ := proj ⁻¹' e.source
  have hU : U ∈ 𝓝 t :=
    continuous_projIcc.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds t₀)
  have hchart : ContDiffWithinAt ℝ ∞ (fun r => e (proj r)) (Icc 0 1) t := by
    have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ proj (Icc 0 1) t := contMDiffOn_projIcc t ht
    exact contMDiffWithinAt_iff_contDiffWithinAt.1
      ((contMDiffAt_extChartAt (I := 𝓡∂ 1) (n := ∞) (x := t₀)).comp_contMDiffWithinAt t h1)
  set F := formInChartB ((𝓡∂ 1).prod I) (t₀, x₀) (fun p : Icc (0 : ℝ) 1 × M =>
    (A p.1 p.2).compContinuousLinearMap
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) E))
  have htarget : (extChartAt ((𝓡∂ 1).prod I) (t₀, x₀)).target =
      e.target ×ˢ (extChartAt I x₀).target := by
    rw [extChartAt_prod]; rfl
  have hF : ContDiffOn ℝ ∞ F (e.target ×ˢ (extChartAt I x₀).target) := htarget ▸ hA (t₀, x₀)
  set S : Set (ℝ × E) := (Icc (0 : ℝ) 1 ∩ U) ×ˢ (extChartAt I x₀).target
  have hmap : ContDiffWithinAt ℝ ∞ (fun p : ℝ × E => (e (proj p.1), p.2)) S (t, z) :=
    ((hchart.mono inter_subset_left).comp (t, z) contDiffWithinAt_fst (fun p hp => hp.1)).prodMk
      contDiffWithinAt_snd
  have hcomp : ContDiffWithinAt ℝ ∞
      (fun p : ℝ × E => (F (e (proj p.1), p.2)).compContinuousLinearMap
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1)) E)) S (t, z) := by
    have h3 : ContDiffWithinAt ℝ ∞ F (e.target ×ˢ (extChartAt I x₀).target) (e (proj t), z) :=
      hF _ (Set.mk_mem_prod (e.map_source (mem_extChartAt_source t₀)) hz)
    have h2 : ContDiffWithinAt ℝ ∞ (fun p : ℝ × E => F (e (proj p.1), p.2)) S (t, z) :=
      ContDiffWithinAt.comp (g := F) (f := fun p : ℝ × E => (e (proj p.1), p.2)) (t, z) h3
        hmap fun p hp => Set.mk_mem_prod (e.map_source hp.1.2) hp.2
    exact (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1)) E)).contDiff.comp_contDiffWithinAt h2
  have hval : ∀ p ∈ S, familyInChart A x₀ p = (F (e (proj p.1), p.2)).compContinuousLinearMap
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1)) E) := by
    rintro ⟨r, y⟩ ⟨⟨hr, hrU⟩, hy⟩
    have h := formInChart_comp_snd (J := 𝓡∂ 1) (I := I) t₀ x₀
      (fun p : Icc (0 : ℝ) 1 × M => (show E [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ from
        A p.1 p.2)) (e.map_source hrU) hy
    rw [e.left_inv hrU] at h
    exact h.symm
  have hS : S ∈ 𝓝[Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target] (t, z) := by
    rw [nhdsWithin_prod_eq]
    exact prod_mem_prod (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hU))
      self_mem_nhdsWithin
  exact ((hcomp.congr hval (hval _ ⟨⟨ht, mem_of_mem_nhds hU⟩, hz⟩))).mono_of_mem_nhdsWithin hS

/-- The family read in a chart is differentiable. -/
theorem differentiableWithinAt_familyInChart {x₀ : M} {t : ℝ} {z : E} (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ (extChartAt I x₀).target) :
    DifferentiableWithinAt ℝ (familyInChart A x₀) (Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target)
      (t, z) :=
  (contDiffOn_familyInChart hA x₀).differentiableOn (by simp) _ ⟨ht, hz⟩

set_option maxSynthPendingDepth 3 in
/-- At each point the family is differentiable in time, with derivative the velocity. -/
theorem hasDerivWithinAt_velocity (x : M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun r => (show E [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ from
      A (projIcc 0 1 zero_le_one r) x)) (velocity A t x) (Icc 0 1) t := by
  have h1 := hasDerivWithinAt_family
    (differentiableWithinAt_familyInChart hA ht (mem_extChartAt_target x))
    (mem_extChartAt_target x)
  have h2 := h1.congr (fun r _ => (formInChart_extChartAt_self
      (A (projIcc 0 1 zero_le_one r)).toFun x).symm)
    (formInChart_extChartAt_self (A (projIcc 0 1 zero_le_one t)).toFun x).symm
  exact h2.differentiableWithinAt.hasDerivWithinAt

set_option maxSynthPendingDepth 3 in
/-- The time derivative read in a chart is that of the family read in the chart. -/
theorem formInChart_velocity {x₀ : M} {t : ℝ} {z : E} (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ (extChartAt I x₀).target) :
    formInChartB I x₀ (velocity A t) z = fderivWithin ℝ (familyInChart A x₀)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target) (t, z) (1, 0) := by
  set x : M := (extChartAt I x₀).symm z with hx
  set L : (E [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) →L[ℝ]
      E [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (tangentCoordChange I x₀ x x : E →L[ℝ] E)
  have hself := hasDerivWithinAt_velocity hA x ht
  have h3 : HasDerivWithinAt (fun r => familyInChart A x₀ (r, z)) (L (velocity A t x))
      (Icc 0 1) t := L.hasFDerivAt.comp_hasDerivWithinAt t hself
  exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ h3
    (hasDerivWithinAt_family (differentiableWithinAt_familyInChart hA ht hz) hz)

set_option maxSynthPendingDepth 3 in
/-- The time derivative is a smooth form. -/
theorem isSmoothForm_velocity {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsSmoothForm I (velocity A t) := fun x₀ => by
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_extChartAt_target x₀)
  have h := (contDiffOn_familyInChart hA x₀).fderivWithin hu (m := ∞) (by simp)
  exact ((ContinuousLinearMap.apply ℝ _ ((1, 0) : ℝ × E)).contDiff.comp_contDiffOn
    (h.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨ht, hz⟩)).congr
      fun z hz => (formInChart_velocity hA ht hz).trans rfl

/-- The form `trace (A ∧ Ȧ)` is smooth. -/
theorem isSmoothForm_transgressionForm {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsSmoothForm I (transgressionForm A t) :=
  (A _).smooth'.wedgeOne _ (isSmoothForm_velocity hA ht)

/-- The form `trace (A ∧ Ȧ)` read in a chart. -/
theorem formInChart_transgressionForm {x₀ : M} {t : ℝ} {z : E} (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ (extChartAt I x₀).target) :
    formInChartB I x₀ (transgressionForm A t) z = transgression (traceCLM n) (familyInChart A x₀)
      (Icc 0 1) (extChartAt I x₀).target (t, z) := by
  rw [transgressionForm, formInChart_wedgeOne, formInChart_velocity hA ht hz]
  rfl

omit hA in
/-- The Chern–Simons form read in a chart is the Chern–Simons density of the family. -/
theorem formInChart_chernSimonsForm {x₀ : M} {t : ℝ} {z : E}
    (hz : z ∈ (extChartAt I x₀).target) :
    formInChartB I x₀ (chernSimons.form (A (projIcc 0 1 zero_le_one t))) z =
      csDensity (traceCLM n) (familyInChart A x₀) (extChartAt I x₀).target (t, z) :=
  formInChart_chernSimons_form (familyInChart A x₀) (fun _ => rfl) hz

omit hA in
/-- Flatness read in a chart. -/
theorem extDerivWithin_familyInChart_of_isFlat {x₀ : M} {t : ℝ} {z : E}
    (hflat : (A (projIcc 0 1 zero_le_one t)).IsFlat) (hz : z ∈ (extChartAt I x₀).target)
    (u v : E) :
    extDerivWithin (fun y => familyInChart A x₀ (t, y)) (extChartAt I x₀).target z ![u, v] =
      -(familyInChart A x₀ (t, z) ![u] * familyInChart A x₀ (t, z) ![v] -
        familyInChart A x₀ (t, z) ![v] * familyInChart A x₀ (t, z) ![u]) := by
  set B := A (projIcc 0 1 zero_le_one t)
  have h0 : formInChartB I x₀ B.curvature z = 0 := by
    rw [show B.curvature = 0 from funext hflat, formInChart_zero]
    rfl
  rw [formInChart_curvature B hz] at h0
  rw [show (fun y => familyInChart A x₀ (t, y)) = formInChartB I x₀ B.toFun from rfl,
    eq_neg_of_add_eq_zero_left h0, ContinuousAlternatingMap.neg_apply, wedgeOneAt_apply_two]
  rfl

omit hA in
/-- A triple is the vector of its entries. -/
theorem vec_three {V : Type*} (v : Fin 3 → V) : v = ![v 0, v 1, v 2] := by
  funext i; fin_cases i <;> rfl

/-- The coefficient of the Chern–Simons form in a chart is continuously differentiable. -/
theorem contDiffOn_csDensity_familyInChart (x₀ : M) (v : Fin 3 → E) :
    ContDiffOn ℝ 1 (fun p => csDensity (traceCLM n) (familyInChart A x₀)
      (extChartAt I x₀).target p v) (Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target) :=
  contDiffOn_csDensity_apply (traceCLM n) (uniqueDiffOn_Icc zero_lt_one)
    (uniqueDiffOn_extChartAt_target x₀) (m := 1)
    ((contDiffOn_familyInChart hA x₀).of_le ENat.LEInfty.out) v

/-- Along flat connections the time derivative of the Chern–Simons form is minus the exterior
derivative of `trace (A ∧ Ȧ)`. -/
theorem hasDerivWithinAt_chernSimonsForm (hflat : ∀ t, (A t).IsFlat) {x₀ : M} {t : ℝ} {z : E}
    (ht : t ∈ Icc (0 : ℝ) 1) (hz : z ∈ (extChartAt I x₀).target) (v : Fin 3 → E) :
    HasDerivWithinAt (fun r =>
        csDensity (traceCLM n) (familyInChart A x₀) (extChartAt I x₀).target (r, z) v)
      (-(formInChartB I x₀ (Manifold.extDeriv I (transgressionForm A t)) z v)) (Icc 0 1) t := by
  have hs := isSmoothForm_transgressionForm hA ht
  rw [formInChart_extDeriv hs x₀ hz,
    ← extDerivWithin_target_eq hz (hs.differentiableWithinAt_of_mem_target x₀ hz),
    extDerivWithin_congr (fun y hy => formInChart_transgressionForm hA ht hy)
      (formInChart_transgressionForm hA ht hz), vec_three v]
  have hcl : (t, z) ∈ closure (interior (Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target)) := by
    rw [interior_prod_eq, closure_prod_eq, interior_Icc, closure_Ioo zero_ne_one]
    exact ⟨ht, extChartAt_target_subset_closure_interior hz⟩
  exact hasDerivWithinAt_csDensity_apply (uniqueDiffOn_Icc zero_lt_one)
    (uniqueDiffOn_extChartAt_target x₀)
    ((contDiffOn_familyInChart hA x₀).of_le ENat.LEInfty.out) ht hz hcl (traceCLM n)
    traceCLM_mul_comm (extDerivWithin_familyInChart_of_isFlat (hflat _) hz) _ _ _

set_option maxSynthPendingDepth 3 in
/-- The exterior derivative of `trace (A ∧ Ȧ)` is continuous in a chart, jointly in the time and
the point. -/
theorem continuousOn_extDeriv_transgressionForm (hflat : ∀ t, (A t).IsFlat) (x₀ : M)
    (v : Fin 3 → E) :
    ContinuousOn (fun p : ℝ × E =>
      formInChartB I x₀ (Manifold.extDeriv I (transgressionForm A p.1)) p.2 v)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target) := by
  set S := Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target
  have hu : UniqueDiffOn ℝ S :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_extChartAt_target x₀)
  have h := contDiffOn_csDensity_familyInChart hA x₀ v
  refine (((h.continuousOn_fderivWithin hu le_rfl).clm_apply
    (continuousOn_const (c := ((1 : ℝ), (0 : E))))).neg).congr ?_
  rintro ⟨t, z⟩ ⟨ht, hz⟩
  have h1 : HasDerivWithinAt (fun r =>
      csDensity (traceCLM n) (familyInChart A x₀) (extChartAt I x₀).target (r, z) v)
      (fderivWithin ℝ (fun p => csDensity (traceCLM n) (familyInChart A x₀)
        (extChartAt I x₀).target p v) S (t, z) (1, 0)) (Icc 0 1) t :=
    have hc : HasDerivWithinAt (fun r : ℝ => (r, z)) ((1 : ℝ), (0 : E)) (Icc 0 1) t :=
      (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ z)
    HasFDerivWithinAt.comp_hasDerivWithinAt
      (l := fun p => csDensity (traceCLM n) (familyInChart A x₀) (extChartAt I x₀).target p v)
      (t := S) t
      ((h.differentiableOn one_ne_zero) (t, z) ⟨ht, hz⟩).hasFDerivWithinAt hc
      fun r hr => Set.mk_mem_prod hr hz
  exact (neg_eq_iff_eq_neg.1 ((uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _
    (hasDerivWithinAt_chernSimonsForm hA hflat ht hz v) h1))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [CompactSpace M]

/-- **The change of the Chern–Simons functional along flat connections.** -/
theorem chernSimons_sub_eq_intervalIntegral (o : Manifold.Orientation I M)
    (hflat : ∀ t, (A t).IsFlat) (hE : 3 = finrank ℝ E) :
    chernSimons o (A ⟨1, by simp⟩) - chernSimons o (A ⟨0, by simp⟩) =
      -(1 / (8 * Real.pi ^ 2) * ∫ t in (0 : ℝ)..1,
        Manifold.integral I o (Manifold.extDeriv I (transgressionForm A t))) := by
  obtain ⟨S, w, K, hwc, hK, hint⟩ := exists_weights_integral_eq_sum I ℂ o hE
  set b : Fin 3 → E := fun i => finBasis ℝ E (Fin.cast hE i)
  set g : M → ℝ → E → ℂ := fun c t y =>
    w c y • formInChartB I c (Manifold.extDeriv I (transgressionForm A t)) y b
  have hgc : ∀ c, ContinuousOn (fun p : ℝ × E => g c p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt I c).target) := fun c =>
    (((hwc c).comp continuous_snd.continuousOn fun p hp => hp.2)).smul
      (continuousOn_extDeriv_transgressionForm hA hflat c b)
  have hgi : ∀ c, Integrable (Function.uncurry (g c))
      ((volume.restrict (uIoc (0 : ℝ) 1)).prod ((finBasis ℝ E).addHaar.restrict (K c))) := by
    intro c
    rw [Measure.prod_restrict, ← IntegrableOn, uIoc_of_le zero_le_one]
    exact (((hgc c).mono (prod_mono le_rfl (hK c).2)).integrableOn_compact
      (isCompact_Icc.prod (hK c).1)).mono_set (prod_mono Ioc_subset_Icc_self le_rfl)
  have hswap : ∀ c, ∫ t in (0 : ℝ)..1, ∫ y in K c, g c t y ∂(finBasis ℝ E).addHaar =
      ∫ y in K c, (∫ t in (0 : ℝ)..1, g c t y) ∂(finBasis ℝ E).addHaar :=
    fun c => (intervalIntegral_integral_swap (hgi c))
  have hftc : ∀ c, ∀ y ∈ (extChartAt I c).target, ∫ t in (0 : ℝ)..1, g c t y =
      w c y • formInChartB I c (chernSimons.form (A ⟨0, by simp⟩)) y b -
        w c y • formInChartB I c (chernSimons.form (A ⟨1, by simp⟩)) y b := by
    intro c y hy
    have hp : ∀ r (hr : r ∈ Icc (0 : ℝ) 1), projIcc 0 1 zero_le_one r = ⟨r, hr⟩ := fun r hr =>
      projIcc_of_mem _ hr
    rw [← hp 0, ← hp 1, formInChart_chernSimonsForm hy, formInChart_chernSimonsForm hy]
    have hd : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun r => -(w c y •
        csDensity (traceCLM n) (familyInChart A c) (extChartAt I c).target (r, y) b))
        (g c r y) (Icc 0 1) r := by
      intro r hr
      refine (((hasDerivWithinAt_chernSimonsForm hA hflat hr hy b).const_smul (w c y)).neg
        ).congr_deriv ?_
      simp [g]
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one
      (fun r hr => (hd r hr).continuousWithinAt)
      (fun r hr => ((hd r (Ioo_subset_Icc_self hr)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGT_of_mem (Ioo_subset_Ico_self hr)))) ?_]
    · abel
    · exact ((hgc c).comp (continuousOn_id.prodMk continuousOn_const)
        fun r hr => ⟨by rwa [uIcc_of_le zero_le_one] at hr, hy⟩).intervalIntegrable
  have hiω : ∀ c (t : Icc (0 : ℝ) 1), IntegrableOn
      (fun y => w c y • formInChartB I c (chernSimons.form (A t)) y b)
      (K c) (finBasis ℝ E).addHaar := by
    intro c t
    have h1 : ContinuousOn (fun y => w c y • formInChartB I c (chernSimons.form (A t)) y b)
        (extChartAt I c).target := by
      refine (hwc c).smul ((((contDiffOn_csDensity_familyInChart hA c b).continuousOn).comp
        (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨t.2, hy⟩).congr fun y hy => ?_)
      have ht : A t = A (projIcc 0 1 zero_le_one (t : ℝ)) := by rw [projIcc_val]
      rw [ht, formInChart_chernSimonsForm hy]
      rfl
    exact (h1.mono (hK c).2).integrableOn_compact (hK c).1
  have hsum : ∫ t in (0 : ℝ)..1,
      Manifold.integral I o (Manifold.extDeriv I (transgressionForm A t)) =
      Manifold.integral I o (chernSimons.form (A ⟨0, by simp⟩)) -
        Manifold.integral I o (chernSimons.form (A ⟨1, by simp⟩)) := by
    simp only [hint]
    rw [intervalIntegral.integral_finsetSum fun c _ => ?_, ← Finset.sum_sub_distrib]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [hswap c, setIntegral_congr_fun (hK c).1.measurableSet
        fun y hy => hftc c y ((hK c).2 hy), integral_sub (hiω c _) (hiω c _)]
    · exact intervalIntegrable_iff.2 (hgi c).integral_prod_left
  rw [hsum, chernSimons, chernSimons]
  ring

end Gauge
