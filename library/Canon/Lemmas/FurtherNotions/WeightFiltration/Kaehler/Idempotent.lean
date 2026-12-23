/-
The metric induced by an immersion, and the Kähler metric of a holomorphic family of idempotents.
-/
import Canon.Lemmas.Manifold.BilinearFormSection
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.Structure
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Kähler metrics from families of idempotents

An immersion of a manifold in a vector space with a bilinear form that is positive on the tangent
spaces induces a metric.  For a family of idempotents of an algebra with a trace, whose derivative
is complex linear on the images, this metric is a Kähler metric.  For the orthogonal projectors of
the points of a Grassmannian it is the Fubini–Study metric.

## Main definitions

* `FurtherNotions.WeightFiltration.modelDeriv f x`: the derivative of `f` on the model space.
* `FurtherNotions.WeightFiltration.inducedMetric`: the metric induced by an immersion.

## Main results

* `FurtherNotions.WeightFiltration.isKahler_inducedMetric`: the metric of a family of idempotents.
-/

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.WeightFiltration

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

section Induced

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F}

/-- The derivative at `x` of a map to a vector space, on the model space. -/
def modelDeriv (f : M → F) (x : M) : EuclideanSpace ℝ (Fin n) →L[ℝ] F :=
  fderiv ℝ (f ∘ (extChartAt (𝓡 n) x).symm) (extChartAt (𝓡 n) x x)

variable [IsManifold (𝓡 n) ∞ M]

/-- A smooth map read in a chart is smooth. -/
theorem contDiffOn_comp_extChartAt_symm (hf : ContMDiff (𝓡 n) 𝓘(ℝ, F) ∞ f) (c : M) :
    ContDiffOn ℝ ∞ (f ∘ (extChartAt (𝓡 n) c).symm) (extChartAt (𝓡 n) c).target :=
  (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn

/-- The derivative of a map read in a chart. -/
theorem fderiv_comp_extChartAt_symm (hf : ContMDiff (𝓡 n) 𝓘(ℝ, F) ∞ f) (c : M)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ (extChartAt (𝓡 n) c).target)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (f ∘ (extChartAt (𝓡 n) c).symm) z v =
      modelDeriv f ((extChartAt (𝓡 n) c).symm z)
        (tangentCoordChange (𝓡 n) c ((extChartAt (𝓡 n) c).symm z)
          ((extChartAt (𝓡 n) c).symm z) v) := by
  set y := (extChartAt (𝓡 n) c).symm z with hy
  have hzy : extChartAt (𝓡 n) c y = z := (extChartAt (𝓡 n) c).right_inv hz
  have hcy : DifferentiableAt ℝ (extChartAt (𝓡 n) y ∘ (extChartAt (𝓡 n) c).symm) z := by
    have := contDiffWithinAt_ext_coord_change (I := 𝓡 n) (n := ∞) y c (y := z) (by
      rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
      exact ⟨hz, mem_extChartAt_source y⟩)
    rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at this
    exact this.differentiableAt (by simp)
  have hfy : DifferentiableAt ℝ (f ∘ (extChartAt (𝓡 n) y).symm) (extChartAt (𝓡 n) y y) :=
    ((contDiffOn_comp_extChartAt_symm hf y).contDiffAt
      ((isOpen_extChartAt_target y).mem_nhds (mem_extChartAt_target y))).differentiableAt (by simp)
  have hev : f ∘ (extChartAt (𝓡 n) c).symm =ᶠ[𝓝 z] (f ∘ (extChartAt (𝓡 n) y).symm) ∘
      (extChartAt (𝓡 n) y ∘ (extChartAt (𝓡 n) c).symm) := by
    have h1 : (extChartAt (𝓡 n) c).symm ⁻¹' (extChartAt (𝓡 n) y).source ∈ 𝓝 z :=
      (continuousAt_extChartAt_symm'' hz).preimage_mem_nhds (extChartAt_source_mem_nhds y)
    filter_upwards [h1] with w hw
    simp only [Function.comp_apply, (extChartAt (𝓡 n) y).left_inv hw]
  rw [hev.fderiv_eq, fderiv_comp z (by exact hfy) hcy, ContinuousLinearMap.comp_apply,
    tangentCoordChange_def, hzy, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  rfl

variable (B : F →L[ℝ] F →L[ℝ] ℝ)

/-- The form `B (df u, df v)` in a chart depends smoothly on the point. -/
private theorem contDiffOn_bilinearComp_fderiv (hf : ContMDiff (𝓡 n) 𝓘(ℝ, F) ∞ f) (c : M) :
    ContDiffOn ℝ ∞ (fun z => B.bilinearComp
      (fderiv ℝ (f ∘ (extChartAt (𝓡 n) c).symm) z) (fderiv ℝ (f ∘ (extChartAt (𝓡 n) c).symm) z))
      (extChartAt (𝓡 n) c).target := by
  have h := (contDiffOn_comp_extChartAt_symm hf c).fderiv_of_isOpen (m := ∞)
    (isOpen_extChartAt_target c) (by simp)
  have hflip : ContDiff ℝ ∞ fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] F →L[ℝ] ℝ => A.flip :=
    (ContinuousLinearMap.flipₗᵢ ℝ (EuclideanSpace ℝ (Fin n)) F ℝ).contDiff
  have hflip' : ContDiff ℝ ∞ fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)
      →L[ℝ] ℝ => A.flip :=
    (ContinuousLinearMap.flipₗᵢ ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ).contDiff
  exact hflip'.comp_contDiffOn ((hflip.comp_contDiffOn (contDiffOn_const.clm_comp h)).clm_comp h)

set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The induced inner products are smooth. -/
private theorem contMDiff_induced (hf : ContMDiff (𝓡 n) 𝓘(ℝ, F) ∞ f) :
    ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)
      →L[ℝ] ℝ)) ∞ fun y : M =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ) y
        (B.bilinearComp (modelDeriv (n := n) f y) (modelDeriv (n := n) f y) :) := by
  intro c
  rw [contMDiffAt_section]
  have hG := ((contDiffOn_bilinearComp_fderiv B hf c).contDiffAt
    ((isOpen_extChartAt_target c).mem_nhds (mem_extChartAt_target c))).contMDiffAt.comp c
      contMDiffAt_extChartAt
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (EuclideanSpace ℝ (Fin n)) c).open_source.mem_nhds
    (mem_chart_source _ c)] with y hy
  have hy' : y ∈ (extChartAt (𝓡 n) c).source := by rwa [extChartAt_source]
  ext v w
  have key : ∀ v, fderiv ℝ (f ∘ (extChartAt (𝓡 n) c).symm) (extChartAt (𝓡 n) c y) v =
      modelDeriv f y
        ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) c).symmL ℝ y v) :=
    fun v => by
      rw [fderiv_comp_extChartAt_symm hf c ((extChartAt (𝓡 n) c).map_source hy'),
        (extChartAt (𝓡 n) c).left_inv hy', TangentBundle.symmL_trivializationAt_eq_core hy]
      rfl
  refine Eq.trans ?_ (congrArg₂ (fun a b => B a b) (key v) (key w)).symm
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    Trivialization.linearMapAt_apply, TangentSpace, hy]

/-- **The metric induced by an immersion** `f` in a vector space with a symmetric bilinear form
that is positive on the tangent spaces of the image. -/
def inducedMetric (hf : ContMDiff (𝓡 n) 𝓘(ℝ, F) ∞ f) (hB : ∀ a b, B a b = B b a)
    (hpos : ∀ (x : M) (v : EuclideanSpace ℝ (Fin n)), v ≠ 0 →
      0 < B (modelDeriv f x v) (modelDeriv f x v)) :
    ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x) where
  inner x := (B.bilinearComp (modelDeriv (n := n) f x) (modelDeriv (n := n) f x) :)
  symm _ _ _ := hB _ _
  pos x v hv := hpos x v hv
  isVonNBounded x := isVonNBounded_setOf_posDef_lt_one (F := EuclideanSpace ℝ (Fin n))
    (B.bilinearComp (modelDeriv f x) (modelDeriv f x)) (hpos x)
  contMDiff := contMDiff_induced B hf

variable {B} {hf : ContMDiff (𝓡 n) 𝓘(ℝ, F) ∞ f} {hB : ∀ a b, B a b = B b a}
    {hpos : ∀ (x : M) (v : EuclideanSpace ℝ (Fin n)), v ≠ 0 →
      0 < B (modelDeriv f x v) (modelDeriv f x v)}

/-- The induced metric in a chart. -/
theorem chartMetric_inducedMetric (c : M) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ (extChartAt (𝓡 n) c).target) :
    leviCivita.chartMetric (inducedMetric B hf hB hpos) c z =
      B.bilinearComp (fderiv ℝ (f ∘ (extChartAt (𝓡 n) c).symm) z)
        (fderiv ℝ (f ∘ (extChartAt (𝓡 n) c).symm) z) := by
  ext u v
  exact (congrArg₂ (fun a b => B a b) (fderiv_comp_extChartAt_symm hf c hz u)
    (fderiv_comp_extChartAt_symm hf c hz v)).symm

end Induced

section Idempotent

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- The form `τ (a b)` of a functional `τ` on an algebra. -/
def traceForm (τ : 𝔸 →L[ℝ] ℝ) : 𝔸 →L[ℝ] 𝔸 →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ 𝔸 𝔸 ℝ τ).comp (ContinuousLinearMap.mul ℝ 𝔸)

variable {τ : 𝔸 →L[ℝ] ℝ} {p a b c : 𝔸}

/-- The trace form of two elements is the value of the functional at their product. -/
theorem traceForm_apply : traceForm τ a b = τ (a * b) := rfl

/-- The trace of a product of three tangent vectors at an idempotent is zero. -/
theorem trace_mul_mul_eq_zero (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hp : p * p = p)
    (ha : a * p + p * a = a) (hb : b * p + p * b = b) (hc : c * p + p * c = c) :
    τ (a * b * c) = 0 := by
  have key : ∀ q : 𝔸, q * q = q → q * (a * b * c) * q = 0 → τ (a * b * c * q) = 0 :=
    fun q hq h => by
      rw [show a * b * c * q = a * b * c * q * q by rw [mul_assoc _ q q, hq], hτ, ← mul_assoc, h,
        map_zero]
  have h1 := key p hp (by
    linear_combination (norm := noncomm_ring) p * a * b * hc - p * a * hb * c + p * ha * b * c
      - hp * a * b * c)
  have h2 := key (1 - p) (IsIdempotentElem.one_sub hp) (by
    linear_combination (norm := noncomm_ring) -(1 - p) * a * b * hc + (1 - p) * a * hb * c -
      (1 - p) * ha * b * c - hp * a * b * c)
  rw [mul_sub, mul_one, map_sub, h1, sub_zero] at h2
  exact h2

variable [IsManifold (𝓡 n) ∞ M] {P : M → 𝔸}
  {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}

/-- The derivative of a family of idempotents in a chart. -/
theorem fderiv_mul_add_eq (hP : ContMDiff (𝓡 n) 𝓘(ℝ, 𝔸) ∞ P) (hPP : ∀ x, P x * P x = P x) (c : M)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ (extChartAt (𝓡 n) c).target)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (P ∘ (extChartAt (𝓡 n) c).symm) z v * P ((extChartAt (𝓡 n) c).symm z) +
        P ((extChartAt (𝓡 n) c).symm z) * fderiv ℝ (P ∘ (extChartAt (𝓡 n) c).symm) z v =
      fderiv ℝ (P ∘ (extChartAt (𝓡 n) c).symm) z v := by
  have hd := (((contDiffOn_comp_extChartAt_symm hP c).contDiffAt
    ((isOpen_extChartAt_target c).mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have h1 := hd.mul' hd
  have h2 : (P ∘ (extChartAt (𝓡 n) c).symm) * (P ∘ (extChartAt (𝓡 n) c).symm) =
      P ∘ (extChartAt (𝓡 n) c).symm := funext fun z => hPP _
  rw [h2] at h1
  have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] 𝔸 => L v) (h1.unique hd)
  simpa [add_comm] using h3

/-- **The metric of a holomorphic family of idempotents is a Kähler metric.** -/
theorem isKahler_inducedMetric (hJ : ∀ v, J (J v) = -v)
    (hM : CommutesWithCharts J M) (hP : ContMDiff (𝓡 n) 𝓘(ℝ, 𝔸) ∞ P) (hPP : ∀ x, P x * P x = P x)
    (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hl : ∀ (x : M) (v : EuclideanSpace ℝ (Fin n)), P x * modelDeriv P x (J v) =
      Complex.I • (P x * modelDeriv P x v))
    (hr : ∀ (x : M) (v : EuclideanSpace ℝ (Fin n)), modelDeriv P x (J v) * P x =
      -Complex.I • (modelDeriv P x v * P x))
    (hpos : ∀ (x : M) (v : EuclideanSpace ℝ (Fin n)), v ≠ 0 →
      0 < traceForm τ (modelDeriv P x v) (modelDeriv P x v)) :
    IsKahler J (inducedMetric (traceForm τ) hP hτ hpos) := by
  have hadd : ∀ (x : M) (v : EuclideanSpace ℝ (Fin n)), modelDeriv P x v * P x +
      P x * modelDeriv P x v = modelDeriv P x v := fun x v => by
    have h := fderiv_mul_add_eq hP hPP x (mem_extChartAt_target x) v
    rwa [extChartAt_to_inv] at h
  have hrot : ∀ (x : M) (v : EuclideanSpace ℝ (Fin n)), modelDeriv P x (J v) =
      Complex.I • (P x * modelDeriv P x v - modelDeriv P x v * P x) := fun x v => by
    rw [← hadd x (J v), hl, hr, smul_sub, neg_smul]
    abel
  refine ⟨hJ, hM, fun x u v => ?_, fun c u v w => ?_⟩
  · show τ (modelDeriv P x (J u) * modelDeriv P x (J v)) = τ (modelDeriv P x u * modelDeriv P x v)
    have ha := hadd x u
    have hb := hadd x v
    have hp := hPP x
    rw [hrot, hrot]
    set a := modelDeriv P x u
    set b := modelDeriv P x v
    set p := P x
    have h1 : Complex.I • (p * a - a * p) * Complex.I • (p * b - b * p) =
        p * (a * b) * p + a * p * b := by
      rw [smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul]
      linear_combination (norm := noncomm_ring) -p * ha * b + hp * a * b - a * p * hb + a * hp * b +
        a * hp * b
    have h2 : τ (p * (a * b) * p) = τ (p * (a * b)) := by rw [hτ, ← mul_assoc, hp]
    rw [h1, map_add, h2, ← map_add]
    exact congrArg τ (by linear_combination (norm := noncomm_ring) ha * b)
  · have hz₀ := mem_extChartAt_target (I := 𝓡 n) c
    set z₀ := extChartAt (𝓡 n) c c
    set p := P ∘ (extChartAt (𝓡 n) c).symm with hp
    have hpd : ContDiffAt ℝ ∞ p z₀ := (contDiffOn_comp_extChartAt_symm hP c).contDiffAt
      ((isOpen_extChartAt_target c).mem_nhds hz₀)
    set G := leviCivita.chartMetric (inducedMetric (traceForm τ) hP hτ hpos) c
    let σ : 𝔸 →L[ℝ] ℝ := τ.comp ((Complex.I • ContinuousLinearMap.id ℂ 𝔸).restrictScalars ℝ)
    have hσ : ∀ a b, σ (a * b) = σ (b * a) := fun a b => by
      show τ (Complex.I • (a * b)) = τ (Complex.I • (b * a))
      rw [← smul_mul_assoc, hτ, mul_smul_comm]
    have hGd : DifferentiableAt ℝ G z₀ :=
      (((contDiffOn_bilinearComp_fderiv (traceForm τ) hP c).congr fun z hz =>
        chartMetric_inducedMetric c hz).contDiffAt
          ((isOpen_extChartAt_target c).mem_nhds hz₀)).differentiableAt (by simp)
    have hG : ∀ v w : EuclideanSpace ℝ (Fin n), (fun z => G z (J v) w) =ᶠ[𝓝 z₀]
        fun z => σ (p z * (fderiv ℝ p z v * fderiv ℝ p z w - fderiv ℝ p z w * fderiv ℝ p z v)) :=
      fun v w => by
        filter_upwards [(isOpen_extChartAt_target c).mem_nhds hz₀] with z hz
        have h1 : fderiv ℝ p z (J v) =
            Complex.I • (p z * fderiv ℝ p z v - fderiv ℝ p z v * p z) := by
          rw [fderiv_comp_extChartAt_symm hP c hz, fderiv_comp_extChartAt_symm hP c hz,
            hM c _ _ ((extChartAt (𝓡 n) c).map_target hz) (mem_extChartAt_source _), hrot]
          rfl
        rw [show G z = _ from chartMetric_inducedMetric c hz]
        show τ (fderiv ℝ p z (J v) * fderiv ℝ p z w) = _
        rw [h1, smul_mul_assoc]
        show σ ((p z * fderiv ℝ p z v - fderiv ℝ p z v * p z) * fderiv ℝ p z w) = _
        rw [sub_mul, map_sub, mul_sub, map_sub, mul_assoc, mul_assoc, hσ (fderiv ℝ p z v),
          mul_assoc]
    have hsymm : ∀ u v, fderiv ℝ (fderiv ℝ p) z₀ u v = fderiv ℝ (fderiv ℝ p) z₀ v u :=
      hpd.isSymmSndFDerivAt (by simpa using ENat.LEInfty.out)
    have hp1 : HasFDerivAt p (fderiv ℝ p z₀) z₀ := (hpd.differentiableAt (by simp)).hasFDerivAt
    have hp2 : ∀ v, HasFDerivAt (fun z => fderiv ℝ p z v) ((fderiv ℝ (fderiv ℝ p) z₀).flip v) z₀ :=
      fun v => ((ContinuousLinearMap.apply ℝ 𝔸 v).hasFDerivAt).comp z₀
        ((hpd.fderiv_right (m := 1) (by simpa [one_add_one_eq_two] using
          ENat.LEInfty.out)).differentiableAt one_ne_zero).hasFDerivAt
    have hder : ∀ u v w : EuclideanSpace ℝ (Fin n), fderiv ℝ G z₀ u (J v) w =
        σ (fderiv ℝ p z₀ u * fderiv ℝ p z₀ v * fderiv ℝ p z₀ w) -
          σ (fderiv ℝ p z₀ u * fderiv ℝ p z₀ w * fderiv ℝ p z₀ v) +
        σ (p z₀ * (fderiv ℝ (fderiv ℝ p) z₀ u v * fderiv ℝ p z₀ w +
          fderiv ℝ p z₀ v * fderiv ℝ (fderiv ℝ p) z₀ u w -
          fderiv ℝ (fderiv ℝ p) z₀ u w * fderiv ℝ p z₀ v -
          fderiv ℝ p z₀ w * fderiv ℝ (fderiv ℝ p) z₀ u v)) := fun u v w => by
      have h1 : fderiv ℝ G z₀ u (J v) w = fderiv ℝ (fun z => G z (J v) w) z₀ u := by
        have := ((ContinuousLinearMap.apply ℝ ℝ w).comp
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (J v))).hasFDerivAt.comp
            z₀ hGd.hasFDerivAt
        exact (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L u) this.fderiv).symm
      have h2 := hp1.mul' (((hp2 v).mul' (hp2 w)).sub ((hp2 w).mul' (hp2 v)))
      have h3 := σ.hasFDerivAt.comp z₀ h2
      rw [h1, (hG v w).fderiv_eq, ← map_sub, ← map_add]
      refine (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L u) h3.fderiv).trans ?_
      refine congrArg σ ?_
      simp
      noncomm_ring
    have h0 : ∀ u v w, σ (fderiv ℝ p z₀ u * fderiv ℝ p z₀ v * fderiv ℝ p z₀ w) = 0 :=
      fun u v w => trace_mul_mul_eq_zero hσ (hPP _) (fderiv_mul_add_eq hP hPP c hz₀ u)
        (fderiv_mul_add_eq hP hPP c hz₀ v) (fderiv_mul_add_eq hP hPP c hz₀ w)
    simp only [hder, h0, sub_zero, zero_add]
    rw [← map_add, ← map_add, hsymm v u, hsymm w u, hsymm w v, ← map_zero σ]
    exact congrArg σ (by noncomm_ring)

end Idempotent

end FurtherNotions.WeightFiltration

end
