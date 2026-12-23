/-
Families of Riemannian metrics on an orbifold as smooth maps to the space of bounded functions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.MovingMetric
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Perturbation
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.FieldFamily

/-!
# Families of metrics as smooth maps

Let a smooth family of Riemannian metrics on an orbifold be constant off a compact set.  Then the
matrices of the metrics are smooth maps of the parameter to the space of bounded functions.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsSmoothFamily.isFieldFamily_componentMap`: the change of
  the components of one-forms.
* `FurtherProofs.Orbifold.MetricFrame.IsSmoothFamily.exists_contDiff_apply`: the entries of the
  matrices.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame.IsSmoothFamily

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {G : P → T.Stretch} {K : Set X}

/-- The changes of the components of one-forms are a smooth family of fields. -/
theorem isFieldFamily_componentMap (hG : IsSmoothFamily G) (hK : IsCompact K)
    (h : ∀ s, ∀ x ∉ K, (G s).toFun x = 1) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (F : MetricBundle T V) :
    F.forms.IsFieldFamily F.forms K fun s x => (G s).componentMap V x - .id ℝ _ where
  isCompact := hK
  eq_zero s x hx := ContinuousLinearMap.ext fun a =>
    sub_eq_zero.2 (((G s).componentMap_apply (fun _ => a) x).trans
      ((G s).components_of_eq_one _ (h s x hx)))
  isSmoothFamily_cover {w} hw :=
    ((InstantonKnot.MetricFrame.IsSmoothFamily.isSmoothFamily_components (F := F.cover) hG
      hw.isSmoothFamily).sub hw.isSmoothFamily).congr fun s _ y =>
        congrArg (· - w y) ((G s).cover.componentMap_apply w y)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [FiniteDimensional ℝ P]

/-- **The matrices of a smooth family of metrics** are smooth maps of the parameter to the space of
bounded functions. -/
theorem exists_contDiff_apply (hG : IsSmoothFamily G) (hK : IsCompact K)
    (h : ∀ s, ∀ x ∉ K, (G s).toFun x = 1) (i j : Fin n) : ∃ u : P → Lp ℝ ∞ μ, ContDiff ℝ ∞ u ∧
      ∀ s, u s =ᵐ[μ] fun x => (G s).toFun x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  obtain ⟨a, ha, h1⟩ := (hG.isFieldFamily_componentMap hK h
    (MetricBundle.trivial T ℝ)).exists_contDiff_lpTop μ
  let e : PiLp 2 fun _ : Fin n => ℝ := PiLp.single 2 j 1
  let L : ((PiLp 2 fun _ : Fin n => ℝ) →L[ℝ] PiLp 2 fun _ : Fin n => ℝ) →L[ℝ] ℝ :=
    PiLp.proj 2 (fun _ : Fin n => ℝ) i ∘L ContinuousLinearMap.apply ℝ _ e
  refine ⟨fun s => L.compLpL ∞ μ (a s), (L.compLpL ∞ μ).contDiff.comp ha, fun s => ?_⟩
  filter_upwards [L.coeFn_compLpL (a s), h1 s] with x h2 h3
  have h4 := congrArg (fun v : PiLp 2 fun _ : Fin n => ℝ => v i)
    ((G s).componentMap_apply (fun _ => e) x)
  simp only [(G s).components_apply, e, PiLp.single_apply] at h4
  rw [h2, h3]
  simp [L, e, h4, Matrix.one_apply]

/-- Products of two entries of the matrices. -/
theorem exists_contDiff_mul (hG : IsSmoothFamily G) (hK : IsCompact K)
    (h : ∀ s, ∀ x ∉ K, (G s).toFun x = 1) (i j k l : Fin n) : ∃ u : P → Lp ℝ ∞ μ,
      ContDiff ℝ ∞ u ∧ ∀ s, u s =ᵐ[μ] fun x => (G s).toFun x i k * (G s).toFun x j l -
        (1 : Matrix (Fin n) (Fin n) ℝ) i k * (1 : Matrix (Fin n) (Fin n) ℝ) j l := by
  obtain ⟨u, hu, hu'⟩ := hG.exists_contDiff_apply (μ := μ) hK h i k
  obtain ⟨v, hv, hv'⟩ := hG.exists_contDiff_apply (μ := μ) hK h j l
  set a := (1 : Matrix (Fin n) (Fin n) ℝ) i k
  set b := (1 : Matrix (Fin n) (Fin n) ℝ) j l
  let L := (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ ∞ ∞
  refine ⟨fun s => L (u s) (v s) + (a • v s + b • u s), ((L.contDiff.comp hu).clm_apply hv).add
    ((hv.const_smul a).add (hu.const_smul b)), fun s => ?_⟩
  filter_upwards [Lp.coeFn_add (L (u s) (v s)) (a • v s + b • u s),
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := ∞) (u s) (v s),
    Lp.coeFn_add (a • v s) (b • u s), Lp.coeFn_smul a (v s), Lp.coeFn_smul b (u s), hu' s, hv' s]
    with x h1 h2 h3 h4 h5 h6 h7
  have h8 : L (u s) (v s) x = u s x * v s x := h2
  rw [h1, Pi.add_apply, h8, h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, h6, h7]
  simp only [smul_eq_mul]
  ring

end FurtherProofs.Orbifold.MetricFrame.IsSmoothFamily
