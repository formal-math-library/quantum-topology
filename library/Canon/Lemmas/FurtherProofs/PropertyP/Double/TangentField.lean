/-
Smooth fields on a level set from tangent fields of the manifold around it.
-/
import Canon.Lemmas.Manifold.RegularLevelTube.LevelSet
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Tangent fields on a level set

A smooth field of a manifold along which the functions of a regular zero set do not change is the
image of a smooth field of the zero set.

## Main results

* `Manifold.IsRegularZeroSet.exists_tangentField`
-/

open scoped Manifold ContDiff Topology
open Set Function Module

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {j k : ℕ} {f : Fin j → M → ℝ}

namespace ZeroSetChart

variable {p : zeroSet f} (d : ZeroSetChart I k f p)

/-- The projection to the zero set in a chart. -/
def retraction (x : M) : zeroSet f := d.chartInv (d.toFlat x).2

/-- The points with a projection. -/
def retractionDomain : Set M :=
  d.toFlat.source ∩ d.toFlat ⁻¹' {q | ((0 : Fin j → ℝ), q.2) ∈ d.toFlat.target}

/-- The points with a projection form an open set. -/
theorem isOpen_retractionDomain : IsOpen d.retractionDomain :=
  d.toFlat.contMDiffOn.continuousOn.isOpen_inter_preimage d.toFlat.open_source
    (d.toFlat.open_target.preimage (by fun_prop))

/-- The points of the zero set in the chart have a projection. -/
theorem mem_retractionDomain {z : zeroSet f} (hz : (z : M) ∈ d.toFlat.source) :
    (z : M) ∈ d.retractionDomain :=
  ⟨hz, by
    show ((0 : Fin j → ℝ), (d.toFlat z.1).2) ∈ d.toFlat.target
    rw [← d.eq_zero_prod hz]
    exact d.toFlat.map_source hz⟩

/-- The projection fixes the points of the zero set. -/
theorem retraction_val {z : zeroSet f} (hz : (z : M) ∈ d.toFlat.source) : d.retraction z = z :=
  d.chart.left_inv hz

/-- The projection and its inclusion, in the chart. -/
theorem val_retraction {x : M} (hx : x ∈ d.retractionDomain) :
    (d.retraction x : M) = d.toFlat.symm (0, (d.toFlat x).2) :=
  d.chartInv_val hx.2

/-- A vector that the functions do not see is the image of its projection. -/
theorem mfderiv_val_retraction {x : M} (hx : x ∈ d.retractionDomain) (hx0 : x ∈ zeroSet f)
    {v : TangentSpace I x} (hv : ∀ l, mfderiv I 𝓘(ℝ, ℝ) (f l) x v = 0) :
    mfderiv I I (fun y => (d.retraction y : M)) x v = v := by
  let L : (Fin j → ℝ) × EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin j → ℝ) × EuclideanSpace ℝ (Fin k) :=
    (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have hΦ := (d.toFlat.mdifferentiableAt (by simp) hx.1).hasMFDerivAt
  have hflat : L (d.toFlat x) = d.toFlat x := (d.eq_zero_prod (z := ⟨x, hx0⟩) hx.1).symm
  have hΨ := (d.toFlat.symm.mdifferentiableAt (by simp) (d.toFlat.map_source hx.1)).hasMFDerivAt
  have hid := (hΨ.comp x hΦ).congr_of_eventuallyEq (f₁ := id) (by
    filter_upwards [d.toFlat.open_source.mem_nhds hx.1] with y hy
    exact (d.toFlat.left_inv hy).symm)
  have h1 : ∀ w : TangentSpace I x, mfderiv 𝓘(ℝ, (Fin j → ℝ) × EuclideanSpace ℝ (Fin k)) I
      d.toFlat.symm (d.toFlat x) (mfderiv I 𝓘(ℝ, (Fin j → ℝ) × EuclideanSpace ℝ (Fin k))
        d.toFlat x w) = w := fun w => by
    have := hid.mfderiv
    rw [mfderiv_id] at this
    exact (DFunLike.congr_fun this w).symm
  have h2 : HasMFDerivAt 𝓘(ℝ, (Fin j → ℝ) × EuclideanSpace ℝ (Fin k)) I d.toFlat.symm
      (L (d.toFlat x)) (mfderiv 𝓘(ℝ, (Fin j → ℝ) × EuclideanSpace ℝ (Fin k)) I
        d.toFlat.symm (d.toFlat x)) := by
    rw [hflat]
    exact hΨ
  have h3 := ((h2.comp x (L.hasMFDerivAt.comp x hΦ)).congr_of_eventuallyEq
    (f₁ := fun y => (d.retraction y : M)) (by
      filter_upwards [d.isOpen_retractionDomain.mem_nhds hx] with y hy
      exact d.val_retraction hy)).mfderiv
  let A : E →L[ℝ] (Fin j → ℝ) × EuclideanSpace ℝ (Fin k) :=
    mfderiv I 𝓘(ℝ, (Fin j → ℝ) × EuclideanSpace ℝ (Fin k)) d.toFlat x
  have h4 : L (A v) = A v := by
    refine Prod.ext (funext fun l => ?_) rfl
    have h5 := ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin j => ℝ) l).comp
      (ContinuousLinearMap.fst ℝ (Fin j → ℝ) (EuclideanSpace ℝ (Fin k)))).hasMFDerivAt
        (x := d.toFlat x)).comp x hΦ).congr_of_eventuallyEq (f₁ := f l) (by
        filter_upwards [d.toFlat.open_source.mem_nhds hx.1] with y hy
        exact (congrFun (d.fst_eq y hy) l).symm)
    have h6 := hv l
    rw [h5.mfderiv] at h6
    exact h6.symm
  rw [h3]
  refine Eq.trans ?_ (h1 v)
  exact congrArg (mfderiv 𝓘(ℝ, (Fin j → ℝ) × EuclideanSpace ℝ (Fin k)) I
    d.toFlat.symm (d.toFlat x)) h4

end ZeroSetChart

namespace IsRegularZeroSet

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] (h : IsRegularZeroSet I k f)
include h

/-- The projection to the zero set is smooth. -/
theorem contMDiffOn_retraction {p : zeroSet f} (d : ZeroSetChart I k f p) :
    letI := h.chartedSpace; ContMDiffOn I (𝓡 k) ∞ d.retraction d.retractionDomain :=
  h.contMDiffOn_of_comp_val
    ((d.toFlat.contMDiffOn_invFun.comp (((contDiff_prodMk_right (0 : Fin j → ℝ)).comp
      contDiff_snd).contMDiff.comp_contMDiffOn (d.toFlat.contMDiffOn.mono inter_subset_left))
        fun _ hx => hx.2).congr fun _ hx => d.val_retraction hx)

/-- A smooth field along which the functions do not change at their common zeros is there the image
of a smooth field of the zero set. -/
theorem exists_tangentField {Z : (x : M) → TangentSpace I x}
    (hZ : ContMDiff I I.tangent ∞ fun x => (⟨x, Z x⟩ : TangentBundle I M))
    (hZ0 : ∀ x ∈ zeroSet f, ∀ l, mfderiv I 𝓘(ℝ, ℝ) (f l) x (Z x) = 0) :
    letI := h.chartedSpace
    haveI := h.isManifold
    ∃ X : (x : zeroSet f) → TangentSpace (𝓡 k) x,
      ContMDiff (𝓡 k) (𝓡 k).tangent ∞
        (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 k) (zeroSet f))) ∧
      ∀ x : zeroSet f, mfderiv (𝓡 k) I (Subtype.val : zeroSet f → M) x (X x) = Z x := by
  let _ := h.chartedSpace
  have := h.isManifold
  have hval : ∀ x, MDifferentiableAt (𝓡 k) I (Subtype.val : zeroSet f → M) x := fun x =>
    h.contMDiff_val.mdifferentiableAt (by simp)
  have hr : ∀ {p : zeroSet f} (d : ZeroSetChart I k f p) {x : zeroSet f}, x.1 ∈ d.toFlat.source →
      MDifferentiableAt I (𝓡 k) d.retraction x.1 := fun d x hx =>
    ((h.contMDiffOn_retraction d).contMDiffAt
      (d.isOpen_retractionDomain.mem_nhds (d.mem_retractionDomain hx))).mdifferentiableAt (by simp)
  have hleft : ∀ {p : zeroSet f} (d : ZeroSetChart I k f p) {x : zeroSet f},
      x.1 ∈ d.toFlat.source → mfderiv (𝓡 k) I (Subtype.val : zeroSet f → M) x
        (mfderiv I (𝓡 k) d.retraction x.1 (Z x.1)) = Z x.1 := fun d x hx => by
    have h1 := d.mfderiv_val_retraction (d.mem_retractionDomain hx) x.2 (hZ0 _ x.2)
    have h2 : HasMFDerivAt (𝓡 k) I (Subtype.val : zeroSet f → M) (d.retraction x.1)
        (mfderiv (𝓡 k) I (Subtype.val : zeroSet f → M) x) := by
      rw [d.retraction_val hx]
      exact (hval x).hasMFDerivAt
    have h3 : mfderiv I I (fun y => (d.retraction y : M)) x.1 = _ :=
      (h2.comp x.1 (hr d hx).hasMFDerivAt).mfderiv
    rw [h3] at h1
    exact h1
  let D : ∀ x : zeroSet f, ZeroSetChart I k f x := fun x =>
    Classical.choice (h.nonempty_zeroSetChart x)
  let X : (x : zeroSet f) → TangentSpace (𝓡 k) x := fun x =>
    mfderiv I (𝓡 k) (D x).retraction x.1 (Z x.1)
  have hX : ∀ x, mfderiv (𝓡 k) I (Subtype.val : zeroSet f → M) x (X x) = Z x.1 := fun x =>
    hleft (D x) (D x).mem_source
  refine ⟨X, fun p => ?_, hX⟩
  let d := D p
  have hd : ∀ x : zeroSet f, x.1 ∈ d.toFlat.source →
      mfderiv I (𝓡 k) d.retraction x.1 (Z x.1) = X x := fun x hx => by
    have h1 := ((hr d hx).hasMFDerivAt.comp x (hval x).hasMFDerivAt).congr_of_eventuallyEq
      (f₁ := id) (by
        filter_upwards [(d.toFlat.open_source.preimage continuous_subtype_val).mem_nhds hx]
          with y hy
        exact (d.retraction_val hy).symm)
    have h2 := h1.mfderiv
    rw [mfderiv_id] at h2
    rw [← hX x]
    exact (DFunLike.congr_fun h2 (X x)).symm
  have hU := d.isOpen_retractionDomain
  have h1 : ContMDiffAt (𝓡 k) (𝓡 k).tangent ∞ (fun x : zeroSet f =>
      tangentMapWithin I (𝓡 k) d.retraction d.retractionDomain
        (⟨x.1, Z x.1⟩ : TangentBundle I M)) p := by
    refine ContMDiffAt.comp p (g := tangentMapWithin I (𝓡 k) d.retraction d.retractionDomain)
      (f := fun x : zeroSet f => (⟨x.1, Z x.1⟩ : TangentBundle I M)) ?_
      ((hZ.comp h.contMDiff_val) p)
    exact ((h.contMDiffOn_retraction d).contMDiffOn_tangentMapWithin (m := ∞) (by simp)
      hU.uniqueMDiffOn).contMDiffAt ((hU.preimage (FiberBundle.continuous_proj E _)).mem_nhds
        (d.mem_retractionDomain d.mem_source))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(d.toFlat.open_source.preimage continuous_subtype_val).mem_nhds d.mem_source]
    with x hx
  have hx' := d.mem_retractionDomain hx
  refine Eq.symm ?_
  rw [tangentMapWithin_eq_tangentMap (hU.uniqueMDiffWithinAt hx')
    (hr d hx)]
  exact congrArg₂ (fun (y : zeroSet f) (v : EuclideanSpace ℝ (Fin k)) =>
    (⟨y, v⟩ : TangentBundle (𝓡 k) (zeroSet f))) (d.retraction_val hx) (hd x hx)

end IsRegularZeroSet

end Manifold
