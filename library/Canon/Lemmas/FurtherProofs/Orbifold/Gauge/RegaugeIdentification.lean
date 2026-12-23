/-
A change of the chosen frames of a bundle on a part of a manifold or of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Identification
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Regauge

/-!
# Changes of the chosen frames on a part

If the frames of a manifold or of an orbifold, and the identifications of the fibres of a bundle, do
not change over an open part, then over this part the bundles are identified.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isIdentification_regauge`: manifolds.
* `FurtherProofs.Orbifold.MetricBundle.isIdentification_regauge`: orbifolds.
-/

open scoped Manifold ContDiff Topology MeasureTheory
open Set Filter Manifold

namespace FurtherProofs

/-- Where the frames and the fibres are not changed, the bundles are identified. -/
theorem InstantonKnot.MetricBundle.isIdentification_regauge {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
    {T : InstantonKnot.MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : InstantonKnot.MetricBundle T V} {S : M → Matrix (Fin n) (Fin n) ℝ}
    {hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ}
    {hm : ∀ i j, Measurable[borel M] fun x => S x i j} {U : M → V ≃ₗᵢ[ℝ] V}
    {hU : ∀ k p, @Measurable M V (borel M) (borel V) fun x => F.turn k x ((U x).symm p)} {s : Set M}
    (hs : IsOpen s) (h : ∀ x ∈ s, S x = 1 ∧ U x = .refl ℝ V) :
    F.IsIdentification (F.regauge hS hm U hU) (.ofSet s hs) := by
  have h1 (k l : T.Index) {x : M} (hx : x ∈ s) : F.transition (F.regauge hS hm U hU)
      (.ofSet s hs) k l =ᶠ[𝓝 x] F.transition F (.ofSet s hs) k l := by
    filter_upwards [hs.mem_nhds hx] with y hy
    refine ContinuousLinearMap.ext fun p => ?_
    show F.turn k y ((U y).symm _) = F.turn k y _
    rw [(h y hy).2]
    rfl
  have h2 (f : Fin n → V →ₗ[ℝ] V) (i : Fin n) {x : M} (hx : x ∈ s) : ∑ j, S x i j • f j = f i := by
    simp [(h x hx).1, Matrix.one_apply]
  refine ⟨⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun i x hx => ?_⟩,
    fun {k l x} hx hk hl => (F.contMDiffAt_change hk hl).congr_of_eventuallyEq (h1 k l hx),
    fun {k l x} i p hx hk hl => ?_⟩
  · show mfderiv I I id x (T.frame i x) = ∑ j, S x i j • T.frame j x
    rw [mfderiv_id, (h x hx).1]
    simp [Matrix.one_apply]
  · have h3 := (F.isIdentification_ofSet hs).transition_form i p hx hk hl
    rw [(h1 k l hx).eq_of_nhds, h3]
    refine congrArg₂ (· + ·) ?_ (DFunLike.congr_fun (h2 (F.form k · x) i hx).symm _)
    exact congrArg (fun L : TangentSpace I x →L[ℝ] V →L[ℝ] V => L (T.frame i x) p)
      (h1 k l hx).mfderiv_eq.symm

open Orbifold OrbifoldSpace

/-- Where the frames and the fibres are not changed, the bundles are identified. -/
theorem Orbifold.MetricBundle.isIdentification_regauge {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ}
    {T : Orbifold.MetricFrame I X n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : Orbifold.MetricBundle T V} {S : X → Matrix (Fin n) (Fin n) ℝ}
    {hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ}
    {hm : ∀ i j, Measurable[borel X] fun x => S x i j} {U : X → V ≃ₗᵢ[ℝ] V}
    {hU : ∀ k p, @Measurable (Cover I X) V (borel _) (borel V) fun y =>
      F.cover.turn k y ((U (proj y)).symm p)} {s : Set X}
    (hs : IsOpen s) (h : ∀ x ∈ s, S x = 1 ∧ U x = .refl ℝ V) :
    F.IsIdentification (F.regauge hS hm U hU) (.ofSet s hs) := fun _ hx =>
  ⟨_, .of_cover (isLift_ofSet hs hx) (InstantonKnot.MetricBundle.isIdentification_regauge
    (hs.preimage continuous_proj) fun _ hy => h _ hy)⟩

end FurtherProofs
