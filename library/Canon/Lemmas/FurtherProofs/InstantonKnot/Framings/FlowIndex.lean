/-
The index of an equation between two operators as a spectral flow.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.IndexCompletion
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.RegularKernel
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.Completion
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.Negative
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndAdjoint

/-!
# The index as a spectral flow

The index of the equation `v' - T v + B(t) v = f` on paths, which goes from `d/dt - P` to
`d/dt - Q`, is the spectral flow from `-P` to `-Q`.

## Main results

* `FurtherProofs.InstantonKnot.index_eq_boundedFlow`: **the spectral flow**.
-/

open Module Filter Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (CompactResolvent RegularOperator SolvableOperator)
open FarTopology.InstantonClosed (boundedFlow compactResolvent_perturbed perturbed perturbed_apply
  symmOps)
open scoped RealInnerProductSpace BoundedContinuousFunction

namespace FurtherProofs.InstantonKnot

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- A symmetric term of order zero moved into the operator keeps the index. -/
theorem index_absorb {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {i A : S →ₗ[ℝ] H} {B₁ : H →L[ℝ] H} (hB₁ : ∀ x y, ⟪B₁ x, y⟫ = ⟪x, B₁ y⟫)
    (B : ℝ → H →L[ℝ] H) :
    index i (A + B₁.toLinearMap ∘ₗ i) (fun t => B t - B₁) = index i A B := by
  have h1 : solutions i (A + B₁.toLinearMap ∘ₗ i) (fun t => B t - B₁) = solutions i A B :=
    Submodule.ext fun v => (isWeak_absorb hB₁).symm
  have h2 : rightHandSides i (A + B₁.toLinearMap ∘ₗ i) (fun t => B t - B₁) = rightHandSides i A B :=
    Submodule.ext fun f => exists_congr fun v => (isWeak_absorb hB₁).symm
  rw [index, index, h1, h2]

variable {T Q J : End ℝ S} {hT : SolvableOperator T}

/-- Solvable operators without kernel are onto. -/
theorem surjective_of_injective (hT : SolvableOperator T) (h0 : Function.Injective T) :
    Function.Surjective T := fun f => by
  obtain ⟨u, hu, -⟩ := hT.exists_apply_sub_eq 0 (f := f) fun z hz => by
    rw [h0 (hz.trans (by rw [zero_smul, map_zero]) : T z = T 0), inner_zero_right]
  exact ⟨u, by rwa [zero_smul, sub_zero] at hu⟩

/-- **The index as a spectral flow.**  The equation `v' - T v + B(t) v = f` goes from `d/dt - P` to
`d/dt - Q`; its index is the flow from `-P` to `-Q`. -/
theorem index_eq_boundedFlow {T P Q : End ℝ S} (hT : T.IsSymmetric) (hP : SolvableOperator P)
    (hP0 : Function.Injective P) (hQ : SolvableOperator Q) (hQ0 : Function.Injective Q)
    {B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)} {Bm Bp : Completion S →L[ℝ] Completion S}
    (hBm : ∀ u : S, Bm u = ((T u - P u : S) : Completion S))
    (hBp : ∀ u : S, Bp u = ((T u - Q u : S) : Completion S)) (hm : Tendsto B atBot (𝓝 Bm))
    (hp : Tendsto B atTop (𝓝 Bp)) {Y 𝓗 : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
    {j A : Y →L[ℝ] 𝓗} (hA : CompactResolvent j A) {ι : S →ₗᵢ[ℝ] 𝓗} (hι : DenseRange ι) {c : S → Y}
    (hj : ∀ u, j (c u) = ι u) {L L' : 𝓗 →L[ℝ] 𝓗} (hL : L ∈ symmOps 𝓗) (hL' : L' ∈ symmOps 𝓗)
    (hLP : ∀ u, perturbed j A L (c u) = ι (-(P u)))
    (hLQ : ∀ u, perturbed j A L' (c u) = ι (-(Q u))) :
    index toCompletion (-(toCompletion ∘ₗ T)) B = boundedFlow j A L L' := by
  obtain ⟨E, K, hEc, hEs, hEi, hE, -, hK, hind⟩ := exists_index_eq_neg_segmentFlow hP hP0 hQ hQ0 hT
    (i := toCompletion) (fun _ => rfl) hBm hBp hm hp
  have hneg {Z : 𝓗 →L[ℝ] 𝓗} (hZ : Z ∈ symmOps 𝓗) : -Z ∈ symmOps 𝓗 := fun v w => by
    rw [_root_.neg_apply, _root_.neg_apply, inner_neg_left, inner_neg_right, hZ v w]
  have hpert {Z : 𝓗 →L[ℝ] 𝓗} {R : End ℝ S} (hZ : ∀ u, perturbed j A Z (c u) = ι (-(R u))) (u : S) :
      perturbed j (-A) (-Z) (c u) = ι (R u) := by
    rw [← neg_neg (R u), map_neg, ← hZ]
    exact (neg_add _ _).symm
  have hinj {Z : 𝓗 →L[ℝ] 𝓗} (hZ : Z ∈ symmOps 𝓗) {R : End ℝ S} (hR : SolvableOperator R)
      (hR0 : Function.Injective R) (hZR : ∀ u, perturbed j A Z (c u) = ι (-(R u))) :
      SpectralFlow.eigenCount (SpectralFlow.CompactResolvent.toPMap j (perturbed j A Z)) {0} = 0 :=
    SpectralFlow.CompactResolvent.eigenCount_singleton_zero hA.injective <|
      MonopoleKnot.injective_of_denseRange ι hι (T := -R)
        (neg_surjective.comp (surjective_of_injective hR hR0)) (compactResolvent_perturbed hA hZ)
        hZR
  have h1 := MonopoleKnot.boundedFlow_completion ι hι (surjective_of_injective hP hP0)
    (PropertyP.compactResolvent_neg hA) (hneg hL) (hneg hL') hj (hpert hLP) (hpert hLQ) hEc hEs hEi
    hE hK
  rw [MonopoleKnot.boundedFlow_neg hA hL hL' ((hinj hL hP hP0 hLP).trans
    (hinj hL' hQ hQ0 hLQ).symm)] at h1
  rw [hind, eq_comm, ← neg_eq_iff_eq_neg, ← h1]
  rfl

end FurtherProofs.InstantonKnot
