/-
Transport on weighted Sobolev spaces does not depend on the weight.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Framings
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.SmallWeights

/-!
# Transport of the orientation operators for all small weights

The orientation operators over a cylinder act on Sobolev spaces with a small exponential weight.
Transport along a family of them gives the same sign for all small weights.

## Main result

* `FurtherProofs.InstantonKnot.Official.IsSlidingFamily.isTransportSign_of_frequently`
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold UniformSpace InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible
open SingularInstanton (Border TransportSign)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M] [Nonempty M]

/-- The manifold carries the Borel sets. -/
private local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : BifoldMetric A} {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {B : FrameOneForm A} {hB : P.IsConnection B}
  {K : C(EReal × EReal, Completion (SmoothPair (I := I) g ho hA hB) →L[ℝ]
    Completion (SmoothPair (I := I) g ho hA hB))}
  {D : EReal → EReal → FramePairPath A → FramePairPath A}

/-- **Transport does not depend on the weight**: what holds for arbitrarily small weights holds for
all small weights. -/
theorem IsSlidingFamily.isTransportSign_of_frequently
    (h : IsSlidingFamily (I := I) g ho hA hB K D) {p q : ℝ → ℝ → ℝ} (hp : ∀ T, Continuous (p T))
    (hq : ∀ T, Continuous (q T)) {b c : ℝ → Border (FramePairPath A) (FramePairPath A)}
    (hb : ∀ T, IsTestBorder P (b T)) (hc : ∀ T, IsTestBorder P (c T)) {s : ℤ}
    (hs : ∃ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ T in atTop, TransportSign
      (fun x => InstantonFloer.Admissible.extend P δ (D (p T x) (q T x))) (sobolevSpace P δ 1)
        (sobolevSpace P δ 0) (classForms A) (classBorder (b T)) (classBorder (c T)) s) :
    IsTransportSign P (fun T x => D (p T x) (q T x)) b c s := by
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsSmallWeight (sobolevRealisation (I := I) g ho hA hB δ)
      (fun x : EReal × EReal => slidingOperator pairSymbol K δ x.1 x.2) fun x => D x.1 x.2 := by
    filter_upwards [h.eventually_realises, h.eventually_isFraming_iff, h.eventually_relSign_eq]
      with δ h2 h3 h4 using ⟨fun x => h2 x.1 x.2, fun x => h3 x.1 x.2, fun x => h4 x.1 x.2⟩
  exact Official.isTransportSign_of_frequently h1 (fun x => h.exists_isFraming x.1 x.2)
    (p := fun T x => ((p T x : EReal), (q T x : EReal)))
    (fun δ T => continuous_slidingOperator pairSymbol K δ (hp T) (hq T)) hb hc hs

end FurtherProofs.InstantonKnot.Official
