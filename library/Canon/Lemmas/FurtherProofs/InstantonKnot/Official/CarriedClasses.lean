/-
The universal classes under isomorphisms of bundles.
-/
import Canon.InstantonFloer.Admissible.UniversalClass
import Canon.Lemmas.GaugeAnalysis.CritFinite.IsolationKernel
import Canon.Lemmas.GaugeAnalysis.WebFrameAlgebra
import Canon.Lemmas.GaugeAnalysis.WebNondegenerateClasses

/-!
# The universal classes and isomorphisms of bundles

An isomorphism of bundles which carries one connection to another conjugates horizontal parts and
vertical curvatures.  So the forms of a surface and of a point have the same values at the two
connections.

## Main results

* `FurtherProofs.InstantonKnot.Official.isDualClassValue_conjForm`: surfaces.
* `FurtherProofs.InstantonKnot.Official.isPointClassValue_conjForm`: points.
-/

open scoped Manifold ContDiff Topology
open Set InstantonWeb GaugeAnalysis InstantonFloer.Admissible
open FarTopology.Excision.FrameHolonomy (carries_star isBundleIso_star mul_star_of_isRotation)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  (g : BifoldMetric A) {P Q : BifoldBundle A} {τ : FrameZeroForm A} {B B' b c : FrameOneForm A}
  {γ : FrameZeroForm A} (hτ : P.IsBundleIso Q τ) (hc : Carries τ B B')

include hτ hc

private theorem isIrreducible_carried (hB' : Q.IsConnection B') (h : P.IsIrreducible B) :
    Q.IsIrreducible B' := by
  refine ⟨hB', fun θ hθ h1 => funext fun i => funext fun x => ?_⟩
  have hs := isBundleIso_star hτ
  have h2 := h.2 _ (isZeroForm_conjSection hs hθ) fun i x hx => funext fun μ => by
    rw [covDeriv_conj hs (carries_star hτ hc) hθ hx, h1 i x hx]
    simp
  by_cases hx : x ∈ A.domain i
  · have h3 : star (τ i x) * θ i x * star (star (τ i x)) = 0 := congrFun (congrFun h2 i) x
    have h4 := mul_star_of_isRotation (hτ.2.1 i x hx)
    calc θ i x = τ i x * star (τ i x) * θ i x * (τ i x * star (τ i x)) := by
          rw [h4, one_mul, mul_one]
      _ = τ i x * (star (τ i x) * θ i x * star (star (τ i x))) * star (τ i x) := by
          rw [star_star]
          simp only [mul_assoc]
      _ = 0 := by rw [h3, mul_zero, zero_mul]
  · exact hθ.2.1 i x hx

private theorem isHorizontalPart_conjForm (h : IsHorizontalPart g P B b c) :
    IsHorizontalPart g Q B' (conjForm τ b) (conjForm τ c) := by
  obtain ⟨h1, θ, hθ, h2⟩ := h
  refine ⟨isOneForm_conjForm hτ h1, _, isZeroForm_conjSection hτ hθ, fun i x hx =>
    ⟨fun μ => ?_, ?_⟩⟩
  · rw [covDeriv_conj hτ hc hθ hx, conjForm, conjForm, (h2 i x hx).1 μ, mul_sub, sub_mul]
  · rw [covAdjoint_conj g hτ hc h1 hx, (h2 i x hx).2, mul_zero, zero_mul]

private theorem isVerticalCurvature_conjForm (hB : P.IsConnection B)
    (h : IsVerticalCurvature g P B b c γ) :
    IsVerticalCurvature g Q B' (conjForm τ b) (conjForm τ c) (conjSection τ γ) := by
  refine ⟨isZeroForm_conjSection hτ h.1, fun i x hx => ?_⟩
  have h1 := (A.isOpen_domain i).mem_nhds hx
  set d : FrameOneForm A := fun i => (A.domain i).indicator (covDeriv B γ i)
  have h2 : covAdjoint g B' (covDeriv B' (conjSection τ γ)) i x =
      covAdjoint g B' (conjForm τ d) i x :=
    covAdjoint_congr g B' <| Filter.mem_of_superset h1 fun y hy => funext fun μ => by
      rw [covDeriv_conj hτ hc h.1 hy, conjForm, show d i y = covDeriv B γ i y from
        indicator_of_mem hy _]
  have h3 : covAdjoint g B d i x = covAdjoint g B (covDeriv B γ) i x :=
    covAdjoint_congr g B <| Filter.mem_of_superset h1 fun y hy => indicator_of_mem hy _
  rw [h2, covAdjoint_conj g hτ hc (isOneForm_covDeriv hB h.1) hx, h3, h.2 i x hx]
  have h4 (a b : End3) : τ i x * a * star (τ i x) * (τ i x * b * star (τ i x)) =
      τ i x * (a * b) * star (τ i x) := by
    calc τ i x * a * star (τ i x) * (τ i x * b * star (τ i x))
        = τ i x * a * (star (τ i x) * τ i x) * b * star (τ i x) := by simp only [mul_assoc]
      _ = _ := by rw [(hτ.2.1 i x hx).1, mul_one, mul_assoc (τ i x)]
  simp only [contractedBracket, conjForm, mul_smul_end3, smul_mul_end3, Finset.mul_sum,
    Finset.sum_mul, h4, mul_sub, sub_mul]

private theorem slantTwoForm_conjForm (hB : P.IsConnection B) (hB' : Q.IsConnection B')
    (hb : P.IsOneForm b) (hγ : P.IsZeroForm γ) (i : A.Index) (x : Coord 3) (μ ν : Fin 3) :
    slantTwoForm B' (conjForm τ b) (conjForm τ c) (conjSection τ γ) i x μ ν =
      slantTwoForm B b c γ i x μ ν := by
  by_cases hx : x ∈ A.domain i
  · have h := hτ.2.1 i x hx
    have h1 : curvature B' i x μ ν = τ i x * curvature B i x μ ν * star (τ i x) := by
      rw [← curvature_mul_of_carries hτ.1 hB.1 hB'.1 hc hx, mul_assoc, mul_star_of_isRotation h,
        mul_one]
    simp only [slantTwoForm, conjForm, conjSection, h1, innerEnd_conj h]
  · have h (a : End3) : innerEnd 0 a = 0 := by simp [innerEnd]
    simp [slantTwoForm, conjForm, conjSection, hb.2.1 i x hx, hγ.2.1 i x hx, h]

variable [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation I M} {r : ℝ}
  (hB' : Q.IsConnection B')

include hB'

/-- **The form of a surface** and isomorphisms. -/
theorem isDualClassValue_conjForm {η : (p : M) → TangentSpace I p [⋀^Fin 1]→L[ℝ] ℝ}
    {v : Fin 2 → FrameOneForm A} (h : IsDualClassValue g P o η B v r) :
    IsDualClassValue g Q o η B' (fun l => conjForm τ (v l)) r := by
  obtain ⟨hη, hB, hv, b, γ, Ω, h1, h2, hΩ, rfl⟩ := h
  refine ⟨hη, isIrreducible_carried hτ hc hB' hB, fun l => isOneForm_conjForm hτ (hv l),
    fun l => conjForm τ (b l), conjSection τ γ, Ω,
    fun l => isHorizontalPart_conjForm g hτ hc (h1 l),
    isVerticalCurvature_conjForm g hτ hc hB.1 h2, ?_, rfl⟩
  simpa only [slantTwoForm_conjForm hτ hc hB.1 hB' (h1 0).1 h2.1] using hΩ

/-- **The form of a point** and isomorphisms. -/
theorem isPointClassValue_conjForm {v : Fin 4 → FrameOneForm A}
    (h : IsPointClassValue g P o B v r) :
    IsPointClassValue g Q o B' (fun l => conjForm τ (v l)) r := by
  obtain ⟨hM, hB, hv, b, γ, V, Ω, h1, h2, hV, hΩ, rfl⟩ := h
  refine ⟨hM, isIrreducible_carried hτ hc hB' hB, fun l => isOneForm_conjForm hτ (hv l),
    fun l => conjForm τ (b l), fun l m => conjSection τ (γ l m), V, Ω,
    fun l => isHorizontalPart_conjForm g hτ hc (h1 l),
    fun l m => isVerticalCurvature_conjForm g hτ hc hB.1 (h2 l m), hV, ?_, rfl⟩
  have h3 (l m l' m' : Fin 4) (i : A.Index) (x : Coord 3) :
      innerEnd (conjSection τ (γ l m) i x) (conjSection τ (γ l' m') i x) =
        innerEnd (γ l m i x) (γ l' m' i x) := by
    by_cases hx : x ∈ A.domain i
    · exact innerEnd_conj (hτ.2.1 i x hx) _ _
    · simp [conjSection, (h2 _ _).1.2.1 i x hx]
  simpa only [slantFunction, h3] using hΩ

end FurtherProofs.InstantonKnot.Official
