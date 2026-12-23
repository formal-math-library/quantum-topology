/-
Automorphisms of a slice act on the operators over its cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedPieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.NormalSigns

/-!
# Automorphisms of slices and operators over cylinders

Automorphisms of the fibres which do not depend on the time, for example gauge transformations of a
slice, act on the operators over a cylinder.  If they also act on the slice terms, then they act on
the limits of these terms, and the signs of the operators have a normal form.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.comp_comp_mem_lineOperators`: operators with limits
  are carried to such operators.
* `FurtherProofs.InstantonKnot.MetricBundle.isLineAction`: **a group of automorphisms** acts on
  the operators over a cylinder and on their limits.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction NNReal
open Set Filter Manifold MeasureTheory UniformSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricFrame.End (laterPieces)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V V' W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame.cylinder V'}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V} {L' : V →L[ℝ] W}

/-- **Operators with limits are carried to such operators** if the automorphisms act on their slice
terms. -/
theorem MetricBundle.comp_comp_mem_lineOperators {a : F'.jets ≃L[ℝ] F'.jets}
    {b : Lp W 2 Ψ.frame.cylinder.volume ≃L[ℝ] Lp W 2 Ψ.frame.cylinder.volume}
    {φ : (Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) →
      Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} {C : ℝ≥0}
    (hφ : LipschitzWith C φ)
    (h : ∀ (c c' : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)),
      (∀ t, c' t = φ (c t)) → ∀ u, b (F.lineOperator F' γ L L' c (a.symm u)) =
        F.lineOperator F' γ L L' c' u)
    {β₀ β₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    {K : F'.jets →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume}
    (hK : K ∈ F.lineOperators F' γ L L' β₀ β₁) :
    b.toContinuousLinearMap ∘L K ∘L a.symm.toContinuousLinearMap ∈
      F.lineOperators F' γ L L' (φ β₀) (φ β₁) := by
  obtain ⟨c, hc₀, hc₁, rfl⟩ := hK
  exact ⟨c.comp φ hφ, (hφ.continuous.tendsto β₀).comp hc₀, (hφ.continuous.tendsto β₁).comp hc₁,
    ContinuousLinearMap.ext (h c (c.comp φ hφ) fun _ => rfl)⟩

/-- **A group of automorphisms** which do not depend on the time acts on the operators over a
cylinder. -/
theorem MetricBundle.isLineAction {𝓛 Γ : Type*} [Group Γ] [MulAction Γ 𝓛]
    (hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c))
    {β : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    {a : Γ →* F'.jets ≃L[ℝ] F'.jets}
    {b : Γ →* Lp W 2 Ψ.frame.cylinder.volume ≃L[ℝ] Lp W 2 Ψ.frame.cylinder.volume}
    {A : Γ → Ψ.Slice → V' →L[ℝ] V'} {B : Γ → Ψ.Slice → W →L[ℝ] W}
    (ha : ∀ g u, F'.jetValue (a g u) =ᵐ[Ψ.frame.cylinder.volume] fun p => A g p.2 (F'.jetValue u p))
    (hb : ∀ g f, b g f =ᵐ[Ψ.frame.cylinder.volume] fun p => B g p.2 (f p))
    {φ : Γ → (Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) →
      Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} {C : ℝ≥0}
    (hφ : ∀ g, LipschitzWith C (φ g)) (hβ : ∀ g s, β (g • s) = φ g (β s))
    (h : ∀ g (c c' : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)),
      (∀ t, c' t = φ g (c t)) → ∀ u, b g (F.lineOperator F' γ L L' c ((a g).symm u)) =
        F.lineOperator F' γ L L' c' u) :
    IsLineAction atTop (fun r : Ioi (0 : ℝ) => laterPieces W hF' r)
      (fun s t => F.lineOperators F' γ L L' (β s) (β t)) a b where
  isCarried g := .of_forall fun r => .of_forall fun _ =>
    MetricFrame.End.isCarried_laterPieces hF' (ha g) (hb g) r _
  mem g _ _ _ hK := (congrArg₂ (F.lineOperators F' γ L L') (hβ g _) (hβ g _)).ge
    (MetricBundle.comp_comp_mem_lineOperators (hφ g) (h g) hK)

end FurtherProofs.InstantonKnot
