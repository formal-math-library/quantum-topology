/-
Normal form of the signs over a cylinder whose slice terms move.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingNormal

/-!
# Normal form when the slice terms move

The limits of the slice terms of the operators over a cylinder may move continuously, through terms
whose constant operators are invertible.  Signs in normal form for one position are continued to all
positions.

## Main result

* `FurtherProofs.InstantonKnot.IsNormalLine.exists_lineOperators`: **the normal form is
  continued**.
-/

open scoped Manifold ContDiff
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
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle Ψ.frame V}
  {F' : MetricBundle Ψ.frame.cylinder V'} {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V}
  {L' : V →L[ℝ] W} {hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c)} {𝓛 Γ : Type*} [Group Γ]
  [MulAction Γ 𝓛] {a : Γ →* F'.jets ≃L[ℝ] F'.jets}
  {b : Γ →* Lp W 2 Ψ.frame.cylinder.volume ≃L[ℝ] Lp W 2 Ψ.frame.cylinder.volume} {C : Set 𝓛}
  {σ τ : 𝓛 → 𝓛 → BorderFunction F'.jets (Lp W 2 Ψ.frame.cylinder.volume)}
  {Z : Type*} [TopologicalSpace Z]
  {β : Z → 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}

/-- **The normal form is continued** to all positions of the limits. -/
theorem IsNormalLine.exists_lineOperators [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z]
    {z₀ : Z} (hσ : IsNormalLine atTop (fun r : Ioi (0 : ℝ) => laterPieces W hF' r)
      (fun s t => F.lineOperators F' γ L L' (β z₀ s) (β z₀ t)) a b C τ σ)
    (hβ : ∀ s, Continuous fun z => β z s)
    (hi : ∀ z s, (F.lineOperator F' γ L L' (.const ℝ (β z s))).IsInvertible)
    (hΓ : ∀ z, IsLineAction atTop (fun r : Ioi (0 : ℝ) => laterPieces W hF' r)
      (fun s t => F.lineOperators F' γ L L' (β z s) (β z t)) a b)
    (hC : ∀ z, ∀ s ∈ C, β z s = β z₀ s) :
    ∃ ς : Z → 𝓛 → 𝓛 → BorderFunction F'.jets (Lp W 2 Ψ.frame.cylinder.volume),
      (∀ z, IsNormalLine atTop (fun r : Ioi (0 : ℝ) => laterPieces W hF' r)
        (fun s t => F.lineOperators F' γ L L' (β z s) (β z t)) a b C τ (ς z)) ∧
      (∀ s t, IsMultiple 1 (F.lineOperators F' γ L L' (β z₀ s) (β z₀ t)) (σ s t) (ς z₀ s t)) ∧
      ∀ s t, ∃ D, OrientsMoving D (fun z => F.lineOperators F' γ L L' (β z s) (β z t))
        fun z => ς z s t := by
  refine hσ.exists_orientsMoving (𝒟 := fun z s t => F.lineOperators F' γ L L' (β z s) (β z t)) hΓ
    (fun z r s t => .of_forall fun c => MetricBundle.isGlueing_lineOperators hF' (hi z) c r s t)
    ⟨4, .of_forall fun c => (Tendsto.eventually_ge_atTop (map_val_Ioi_atTop 0).le neckSlope).mono
      fun _ h => MetricFrame.End.isBoundedBy_laterPieces W hF' c h⟩
    (fun s t => MetricBundle.exists_isMoving_lineOperators (hβ s) (hβ t) fun z =>
      MetricBundle.isOperatorClass_lineOperators hF' (hi z s) (hi z t)) fun z s hs t ht => ?_
  rw [hC z s hs, hC z t ht]

end FurtherProofs.InstantonKnot
