/-
Coherent signs of operators over a cylinder as signs of operators on paths.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Lines
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SignedLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LiftedBorders

/-!
# Signs over a cylinder on paths

The operators over a cylinder become operators `1 + b R` on square integrable paths.  So coherent
signs of the first ones are coherent signs of the second ones, also with further unknowns and
equations.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_isGreenLine`: **signs over a cylinder** on
  paths.
* `FurtherProofs.InstantonKnot.areAdjoint_borderedBy`: operators with further equations and their
  adjoints.
-/

open scoped Manifold ContDiff BoundedContinuousFunction RealInnerProductSpace
open Set Filter MeasureTheory UniformSpace
open ContinuousLinearMap (adjoint)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- An operator with further equations, and its adjoint with further unknowns. -/
theorem areAdjoint_borderedBy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (R : SquarePaths H →L[ℝ] SquarePaths H) (b : ℝ →ᵇ H →L[ℝ] H) {m : ℕ}
    (c : Fin m → SquarePaths H) (u : Fin 0 → SquarePaths H) (v : Fin 0 → SquarePaths H →L[ℝ] ℝ) :
    AreAdjoint R b (borderedBy (greenOperator R b) u (fun i => innerSL ℝ (c i) ∘L R) 0)
      (borderedBy (greenOperator (adjoint R) (adjointTerm b)) c v 0) :=
  ⟨u, c, fun x => by simp [borderedBy_apply], fun x => Prod.ext rfl (funext fun i => i.elim0)⟩

namespace MetricBundle

open MetricFrame.End (laterPieces)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame.cylinder V'}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V} {e : V ≃L[ℝ] W}
  {β : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}

/-- **Coherent signs** of the operators over the cylinder as coherent signs of operators on
paths. -/
theorem exists_isGreenLine (hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c))
    (hβ : (F.lineOperator F' γ L e (.const ℝ β)).IsInvertible) {𝓛 : Type*}
    {b : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hb : ∀ s, (F.lineOperator F' γ L e (.const ℝ (b s))).IsInvertible)
    {σ : 𝓛 → 𝓛 → BorderFunction F'.jets (Lp W 2 Ψ.frame.cylinder.volume)}
    (hσ : IsSignedLine atTop (fun i : Ioi (0 : ℝ) => laterPieces W hF' i)
      (fun s t => F.lineOperators F' γ L e (b s) (b t)) σ) :
    ∃ τ, IsGreenLine Ψ.sign_mul_self (F.lineGreen F' γ L e β) (fun s => b s - β) τ ∧
      ∀ {s t p q} {S : F'.jets × (Fin p → ℝ) →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume × (Fin q → ℝ)}
        {S' : SquarePaths (Completion (SmoothSection F)) × (Fin p → ℝ) →L[ℝ]
          SquarePaths (Completion (SmoothSection F)) × (Fin q → ℝ)},
        corner S ∈ F.lineOperators F' γ L e (b s) (b t) → S.IsInvertible →
          (∀ G c, S' (F.valuePaths e (F.lineOperator F' γ L e (.const ℝ β) G), c) =
            (F.valuePaths e (S (G, c)).1, (S (G, c)).2)) →
              S'.IsInvertible ∧ τ s t S' = σ s t S := by
  obtain ⟨τ, h1, h2⟩ := (isGreen_lineGreen hF' hβ).exists_isGreenLine
    (fun s => isInvertible_greenOperator hβ (hb s)) (isSignedLine_carried hβ hF' hb hσ)
  refine ⟨τ, h1, fun {s t p q S S'} hS hi h => ?_⟩
  obtain rfl : S' = carried (jetPaths hβ) (F.valuePaths e) S := by
    refine ContinuousLinearMap.ext fun ⟨x, c⟩ => ?_
    obtain ⟨G, rfl⟩ := (jetPaths hβ).surjective x
    rw [jetPaths_apply, h, ← jetPaths_apply hβ]
    simp [InstantonKnot.carried, Prod.map]
  refine ⟨isInvertible_carried hi, (h2 s t _ ?_ (isInvertible_carried hi)).trans
    ((one_mul _).trans ?_)⟩
  · rw [← carriedClass_lineOperators hβ, corner_carried]
    exact comp_comp_mem_carriedClass hS
  · change σ s t (carried _ _ (carried _ _ S)) = _
    rw [carried_symm_carried]

end MetricBundle

end FurtherProofs.InstantonKnot
