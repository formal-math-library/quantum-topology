/-
Lemmas only: chain maps through the first vertex near a family over the triangle.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.FirstVertexSequence
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.PathSequences

/-!
# Chain maps through the first vertex

Regular paths near those of the pairs away from the first vertex of a family over the triangle
extend to families near it whose counts through a cycle at the first vertex are a chain map, with
any property that holds along all sequences of families tending to it.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_open_firstVertexMaps`: the chain maps.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Function HeegaardFloer
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open FarFloer.Based

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- **Chain maps at the first vertex near a family.**  Regular paths near those of the pairs away
from the first vertex extend to families whose counts through a cycle at the first vertex are a
chain map, with a property that holds along all sequences of families tending to the given one. -/
theorem exists_open_firstVertexMaps {N : FarFloer.Based.MultiDiagram 3} (Δ : MultiAnalyticData N)
    (hadm : N.IsAdmissible)
    {P : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
    (hP : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P k))
    {T : ℝ} (hT : 1 ≤ T)
    {F₀ : EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
    (hF₀ : IsTriangleFamily (range ∘ N.curve 0) (range ∘ N.curve 1) (range ∘ N.curve 2) Δ.marked
      Δ.nearDiagonal Δ.metric (P 0) (P 1) (P 2) T F₀)
    (E : AnalyticData (N.pair 1 2 (by decide))) (E' : AnalyticData (N.pair 0 2 (by decide)))
    (hE : Δ.nearDiagonal ⊆ E.nearDiagonal) (hE' : Δ.nearDiagonal ⊆ E'.nearDiagonal)
    (hPE : E.IsPath (P 1)) (hPE' : E'.IsPath (P 2)) (θ : N.Generator 0 1)
    (hθ : ∀ ON ∈ 𝓝 (P 0), ∃ K ∈ ON, (Δ.pairData 0 1 (by decide)).IsPath K ∧
      IsRegularBothWays (N.pair 0 1 (by decide)) K ∧
      (N.pair 0 1 (by decide)).hatDifferential K (Finsupp.single θ 1) = 0)
    {Φ : EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d) → Prop}
    (hΦ : ∀ (J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ)
        (SymmetricProductSpace N.Surface N.d))
      (F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)),
      (∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k)) →
      (∀ n, IsTriangleFamily (range ∘ N.curve 0) (range ∘ N.curve 1) (range ∘ N.curve 2) Δ.marked
        Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) T (F n)) →
      Tendsto F atTop (𝓝 F₀) → (∀ k, Tendsto (fun n => J n k) atTop (𝓝 (P k))) →
      ∀ᶠ n in atTop, Φ (F n))
    [Fintype (N.Generator 1 2)] [Fintype (N.Generator 0 2)] :
    ∃ OP, IsOpen OP ∧ P 1 ∈ OP ∧ ∃ OP', IsOpen OP' ∧ P 2 ∈ OP' ∧
      ∀ J₁ ∈ OP, ∀ J₂ ∈ OP', E.IsPath J₁ → E'.IsPath J₂ →
        IsRegularBothWays (N.pair 1 2 (by decide)) J₁ →
        IsRegularBothWays (N.pair 0 2 (by decide)) J₂ →
        ∃ (J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ)
            (SymmetricProductSpace N.Surface N.d)) (F : N.FamilyOn),
          IsTriangleFamily (range ∘ N.curve 0) (range ∘ N.curve 1) (range ∘ N.curve 2) Δ.marked
            Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2) T F ∧ Φ F ∧
          hatMatrix (N.pair 1 2 (by decide)) J₁ *
              (Matrix.of fun (y : N.Generator 1 2) (v : N.Generator 0 2) =>
                ((rigidTriangles (range ∘ N.curve 0) (range ∘ N.curve 1) (range ∘ N.curve 2) N.w F
                  θ.1 y.1 v.1).ncard : ZMod 2)) =
            (Matrix.of fun (y : N.Generator 1 2) (v : N.Generator 0 2) =>
                ((rigidTriangles (range ∘ N.curve 0) (range ∘ N.curve 1) (range ∘ N.curve 2) N.w F
                  θ.1 y.1 v.1).ncard : ZMod 2)) * hatMatrix (N.pair 0 2 (by decide)) J₂ := by
  refine exists_open_forall_of_seq Δ E E' hE hE' (hP 1) (hP 2) (hP 0) hPE hPE'
    (R₁ := IsRegularBothWays (N.pair 1 2 (by decide)))
    (R₂ := IsRegularBothWays (N.pair 0 2 (by decide)))
    (R := fun K => IsRegularBothWays (N.pair 0 1 (by decide)) K ∧
      (N.pair 0 1 (by decide)).hatDifferential K (Finsupp.single θ 1) = 0)
    hθ fun s s' K hs hs' hK hsQ hs'Q hKQ hr hr' hKR => ?_
  have hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![K n, s n, s' n] k) := fun n k => by
    fin_cases k
    exacts [hK n, hs n, hs' n]
  have hlim : ∀ k, Tendsto (fun n => ![K n, s n, s' n] k) atTop (𝓝 (P k)) := fun k => by
    fin_cases k
    exacts [hKQ, hsQ, hs'Q]
  obtain ⟨F, hF, hev⟩ := exists_seq_hatMatrix_mul_firstVertexCount Δ hadm hP hT hF₀ hJ hlim
    (fun n => (hKR n).1) hr hr' θ fun n => (hKR n).2
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hev
  obtain ⟨n, hn⟩ := (hΦ (fun n => ![K (n + n₁), s (n + n₁), s' (n + n₁)]) (fun n => F (n + n₁))
    (fun n => hJ _) (fun n => (hn₁ _ (n₁.le_add_left n)).1) (hF.comp (tendsto_add_atTop_nat n₁))
    fun k => (hlim k).comp (tendsto_add_atTop_nat n₁)).exists
  obtain ⟨h₁, h₂⟩ := hn₁ _ (n₁.le_add_left n)
  exact ⟨n + n₁, ![K (n + n₁), s (n + n₁), s' (n + n₁)], F (n + n₁), h₁, hn, h₂⟩

end FloerTheory.BorderedUniqueness.Lower

end
