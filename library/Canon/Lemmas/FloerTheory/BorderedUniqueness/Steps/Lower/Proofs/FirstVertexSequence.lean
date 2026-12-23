/-
Lemmas only: regular families near a given one give chain maps through a cycle of the first pair.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.FirstVertex
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.TriangleSequence

/-!
# Chain maps through the first vertex along sequences

In a half slide the distinguished generator is at the first vertex.  Along regular paths that tend
to those of a family over the triangle there are regular families tending to it whose counts
through a cycle of the first pair commute with the hat differentials of the two others.

## Main results

* `FloerTheory.BorderedUniqueness.exists_seq_hatMatrix_mul_firstVertexCount`: the chain maps.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter HeegaardFloer FloerAnalysis
open FarFloer.Based hiding MultiDiagram

noncomputable section

namespace FloerTheory.BorderedUniqueness

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Chain maps through the first vertex near a family.** -/
theorem exists_seq_hatMatrix_mul_firstVertexCount {N : FarFloer.Based.MultiDiagram 3}
    (Δ : MultiAnalyticData N) (hadm : N.IsAdmissible)
    {P₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
    (hP₀ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P₀ k))
    {T : ℝ} (hT : 1 ≤ T)
    {F₀ : EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
    (hF₀ : IsTriangleFamily (range ∘ N.curve 0) (range ∘ N.curve 1) (range ∘ N.curve 2) Δ.marked
      Δ.nearDiagonal Δ.metric (P₀ 0) (P₀ 1) (P₀ 2) T F₀)
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
    (hlim : ∀ k, Tendsto (fun n => J n k) atTop (𝓝 (P₀ k)))
    (h01 : ∀ n, IsRegularBothWays (N.pair 0 1 (by decide)) (J n 0))
    (h12 : ∀ n, IsRegularBothWays (N.pair 1 2 (by decide)) (J n 1))
    (h02 : ∀ n, IsRegularBothWays (N.pair 0 2 (by decide)) (J n 2))
    (θ : N.Generator 0 1)
    (hθ : ∀ n, (N.pair 0 1 (by decide)).hatDifferential (J n 0) (Finsupp.single θ 1) = 0)
    [Fintype (N.Generator 1 2)] [Fintype (N.Generator 0 2)] :
    ∃ F : ℕ → N.FamilyOn, Tendsto
        (β := EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))
        F atTop (𝓝 F₀) ∧
      ∀ᶠ n in atTop,
        IsTriangleFamily (range ∘ N.curve 0) (range ∘ N.curve 1) (range ∘ N.curve 2) Δ.marked
          Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) T (F n) ∧
        hatMatrix (N.pair 1 2 (by decide)) (J n 1) *
            (Matrix.of fun (y : N.Generator 1 2) (v : N.Generator 0 2) =>
              ((rigidTriangles (range ∘ N.curve 0) (range ∘ N.curve 1) (range ∘ N.curve 2) N.w (F n)
                θ.1 y.1 v.1).ncard : ZMod 2)) =
          (Matrix.of fun (y : N.Generator 1 2) (v : N.Generator 0 2) =>
              ((rigidTriangles (range ∘ N.curve 0) (range ∘ N.curve 1) (range ∘ N.curve 2) N.w (F n)
                θ.1 y.1 v.1).ncard : ZMod 2)) * hatMatrix (N.pair 0 2 (by decide)) (J n 2) := by
  have : CompactSpace N.Surface := N.isOfType.compactSpace
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have k01 : (0 : Fin 3) ≠ 1 := by decide
  have k12 : (1 : Fin 3) ≠ 2 := by decide
  have k02 : (0 : Fin 3) ≠ 2 := by decide
  obtain ⟨_, hJ₀⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨K, hK, hKlim⟩ := exists_seq_tendsto_triangleFamily (hJ₀ 0 1).1 (hJ₀ 1 2).1 hT hP₀ hF₀ hJ
    hlim fun n => Δ.holdsForGenericTriangleFamily_hasRegularTriangles k01 k12 k02 (hJ n 0)
      (hJ n 1) (hJ n 2) hp hp' (fun T _ => Δ.hasTriangleCoefficients k01 k12 _ _ _ T)
      fun T _ => Δ.hasTriangleFredholm k01 k12 k02 (hJ n 0) (hJ n 1) (hJ n 2) hp hp' T
  refine ⟨K, hKlim, hK.mono fun n hn => ⟨hn.1, ?_⟩⟩
  let P : Fin 3 → Fin 3 → N.PathOn := fun i j =>
    if (i, j) = (0, 1) then J n 0 else if (i, j) = (1, 2) then J n 1 else J n 2
  exact hatMatrix_mul_firstVertexCount Δ (J := P) k01 k12 k02 hp hp'
    (isGoodPath_of_isRegularBothWays Δ k01 (hadm.pair k01) (hJ n 0) (h01 n))
    (isGoodPath_of_isRegularBothWays Δ k12 (hadm.pair k12) (hJ n 1) (h12 n))
    (isGoodPath_of_isRegularBothWays Δ k02 (hadm.pair k02) (hJ n 2) (h02 n))
    (K := K n) ⟨hn.2, T, hT, hn.1⟩ hadm (hθ n)

end FloerTheory.BorderedUniqueness

end
