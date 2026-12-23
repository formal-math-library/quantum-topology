/-
The formula of Ooguri and Vafa for both spin structures of the Lagrangian.
-/
import Canon.Lemmas.FurtherProofs.OoguriVafa.SpinStructures
import Canon.FurtherProofs.OoguriVafa.Proofs.Knot

/-!
# The formula of Ooguri and Vafa for both spin structures

The Lagrangian of a knot in the resolved conifold has two spin structures.  For one of them the
count of the holomorphic curves is given by the coloured invariants of the knot.  For the other one
the part of winding number `k` has the sign `(-1) ^ k`.

## Main result

* `FurtherProofs.ooguriVafa_knot_spinStructure`: the formula for every spin structure.
-/

open AlgebraicTopology BareCurves ConifoldTransition Set SkeinCount
open Homfly hiding thickening
open scoped ContDiff LaurentPolynomial LaurentSeries Manifold

namespace FurtherProofs

/-- **The formula of Ooguri and Vafa for every spin structure.** The spin structures of the
Lagrangian of a knot correspond to the signs `ε`, and for each of them the count of all curves is
`∑ ε ^ |μ| H_μ(K) W_μ` times the count of the closed curves, for every admissible almost complex
structure. -/
theorem ooguriVafa_knot_spinStructure {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X]
    {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : IsAsymptoticToConeForm η)
    {e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} {σ : SymplecticForm 𝓘(ℝ, E) X}
    (hX : IsResolvedConifold η e σ) (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    {i : thickening Annulus.region → X}
    (hi : IsKnotLagrangian η (fun t => spherePoint (K.toFun 0 t))
      (fun t => fderiv ℝ spherePoint (K.toFun 0 t) (K.framing 0 t)) (e ∘ i)) :
    ∃ (d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ)
      (Z : ℤ → ℤ → CountSkein Annulus.region) (Y : ℕ → ℚ[T;T⁻¹]⸨X⸩)
      (W : YoungDiagram → CountSkein Annulus.region) (H : YoungDiagram → ℚ[T;T⁻¹]⸨X⸩),
      IsDegree e i d ∧
      (∀ μ, Annulus.IsIdempotentClosure 1 framingVar⁻¹ rootVar μ (W μ) ∧
        IsColouredInvariant framingVar⁻¹ rootVar K μ (H μ)) ∧
      (∀ k m, Z k m = ∑ᶠ j : ℕ, Y j •
        ∑ᶠ μ ∈ {μ : YoungDiagram | (μ.card : ℤ) = k}, framingCoeff (m - 2 * j) (H μ) • W μ) ∧
      ∀ p₀, ∃ ε : Manifold.SpinStructureB (thickeningOrientation Annulus.region) p₀ ≃ ℤˣ,
        ∀ 𝔰 (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
          (hJ : IsConifoldStructure e σ J), ∃ B : Brane J i 𝔰,
          (∀ p, B.field p = EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∧
          (∀ A, OoguriVafa.IsTotalCount B σ hJ.toIsAlmostComplexStructure A
            (ε 𝔰 ^ (d A).1 • Z (d A).1 (d A).2)) ∧
          ∀ A (j : ℕ), d A = (0, 2 * (j : ℤ)) →
            OoguriVafa.IsClosedCount B σ hJ.toIsAlmostComplexStructure A (Y j) := by
  obtain ⟨p₁, 𝔰₁, d, Z, P, Y, W, H, hd, -, hJ, hZ, hH, hP⟩ :=
    (ooguriVafa_knot_proved η hη e σ hX K).2 i hi
  refine ⟨d, Z, Y, W, H, hd, hH, fun k m => (hZ k m).trans (finsum_congr fun j => ?_), fun p₀ => ?_⟩
  · rw [(hP k).2]
  · obtain ⟨ε, hε⟩ := OoguriVafa.exists_equiv_units 𝔰₁ p₀
    refine ⟨ε, fun 𝔰 J hJ' => ?_⟩
    obtain ⟨B, hB, hZB, hYB, -⟩ := hJ J hJ'
    exact ⟨⟨B.field, B.chain⟩, hB, fun A => (hZB A).zpow_smul (hε 𝔰) hd,
      fun A j hA => (hYB A j hA).of_spinStructure (hε 𝔰) hd⟩

end FurtherProofs
