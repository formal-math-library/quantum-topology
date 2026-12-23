/-
The formula printed by Ekholm and Shende (2021, p. 5) for all knots, as we formalise it, fails in Lean if closed curves are counted.
-/
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.EmptyColour
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Proofs.ClosedCounts

/-!
# The printed formula of Ooguri and Vafa for knots: a counterexample to our formal reading

Let `L` be the Lagrangian of a knot `K` in the resolved conifold `X`.  Ekholm and Shende, *Colored
HOMFLYPT counts holomorphic curves*, p. 5, claim that the skein-valued count of the holomorphic
curves with boundary on `L`, a series in `Q ^ (1/2)`, is `∑ H_μ(K)(Q ^ (1/2)) W_μ`, the sum over all
partitions `μ`, for a suitable 4-chain.  The count is the sum over all bare curves, whatever their
genus and the number of their boundary components.  **With this count our formalisation of the formula fails in Lean.**

**The witness.**  Let `K` be the unit circle in the plane, an unknot, and let `X` carry its complex
structure.  Compare the coefficients of `Q`, for the winding number zero.

* On the right only the empty partition counts.  It gives the empty link, with the factor `1`: the
  coefficient of `Q` is zero.
* On the left the closed curves in the class of the zero section `ℂP¹` of `X` count.  For a small
  perturbation those with the greatest Euler characteristic are spheres near `ℂP¹`.  Each of them
  contributes `w z⁻² aⁿ` times the empty link, where `w` is its weight with a sign, and `n` its
  linking number with the 4-chain.  The weights add up to `± 1`, so the coefficient of `Q` is not
  zero.

Our formalisation of the printed formula fails in Lean for every spin structure, vector field and 4-chain on `L`.  The authors' own
theorem on the conifold, *Skeins on branes*, p. 47, is about the quotient of the count by that of
the closed curves in `X`; our reading of the printed formula, which does not have this divisor, fails in Lean.  The formula that replaces our failed reading is
`FurtherProofs.ooguriVafa_knot`.

## Main result

* `FurtherProofs.not_ooguriVafa_knot`: **the printed formula, as we read and formalise it, fails in Lean.**
-/

open AlgebraicTopology ConifoldTransition Set SkeinCount
open Homfly hiding thickening
open scoped ContDiff LaurentPolynomial LaurentSeries Manifold

namespace FurtherProofs

open OoguriVafa

/-- **The printed formula of Ooguri and Vafa for all knots, as we read and formalise it, fails in
Lean.** For every admissible almost
complex structure it equates the count of all bare curves of a class, closed ones included, with the
coefficients of the coloured invariants; the framing of the knot is that of a vector field, so it is
any one. It fails in Lean, as we formalise it, for every spin structure, vector field and 4-chain, and whether the closed curves
are counted with their complex orientation (`IsCount`) or with the signs of `IsTotalCount`. The
count at a structure is that of all its small regular perturbations, so the formula fails for the
generic structures near the complex one as well. -/
theorem not_ooguriVafa_knot : ¬ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (X : Type) [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X]
    (η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ)
    (e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) (σ : SymplecticForm 𝓘(ℝ, E) X)
    (_ : IsResolvedConifold η e σ)
    (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (hJ : IsConifoldStructure e σ J)
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (i : thickening Annulus.region → X)
    (_ : IsKnotLagrangian η (fun t => spherePoint (K.toFun 0 t))
      (fun t => fderiv ℝ spherePoint (K.toFun 0 t) (K.framing 0 t)) (e ∘ i)),
    ∃ (p₀ : Manifold.OrientedFrameBundle (thickeningOrientation Annulus.region))
      (𝔰 : Manifold.SpinStructureB _ p₀) (B : Brane J i 𝔰)
      (d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ)
      (Z : ℤ → ℤ → CountSkein Annulus.region)
      (W : YoungDiagram → CountSkein Annulus.region) (H : YoungDiagram → ℚ[T;T⁻¹]⸨X⸩),
      IsDegree e i d ∧
      (∀ A, IsCount B σ hJ.toIsAlmostComplexStructure (ofClass A)
          (CompletedSkein.of (Z (d A).1 (d A).2)) ∨
        IsTotalCount B σ hJ.toIsAlmostComplexStructure A (Z (d A).1 (d A).2)) ∧
      (∀ μ, Annulus.IsIdempotentClosure 1 framingVar⁻¹ rootVar μ (W μ) ∧
        IsColouredInvariant framingVar⁻¹ rootVar K μ (H μ)) ∧
      ∀ k m, Z k m =
        ∑ᶠ μ ∈ {μ : YoungDiagram | (μ.card : ℤ) = k}, framingCoeff m (H μ) • W μ := by
  intro hall
  obtain ⟨K, η, σ, J, hJ, i, -, -, hX, hi, h⟩ := exists_forall_ne_zero
  obtain ⟨p₀, 𝔰, B, d, Z, W, H, hd, hZ, hH, hsum⟩ := hall _ _ η _ σ hX J hJ K i hi
  exact h p₀ 𝔰 B d hd Z hZ 1 ((hsum 0 2).trans
    ((finsum_framingCoeff_smul_of_card (fun μ => (hH μ).1) (fun μ => (hH μ).2) 2).trans
      (if_neg two_ne_zero)))

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
