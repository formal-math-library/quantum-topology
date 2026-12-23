/-
The printed formula of Ooguri and Vafa for the unknot, as we read and formalise it, fails in Lean.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.ColouredKnot
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Proofs.ClosedCounts

/-!
# The printed formula of Ooguri and Vafa for the unknot: a counterexample to our formal reading

Let `L` be the Lagrangian of a knot in the resolved conifold.  Ekholm and Shende, *Colored HOMFLYPT
counts holomorphic curves*, p. 5, claim that the skein-valued count of the holomorphic curves with
boundary on `L` is `∑ H_μ W_μ`, the sum over all partitions `μ`.  Here this is read for the unknot
with framing zero and at `Q = a ^ 2`.  The count is the sum over all bare curves, closed ones
included (*Skeins on branes*, pp. 14, 15), and for each winding number around `L` it is an element
of the skein, with a power of `Q` for each degree over `ℂP¹`.  **With this count the formula is
false**, whatever the 4-chain and the sign of the closed curves.

**The witness.**  Let the unknot be the unit circle in the plane, and let the resolved conifold
carry its complex structure.  Compare the parts of winding number zero.

* On the right only the empty partition counts.  It gives the empty link.
* On the left closed curves of every degree `D` count.  For the solutions of a small perturbation
  are closed and near `ℂP¹`, and those with the greatest Euler characteristic are disjoint unions of
  `D` spheres.  Their number, with signs and weights, is `1 / D!`: it is `1` for `D = 1`, and for
  two copies of the conifold it can be found in two ways.

So infinitely many powers of `Q` occur, and `Q = a ^ 2` cannot even be put in.  With `Q` as a
variable our formal reading of the formula fails in Lean as well: `FurtherProofs.not_ooguriVafa_knot`.  The authors' own
theorem on the conifold, *Skeins on branes*, p. 47, is about the quotient of the count by that of
the closed curves; we read the formula without this divisor as a likely misprint.  Our reading is
`FurtherProofs.ooguriVafa_unknot`.

## Main result

* `FurtherProofs.not_ooguriVafa_unknot`: **the printed formula for the unknot, as we read and formalise it, fails in Lean.**
-/

open AlgebraicTopology ConifoldTransition Set SkeinCount
open Homfly hiding thickening
open scoped ContDiff LaurentPolynomial LaurentSeries Manifold

namespace FurtherProofs

open OoguriVafa

/-- **The printed formula of Ooguri and Vafa for the unknot, as we read and formalise it, fails in Lean.** For every admissible almost
complex structure it equates the count of all bare curves, closed ones included, at `Q = a ^ 2` with
the sum of the coloured invariants. It fails in Lean, as we formalise it, for every spin structure, vector field and 4-chain, and
whether the closed curves are counted with their complex orientation (`IsCount`) or with the signs
of `IsTotalCount`. The count at a structure is that of all its small regular perturbations. -/
theorem not_ooguriVafa_unknot : ¬ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (X : Type) [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X]
    (η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ)
    (e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) (σ : SymplecticForm 𝓘(ℝ, E) X)
    (_ : IsResolvedConifold η e σ)
    (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (hJ : IsConifoldStructure e σ J)
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (_ : K.toLink.IsUnknot)
    (_ : K.IsSelfLinkingNumber 0)
    (i : thickening Annulus.region → X)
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
      ∀ k, {m | Z k m ≠ 0}.Finite ∧
        ∑ᶠ m, (↑(framingVar ^ m) : ℚ[T;T⁻¹]⸨X⸩) • Z k m =
          ∑ᶠ μ ∈ {μ : YoungDiagram | (μ.card : ℤ) = k}, H μ • W μ := by
  intro hall
  obtain ⟨K, η, σ, J, hJ, i, hK, hK0, hX, hi, h⟩ := exists_forall_ne_zero
  obtain ⟨p₀, 𝔰, B, d, Z, W, H, hd, hZ, -, hsum⟩ := hall _ _ η _ σ hX J hJ K hK hK0 i hi
  exact infinite_of_injective_forall_mem (f := fun D : ℕ => 2 * (D : ℤ))
    (fun a b hab => by simpa using hab) (h p₀ 𝔰 B d hd Z hZ) (hsum 0).1

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
