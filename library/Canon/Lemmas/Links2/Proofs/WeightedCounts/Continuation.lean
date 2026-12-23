/-
The continuation map of links is the continuation map with powers of variables.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Continuation.ChainMap
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.Links2.Proofs.WeightedCounts.MinusTriangle
import Canon.Published2.WeightedCounts.Continuation

/-!
# Continuation maps with powers of variables

The proof that link Floer homology does not depend on the almost complex structures counts points
over the classes of index zero.  It sorts them by the monomials in the variables `U_i` and puts the
numbers together to polynomials.  The official continuation map counts strips that are holomorphic
for a family of almost complex structures, each class weighted with its monomial.  The two maps are
equal for the points of these moduli spaces.

## Main result

* `Published2.Links.WeightedCounts.continuation_map_eq`: the maps are equal.
-/

open scoped Manifold
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Link
open FloerAnalysis.Link.Continuation (Cls Idx HasExponent)

namespace Published2.Links.WeightedCounts

/-- **The continuation maps agree.**  For a diagram with numbered pairs of basepoints and a family
`K` of almost complex structures over the strip, the map that counts the points of the moduli spaces
of `K` is the official continuation map for the variables of the polynomial ring, when any two
generators are connected by finitely many strips in classes of index zero. -/
theorem continuation_map_eq {k : ℕ} {P : LinkPointed k}
    {K : ℝ → ℝ → ∀ x : SymmetricProductSpace P.D.Surface P.D.d,
      TangentSpace 𝓘(ℝ, Fin P.D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin P.D.d → ℂ) x}
    (hfin : ∀ x y : P.D.Generator, Finite (Σ φ : {φ : Cls x y // Idx φ 0},
      continuationModuli 𝓘(ℝ, Fin P.D.d → ℂ) K (torus (range ∘ P.D.lower))
        (torus (range ∘ P.D.upper)) x.1 y.1 φ.1)) :
    Continuation.map (fun x y φ => continuationModuli 𝓘(ℝ, Fin P.D.d → ℂ) K
        (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1 φ) =
      Published2.WeightedCounts.continuationMap (range ∘ P.D.lower) (range ∘ P.D.upper) P.w
        MvPolynomial.X K := by
  classical
  refine congrArg (Finsupp.linearCombination _) (funext fun x => finsum_congr fun y =>
    congrArg _ ?_)
  have hidx : ∀ φ : Cls x y, (∀ μ, Idx φ μ ↔ μ = 0) ↔ Idx φ 0 := fun φ =>
    ⟨fun h => (h 0).2 rfl, fun h μ => ⟨fun h' =>
      (DiagramClasses.existsUnique_hasClassMaslovIndex P.D.isCurveFamily_lower
        P.D.isCurveFamily_upper P.D.crosses φ).unique h' h, fun h' => h' ▸ h⟩⟩
  refine (finsum_congr fun c => congrArg _ ?_).trans
    (Published2.WeightedCounts.finsum_monomial_finsum (I := fun φ : Cls x y => ∀ μ, Idx φ μ ↔ μ = 0)
      (E := fun φ c => HasExponent φ c)
      (m := fun φ => ((continuationModuli 𝓘(ℝ, Fin P.D.d → ℂ) K (torus (range ∘ P.D.lower))
        (torus (range ∘ P.D.upper)) x.1 y.1 φ).ncard : ZMod 2)) ?_ ?_ ?_)
  · have := Continuation.finite_points hfin c x y
    refine (MinusTriangle.natCard_sigma_eq (P := fun φ : Cls x y => Idx φ 0 ∧ HasExponent φ c)
      (F := fun φ => continuationModuli 𝓘(ℝ, Fin P.D.d → ℂ) K (torus (range ∘ P.D.lower))
        (torus (range ∘ P.D.upper)) x.1 y.1 φ)).trans ?_
    simp only [hidx]
    congr!
  · have := hfin x y
    refine (Set.finite_range fun p : Σ φ : {φ : Cls x y // Idx φ 0}, continuationModuli
      𝓘(ℝ, Fin P.D.d → ℂ) K (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1 φ.1 =>
        p.1.1).subset ?_
    rintro φ ⟨hφ, hne⟩
    obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero fun h =>
      hne ((congrArg (Nat.cast (R := ZMod 2)) h).trans Nat.cast_zero)
    exact ⟨⟨⟨φ, (hφ 0).2 rfl⟩, u, hu⟩, rfl⟩
  · intro φ c hc
    rw [Published2.WeightedCounts.discWeight_eq hc, MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_fintype _ _ fun i => pow_zero _]
  · exact fun φ h => dif_neg fun ⟨n, hn⟩ => h (Finsupp.equivFunOnFinite.symm n) hn

end Published2.Links.WeightedCounts
