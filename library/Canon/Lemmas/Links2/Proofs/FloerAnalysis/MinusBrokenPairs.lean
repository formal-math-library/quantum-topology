/-
The pairs of discs in the square of the minus differential are the broken flow-lines.
-/
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.MINUS.SquareZero
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Published2.BrokenFlowlines

/-!
# The pairs of discs in the square of the minus differential

The proof that the minus differential of a pointed diagram has square zero sorts the pairs of
consecutive discs of index one by the classes that they make together; the discs may pass over the
basepoints.  These pairs are the official broken flow-lines without basepoints.

## Main result

* `Published2.Links.MinusBrokenPairs.exists_equiv`
-/

open scoped Manifold
open Set HeegaardFloer FloerAnalysis FloerAnalysis.MinusDifferential Published2.IndexOneDisks

namespace Published2.Links.MinusBrokenPairs

variable {D : PointedDiagram}

/-- In a pointed diagram a class that has one as a Maslov index has the official Maslov index one:
it has no second index.  Without basepoints there is no condition on multiplicities. -/
theorem isIndexOneOver (w : Fin 0 → D.Surface) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1) :
    IsIndexOneOver (range ∘ D.lower) (range ∘ D.upper) w 0 φ :=
  ⟨fun _ => ⟨fun h => (DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ).unique h hμ, fun h => h ▸ hμ⟩, fun i => i.elim0⟩

/-- **The pairs of discs in the square of the minus differential are the broken flow-lines** for the
empty family of basepoints, in every class `φ` of a pointed diagram, with the same middle points,
the same classes and the same orbits of holomorphic disks. -/
theorem exists_equiv (J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    (w : Fin 0 → D.Surface) {x z : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1) :
    ∃ e : BrokenPair D J φ ≃ BrokenFlowlines (range ∘ D.lower) (range ∘ D.upper) J w φ,
      ∀ y φ₁ φ₂ u v, e ⟨y, φ₁, φ₂, u, v⟩ = ⟨y, (⟨⟨φ₁.1, isIndexOneOver w φ₁.2⟩, u⟩,
        ⟨⟨φ₂.1, isIndexOneOver w φ₂.2.1⟩, v⟩), φ₂.2.2⟩ :=
  ⟨{  toFun := fun ⟨y, φ₁, φ₂, u, v⟩ => ⟨y, (⟨⟨φ₁.1, isIndexOneOver w φ₁.2⟩, u⟩,
        ⟨⟨φ₂.1, isIndexOneOver w φ₂.2.1⟩, v⟩), φ₂.2.2⟩
      invFun := fun ⟨y, (⟨φ₁, u⟩, ⟨φ₂, v⟩), h⟩ => ⟨y, ⟨φ₁.1, (φ₁.2.1 1).2 rfl⟩,
        ⟨φ₂.1, (φ₂.2.1 1).2 rfl, h⟩, u, v⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }, fun _ _ _ _ _ => rfl⟩

end Published2.Links.MinusBrokenPairs
