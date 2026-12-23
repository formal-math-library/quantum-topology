/-
The broken pairs of the gluing theorem are the broken flow-lines.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.Reduction
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Published2.BrokenFlowlines

/-!
# Broken pairs

In the proofs of the gluing theorem the ends of the moduli space of a class `φ` belong to the pairs
of orbits of holomorphic disks in two classes of index one, free of the basepoints, that make `φ`
together.  These pairs are the official broken flow-lines in the class `φ`.

## Main result

* `Published2.Links.BrokenPairs.exists_equiv`
-/

open scoped Manifold
open Set HeegaardFloer FloerAnalysis FloerAnalysis.GLUB Published2.IndexOneDisks

namespace Published2.Links.BrokenPairs

variable {D : PointedDiagram}

/-- In a pointed diagram a class that has one as a Maslov index and multiplicity zero at the
basepoints has the official Maslov index one and multiplicities zero: it has no second index. -/
theorem isIndexOneOver {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hw : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1) :
    IsIndexOneOver (range ∘ D.lower) (range ∘ D.upper) D.w 0 φ :=
  ⟨fun _ => ⟨fun h => (DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ).unique h hμ, fun h => h ▸ hμ⟩, hw⟩

/-- **Broken pairs are broken flow-lines**, with the same middle points, the same classes and the
same orbits of holomorphic disks. -/
theorem exists_equiv (J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p) {x z : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1) :
    ∃ e : BrokenPair D J φ ≃ BrokenFlowlines (range ∘ D.lower) (range ∘ D.upper) J D.w φ,
      ∀ y φ₁ φ₂ u v, e ⟨y, φ₁, φ₂, u, v⟩ = ⟨y, (⟨⟨φ₁.1, isIndexOneOver φ₁.2.1 φ₁.2.2⟩, u⟩,
        ⟨⟨φ₂.1, isIndexOneOver φ₂.2.1 φ₂.2.2.1⟩, v⟩), φ₂.2.2.2⟩ :=
  ⟨{  toFun := fun ⟨y, φ₁, φ₂, u, v⟩ => ⟨y, (⟨⟨φ₁.1, isIndexOneOver φ₁.2.1 φ₁.2.2⟩, u⟩,
        ⟨⟨φ₂.1, isIndexOneOver φ₂.2.1 φ₂.2.2.1⟩, v⟩), φ₂.2.2.2⟩
      invFun := fun ⟨y, (⟨φ₁, u⟩, ⟨φ₂, v⟩), h⟩ => ⟨y, ⟨φ₁.1, φ₁.2.2, (φ₁.2.1 1).2 rfl⟩,
        ⟨φ₂.1, φ₂.2.2, (φ₂.2.1 1).2 rfl, h⟩, u, v⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }, fun _ _ _ _ _ => rfl⟩

end Published2.Links.BrokenPairs
