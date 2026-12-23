/-
Open books with strips whose diagrams have the same classes.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.StripBook
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.CarriedClasses

/-!
# Open books that share their classes

Two open books with strips *share their classes* if at almost every height moves carry the classes
on the distinguished generators of the diagrams of each book to such classes of the other.

## Main definitions

* `FurtherProofs.ContactClass.ShareClasses o w T ρ δ F T' ρ' δ' F'`: the two books share their
  classes.
* `FurtherProofs.ContactClass.HasClassesOf T ρ δ F v x`: the book has the classes on the generator
  `x` at the vertex `v`.
-/

open Set FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

open IsContactDiagram (IsPageTurn)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] {n n' d d' : ℕ}
  {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) M n'}

/-- At almost every height moves carry the classes on the distinguished generators of the open book
with the strips `F` to such classes of the one with the strips `F'`, and back. -/
def ShareClasses (o : Manifold.Orientation (𝓡 3) M) (w : M) (T : Knot.Tube L) (ρ : M → ℂ) (δ : ℝ)
    (F : Fin d → ℝ × ℝ → M) (T' : Knot.Tube L') (ρ' : M → ℂ) (δ' : ℝ) (F' : Fin d' → ℝ × ℝ → M) :
    Prop :=
  ∀ᵐ c : ℝ, |c| < 1 / 4 → ∀ {s : Manifold.VectorFieldClass (𝓡 3) M}
    {v v' : FloerVertex (reversedBased o w) Flavour.hat s} {H H' : ℝ → M ≃ₜ M}
    {x : v.diagram.Generator} {x' : v'.diagram.Generator}, IsPageTurn L ρ H → IsPageTurn L' ρ' H' →
      IsBookGenerator T ρ δ F H c v.diagram x → IsBookGenerator T' ρ' δ' F' H' c v'.diagram x' →
        CarriesClasses v {x} v' {x'} ∧ CarriesClasses v' {x'} v {x}

/-- At small heights moves carry the classes on the distinguished generators of the open book with
the strips `F` to the classes on the generator `x` at the vertex `v`, and back. -/
def HasClassesOf {o : Manifold.Orientation (𝓡 3) M} {w : M} (T : Knot.Tube L) (ρ : M → ℂ) (δ : ℝ)
    (F : Fin d → ℝ × ℝ → M) {s : Manifold.VectorFieldClass (𝓡 3) M}
    (v : FloerVertex (reversedBased o w) Flavour.hat s) (x : v.diagram.Generator) : Prop :=
  ∃ η > 0, ∀ c : ℝ, |c| < η → ∀ (v' : FloerVertex (reversedBased o w) Flavour.hat s)
    (H : ℝ → M ≃ₜ M) (x' : v'.diagram.Generator), IsPageTurn L ρ H →
      IsBookGenerator T ρ δ F H c v'.diagram x' →
        CarriesClasses v {x} v' {x'} ∧ CarriesClasses v' {x'} v {x}

end FurtherProofs.ContactClass
