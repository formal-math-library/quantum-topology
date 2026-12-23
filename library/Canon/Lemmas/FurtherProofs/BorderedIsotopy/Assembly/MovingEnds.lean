/-
The ends of the one-dimensional spaces of twisted curves.
-/
import Canon.BorderedFloer.CurveEnds
import Canon.FloerAnalysis.Translation
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Setup

/-!
# Ends of one-dimensional spaces of twisted curves

A one-dimensional space of embedded twisted curves can end in two stories, of which one is twisted
and the other is a curve up to translation, of the static twist below or of the diagram itself
above.  Or it loses at east infinity a join component, an odd shuffle component, or the height
between two neighbouring levels; then a twisted curve of index zero remains.

## Main definitions

* `BorderedFloer.Isotopy.TwistedDiagram.lowerOrbits`: the static curves below, up to translation.
* `BorderedFloer.Isotopy.TwistedDiagram.lowerEnds`, `BorderedFloer.Isotopy.TwistedDiagram.upperEnds`:
  the ends in two stories.
* `BorderedFloer.Isotopy.TwistedDiagram.joinEnds`,
  `BorderedFloer.Isotopy.TwistedDiagram.oddShuffleEnds`,
  `BorderedFloer.Isotopy.TwistedDiagram.collisionEnds`: the ends at east infinity.
-/

open Set HeegaardFloer

noncomputable section

namespace BorderedFloer.Isotopy.TwistedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : TwistedDiagram Z) (J : H.StructureFamily)
  (x y : H.Generator) (n : H.Surface → ℤ) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k))))

/-- The tautological maps of the embedded curves of the static twist below, up to translation. -/
def lowerOrbits :
    Set (Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) :=
  (fun v => range fun τ => FloerAnalysis.translate τ v) '' tautMaps H.bot J x y n ρs

/-- The ends with a static story of index one below a twisted one of index zero. -/
def lowerEnds : Set (H.Generator × ℕ ×
    Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) ×
    C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) :=
  {e | e.2.1 ≤ ρs.length ∧ ∃ n₁ n₂ : H.Surface → ℤ,
    (∀ a ∉ H.alphaSet ∪ H.betaSet, n₁ a + n₂ a = n a) ∧
      H.embeddedIndex x e.1 n₁ (ρs.take e.2.1) = 1 ∧
      H.embeddedIndex e.1 y n₂ (ρs.drop e.2.1) = 0 ∧
      e.2.2.1 ∈ H.lowerOrbits J x e.1 n₁ (ρs.take e.2.1) ∧
      e.2.2.2 ∈ tautMaps H J e.1 y n₂ (ρs.drop e.2.1)}

/-- The ends with a story of index one of the diagram above a twisted one of index zero. -/
def upperEnds : Set (H.Generator × ℕ ×
    C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) ×
    Set (Set (H.Surface × ℂ))) :=
  {e | e.2.1 ≤ ρs.length ∧ ∃ n₁ n₂ : H.Surface → ℤ,
    (∀ a ∉ H.alphaSet ∪ H.betaSet, n₁ a + n₂ a = n a) ∧
      H.embeddedIndex x e.1 n₁ (ρs.take e.2.1) = 0 ∧
      H.embeddedIndex e.1 y n₂ (ρs.drop e.2.1) = 1 ∧
      e.2.2.1 ∈ tautMaps H J x e.1 n₁ (ρs.take e.2.1) ∧
      e.2.2.2 ∈ H.imageModuliSpace J e.1 y n₂ (ρs.drop e.2.1)}

/-- The ends at which a join component is lost: a weak splitting of the chords of one level. -/
def joinEnds : Set (ℕ × Finset (Fin (4 * k) × Fin (4 * k)) ×
    C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) :=
  {e | ∃ h : e.1 < ρs.length, IsWeakSplitting ρs[e.1] e.2.1 ∧
    H.embeddedIndex x y n (ρs.set e.1 e.2.1) = 0 ∧
      e.2.2 ∈ tautMaps H J x y n (ρs.set e.1 e.2.1)}

/-- The ends at which an odd shuffle component is lost: a weak shuffle of the chords of one
level. -/
def oddShuffleEnds : Set (ℕ × Finset (Fin (4 * k) × Fin (4 * k)) ×
    C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) :=
  {e | ∃ h : e.1 < ρs.length, IsWeakShuffle ρs[e.1] e.2.1 ∧
    H.embeddedIndex x y n (ρs.set e.1 e.2.1) = 0 ∧
      e.2.2 ∈ tautMaps H J x y n (ρs.set e.1 e.2.1)}

/-- The ends at which two neighbouring levels collide, without loss of a chord. -/
def collisionEnds : Set (ℕ ×
    C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) :=
  {e | ∃ h : e.1 + 1 < ρs.length,
    let ρ := ρs[e.1]
    let σ := ρs[e.1 + 1]
    let ρs' := ρs.take e.1 ++ joinChordSets ρ σ :: ρs.drop (e.1 + 2)
    (joinChordSets ρ σ).card + (composablePairs ρ σ).card = ρ.card + σ.card ∧
      H.embeddedIndex x y n ρs' = 0 ∧ e.2 ∈ tautMaps H J x y n ρs'}

/-- The analytic theorem for the structure `J`: the classes of index zero have finitely many
twisted curves, and those of index one finitely many ends, evenly many in all. -/
def HasEvenEnds : Prop :=
  ∀ (x y : H.Generator) (n : H.Surface → ℤ) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))),
    (∀ ρ ∈ ρs, ρ.Nonempty) → IsStronglyBoundaryMonotone Z (H.occupied x) ρs →
      (H.embeddedIndex x y n ρs = 0 → (tautMaps H J x y n ρs).Finite) ∧
      (H.embeddedIndex x y n ρs = 1 →
        ((H.lowerEnds J x y n ρs).Finite ∧ (H.upperEnds J x y n ρs).Finite ∧
          (H.joinEnds J x y n ρs).Finite ∧ (H.oddShuffleEnds J x y n ρs).Finite ∧
          (H.collisionEnds J x y n ρs).Finite) ∧
        Even ((H.lowerEnds J x y n ρs).ncard + (H.upperEnds J x y n ρs).ncard +
          (H.joinEnds J x y n ρs).ncard + (H.oddShuffleEnds J x y n ρs).ncard +
          (H.collisionEnds J x y n ρs).ncard))

end BorderedFloer.Isotopy.TwistedDiagram
