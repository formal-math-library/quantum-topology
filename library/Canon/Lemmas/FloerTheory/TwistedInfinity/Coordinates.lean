/-
Differences of multiplicities as coordinates on periodic domains.
-/
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.ClassShift
import Canon.Manifold3.PointedHeegaardDiagram

/-!
# Coordinates on periodic domains

The classes of discs from a generator to itself, up to multiples of the surface, are a lattice, that
of the periodic domains.  The twisted complex is over its group ring, which is the ring of Laurent
polynomials as soon as some differences of multiplicities are coordinates on the lattice.

## Main definitions

* `FloerTheory.TwistedInfinity.ArePeriodicCoordinates A B p q`: the differences at `q i` and `p i` are
  coordinates on the periodic domains of the circles in `A` and `B`.
* `FloerTheory.TwistedInfinity.AreCoordinatesAt p q x`: they are coordinates on the classes from the
  generator `x` to itself.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace FloerTheory.TwistedInfinity

/-- The differences of the values at the points `q i` and `p i` are coordinates on the periodic
domains of the circles in `A` and `B`, up to constants. -/
def ArePeriodicCoordinates {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] (A B : Set S) {b : ℕ}
    (p q : Fin b → S) : Prop :=
  (∀ f : S → ℤ, Manifold3.IsPeriodicDomain univ A B ∅ f → (∀ i, f (q i) = f (p i)) →
    ∃ c, ∀ r ∉ A ∪ B, f r = c) ∧
  ∀ g : Fin b → ℤ, ∃ f : S → ℤ, Manifold3.IsPeriodicDomain univ A B ∅ f ∧
    ∀ i, f (q i) - f (p i) = g i

/-- The differences of the multiplicities at the points `q i` and `p i` are coordinates on the
classes from the generator `x` to itself, up to multiples of the surface. -/
def AreCoordinatesAt {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} {α β : Fin d → Circle → S} {b : ℕ} (p q : Fin b → S) (x : Gen α β) :
    Prop :=
  (∀ φ ψ : Cls α β x x, (∀ i, classMultiplicity φ (q i) - classMultiplicity φ (p i) =
      classMultiplicity ψ (q i) - classMultiplicity ψ (p i)) →
    ∃ c, ∀ r ∈ offCurves (range ∘ α) (range ∘ β),
      classMultiplicity φ r = classMultiplicity ψ r + c) ∧
  ∀ g : Fin b → ℤ, ∃ φ : Cls α β x x,
    ∀ i, classMultiplicity φ (q i) - classMultiplicity φ (p i) = g i

end FloerTheory.TwistedInfinity

end
