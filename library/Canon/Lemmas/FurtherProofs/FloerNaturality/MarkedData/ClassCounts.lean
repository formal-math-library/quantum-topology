/-
Counts of discs in the classes with a property of their multiplicities.
-/
import Canon.HeegaardFloer.Holomorphic.Flavour

/-!
# Counts of discs by the multiplicities of their classes

The discs of index one can be counted in all classes whose indices and multiplicities have a given
property.  The counts of one level, and those of discs weighted by their multiplicities, are of this
kind.

## Main definitions

* `FurtherProofs.FloerNaturality.classCount`: the counts.

## Main results

* `FurtherProofs.FloerNaturality.levelCount_eq_of_classCount`: equal counts give equal levels.
-/

open HeegaardFloer
open scoped Manifold

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {S S' Z : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}

/-- The number modulo two of the discs of index one in the classes with the property `Q` of their
indices and of their multiplicities at the points `f z`. -/
def classCount (f : Z → S) (a b : Fin d → Set S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x y : SymmetricProductSpace S d) (Q : (ℤ → Prop) → (Z → ℤ → Prop) → Prop) : ZMod 2 :=
  diskCount SymmetricProductSpace.mk a b J x y fun φ => Q
    (HasClassMaslovIndex SymmetricProductSpace.mk a b φ)
    fun z => HasClassMultiplicity SymmetricProductSpace.mk a b (f z) φ

/-- Paths with the same counts by classes have the same counts of each level. -/
theorem levelCount_eq_of_classCount {f : Z → S} {f' : Z → S'} {a b : Fin d → Set S}
    {a' b' : Fin d → Set S'}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {J' : ℝ → ∀ x : SymmetricProductSpace S' d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {x y : SymmetricProductSpace S d} {x' y' : SymmetricProductSpace S' d}
    (h : ∀ Q, classCount f a b J x y Q = classCount f' a' b' J' x' y' Q) (z : Z) (n : ℤ) :
    levelCount SymmetricProductSpace.mk a b (f z) J x y n =
      levelCount SymmetricProductSpace.mk a' b' (f' z) J' x' y' n := by
  unfold levelCount
  split_ifs with hn
  · rfl
  · exact h fun I M => (∀ μ, I μ → μ = 1) ∧ ∀ k, M z k ↔ k = n

end FurtherProofs.FloerNaturality

end
