/-
Paths that are split on two cores, with the structure of the second scaled near given tuples.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.Lemmas.FloerAnalysis.Stab.BlockChart
import Canon.Lemmas.FloerAnalysis.Stab.ScaledPath

/-!
# Scaled split paths

Let `C` and `K` be disjoint parts of a surface, the left and the right core.  A tuple with `dL`
points in `C` and `dR` in `K` is a pair of tuples.  A path of structures on the symmetric product
is split over a path `J` of the right tuples when on such pairs it is multiplication by `i` on the
left times `J` scaled towards `i` by one smooth cut-off of the left tuple, which is trivial unless
that tuple lies in a given set `U`, and when it is multiplication by `i` at all other tuples.  In
applications `U` is a small neighbourhood of the left tuples with a marked point, a repeated point
or a point outside the interior of `C`: so the path can be the complex structure near the marks and
can be continuous at the edge of the box.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsScaledSplit`: these paths.
-/

open Set SymmetricProductSpace HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {dL dR : ℕ}

/-- The pairs of a tuple of the left core and a tuple of the right core. -/
def coreBox (C K : Set S) :
    Set (SymmetricProductSpace S dL × SymmetricProductSpace S dR) :=
  {q | (∀ a ∈ points q.1, a ∈ C) ∧ ∀ a ∈ points q.2, a ∈ K}

/-- **Scaled split paths.**  For one smooth cut-off of the left tuples, which is zero at those
with a point outside `C` and one outside `U`, `P` is on the pairs of the two cores multiplication
by `i` times `J` scaled by the cut-off, and at the other tuples it is multiplication by `i`. -/
def IsScaledSplit (C K : Set S) (J : EndomorphismPath 𝓘(ℝ, Fin dR → ℂ) (SymmetricProductSpace S dR))
    (U : Set (SymmetricProductSpace S dL))
    (P : EndomorphismPath 𝓘(ℝ, Fin (dL + dR) → ℂ) (SymmetricProductSpace S (dL + dR))) : Prop :=
  ∃ χ : SymmetricProductSpace S dL → ℝ, ContMDiff 𝓘(ℝ, Fin dL → ℂ) 𝓘(ℝ, ℝ) ∞ χ ∧
    (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, (∃ p ∈ points x, p ∉ C) → χ x = 0) ∧
    (∀ x ∉ U, χ x = 1) ∧
    ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ q ∈ coreBox (dL := dL) (dR := dR) C K, ∀ (v : Fin dL → ℂ) (τ : Fin dR → ℂ),
        P s (Stab.appendTuple q)
            (mfderiv ((𝓘(ℝ, Fin dL → ℂ)).prod 𝓘(ℝ, Fin dR → ℂ)) 𝓘(ℝ, Fin (dL + dR) → ℂ)
              Stab.appendTuple q ((v, τ) : (Fin dL → ℂ) × (Fin dR → ℂ))) =
          mfderiv ((𝓘(ℝ, Fin dL → ℂ)).prod 𝓘(ℝ, Fin dR → ℂ)) 𝓘(ℝ, Fin (dL + dR) → ℂ)
            Stab.appendTuple q ((Complex.I • v,
              Scaling.scaleToI (E := Fin dR → ℂ) (χ q.1) (Scaling.modelMap (J s q.2)) τ) :
                (Fin dL → ℂ) × (Fin dR → ℂ))) ∧
      ∀ z ∉ Stab.appendTuple '' coreBox (dL := dL) (dR := dR) C K, ∀ v : Fin (dL + dR) → ℂ,
        P s z v = Complex.I • v

end FloerTheory.BorderedUniqueness

end
