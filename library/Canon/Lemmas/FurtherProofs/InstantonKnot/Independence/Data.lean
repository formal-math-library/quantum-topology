/-
The instanton homology of a closed three-manifold does not depend on the data.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.Numbers
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.OfficialSystem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.NumbersValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Diffeomorphism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.ParityPart

/-!
# Instanton homology and its data

Let the bundle be odd on a closed surface in a closed connected three-manifold with an oriented
frame.  Then the differential of the instanton complex squares to zero, and the homology with its
operators and its canonical grading does not depend on the metric, the perturbation and the
orientations of the generators.

## Main results

* `FurtherProofs.InstantonKnot.nonempty_values`: the values of bordisms.
* `FurtherProofs.InstantonKnot.Marked.differential_comp_differential`: the square of the
  differential.
* `FurtherProofs.InstantonKnot.Marked.exists_equiv_homology`: the homologies for different data.
-/

open scoped Manifold ContDiff
open Set GaugeAnalysis InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **The values of bordisms** exist. -/
theorem nonempty_values : Nonempty Values :=
  have ⟨_, ho₀, hσ, hS⟩ := exists_isOfficial
  (numbers ho₀ hσ hS).nonempty_values

namespace Marked

variable {A : Marked} (hA : Nonempty (InstantonFloer.Closed.OrientedFrame A.orientation))
  {a : FloerData A.orientation A.curve} (d : OrientationData a)
include hA

/-- **The differential squares to zero.** -/
theorem differential_comp_differential : d.differential ∘ₗ d.differential = 0 := by
  obtain ⟨ε, hε⟩ := d.exists_isParity A.isTransverseCurve
  obtain ⟨o, ho, -⟩ := exists_isOfficial
  let N : FloerSlice := .ofData d hε hA
  exact N.matrix_injective ((N.matrix_mul_matrix _ _).symm.trans (ho N).differential_mul_self)

/-- **The homologies for different data** are isomorphic.  The isomorphism respects the operators
and the even and the odd part. -/
theorem exists_equiv_homology {b : FloerData A.orientation A.curve} (d' : OrientationData b) :
    ∃ L : d.homology ≃ₗ[ℂ] d'.homology,
      (∀ θ, IsCircleMap θ → ∀ x, L (d.muOfMap θ x) = d'.muOfMap θ (L x)) ∧
      (∀ x, L (d.muPoint x) = d'.muPoint (L x)) ∧
        ∀ q, ∀ x ∈ d.parityPart q, L x ∈ d'.parityPart q := by
  obtain ⟨V⟩ := nonempty_values
  obtain ⟨ε, hε⟩ := exists_isCanonicalParity d
  obtain ⟨ε', hε'⟩ := exists_isCanonicalParity d'
  obtain ⟨L, h1, h2, h3⟩ := V.exists_equiv_of_orientedFrame hA hA (.refl (𝓡 3) A.Y ∞)
    A.orientation.preservesAt_id (by
      rw [Diffeomorph.coe_refl, image_id, symmDiff_self]
      exact boundsModTwo_empty) d d'
  refine ⟨L, h1, h2, ?_⟩
  rw [parityPart_eq_degreePart hε, parityPart_eq_degreePart hε']
  exact h3 ε ε' hε hε'

end Marked

end FurtherProofs.InstantonKnot
