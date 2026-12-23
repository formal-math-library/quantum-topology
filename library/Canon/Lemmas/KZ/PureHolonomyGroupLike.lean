/-
The values of the Knizhnik–Zamolodchikov holonomy are group-like.
-/
import Canon.Algebra.Lie.UniversalEnveloping.HopfAlgebra
import Canon.Lemmas.Braid.Magnus.TensorFiltration
import Canon.Lemmas.ChordDiagram.DrinfeldKohnoComul
import Canon.Lemmas.KZ.PureHolonomy
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Group-like values of the holonomy of pure braids

An algebra map that splits every chord into two commuting summands takes the holonomy of a class
of loops to the product of the two images.  Consequently the holonomy, read in the universal
enveloping algebra of the Drinfeld–Kohno Lie algebra, is group-like: in each degree `d` its
comultiplication is the sum of the tensor products of its terms of degrees `i` and `j` with
`i + j = d`, and its counit is `1`.

## Main results

* `KZ.map_component_loopHolonomy_of_primitive`.
* `KZ.chordsComul_component_loopHolonomy`, `KZ.tensorTerm_comul_loopHolonomy`: compatibility
  with the comultiplication of the group algebra.
-/

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra GradedCompletion
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace KZ

variable {n : ℕ} {x : TopCat.configurationSpace (Fin n) ℂ}

/-- **Group-like values.** An algebra map that sends every chord to the sum of its images under
two maps with commuting images sends the term of degree `d` of the holonomy to the sum over
`i + j = d` of the products of the images of the terms of degrees `i` and `j`. -/
theorem map_component_loopHolonomy_of_primitive {C : Type*} [Ring C] [Algebra ℂ C]
    (φ ι₀ ι₁ : HorizontalAlgebra ℂ n →ₐ[ℂ] C)
    (hcomm : ∀ a b c d, Commute (ι₀ (chordFamily ℂ n a b)) (ι₁ (chordFamily ℂ n c d)))
    (hφ : ∀ a b, φ (chordFamily ℂ n a b) = ι₀ (chordFamily ℂ n a b) + ι₁ (chordFamily ℂ n a b))
    (p : (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) x)ᵐᵒᵖ) (d : ℕ) :
    φ (component (HorizontalAlgebra.gradedPart ℂ n) d (loopHolonomy x p)) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal d,
        ι₀ (component (HorizontalAlgebra.gradedPart ℂ n) ij.1 (loopHolonomy x p)) *
          ι₁ (component (HorizontalAlgebra.gradedPart ℂ n) ij.2 (loopHolonomy x p)) := by
  obtain ⟨p⟩ := p
  induction p using Path.Homotopic.Quotient.ind with
  | mk γ =>
    have h := congrArg (PowerSeries.coeff d)
      (map_pathTransport_of_primitive (isAlgFlat_chordFamily n) φ ι₀ ι₁ hcomm hφ γ)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_map] at h
    simp only [PowerSeries.coeff_map] at h
    exact h

/-- The comultiplication of chord diagrams takes the term of degree `d` of the holonomy to the
sum of the tensor products of its terms of degrees `i` and `j` with `i + j = d`. -/
theorem chordsComul_component_loopHolonomy
    (p : (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) x)ᵐᵒᵖ) (d : ℕ) :
    chordsComul ℂ n (component (HorizontalAlgebra.gradedPart ℂ n) d (loopHolonomy x p)) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal d,
        component (HorizontalAlgebra.gradedPart ℂ n) ij.1 (loopHolonomy x p) ⊗ₜ[ℂ]
          component (HorizontalAlgebra.gradedPart ℂ n) ij.2 (loopHolonomy x p) := by
  have h := map_component_loopHolonomy_of_primitive (chordsComul ℂ n)
    Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight
    (fun a b c d => by simp [commute_iff_eq]) (fun a b => chordsComul_chordFamily a b) p d
  simpa only [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] using h

/-- **The holonomy respects the comultiplications.** The term of total degree `d` of the tensor
square of the holonomy at the comultiplication of an element of the group algebra of pure braids is
the comultiplication of the term of degree `d` of its holonomy. -/
theorem tensorTerm_comul_loopHolonomy
    (ψ : ↥(Braid.PureBraidGroup n) →*
      (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) x)ᵐᵒᵖ)
    (d : ℕ) (a : MonoidAlgebra ℂ ↥(Braid.PureBraidGroup n)) :
    Braid.tensorTerm ((loopHolonomy x).comp ψ) d (Coalgebra.comul a) =
      chordsComul ℂ n (component (HorizontalAlgebra.gradedPart ℂ n) d
        (GroupAlgebra.lin ℂ ((loopHolonomy x).comp ψ) a)) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, map_add, map_add, map_add, hy, hz]
  | single g c =>
    have e : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : ℂ) := by simp
    have h1 : Coalgebra.comul (MonoidAlgebra.single g (1 : ℂ)) =
        MonoidAlgebra.single g (1 : ℂ) ⊗ₜ[ℂ] MonoidAlgebra.single g 1 := by
      simp
    rw [e, map_smul, map_smul, map_smul, map_smul, map_smul, h1, Braid.tensorTerm_tmul]
    simp only [GroupAlgebra.lin_single, one_smul, MonoidHom.comp_apply,
      chordsComul_component_loopHolonomy]

end KZ

end
