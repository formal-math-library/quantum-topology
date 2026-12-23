/-
The closed forms of sums and products of field theories of dimension 0|1.
-/
import Canon.Lemmas.FurtherNotions.Superfamily.FormsProduct
import Canon.Lemmas.Supergeometry.Concordance

/-!
# Sums and products of field theories, as forms

A field theory of dimension `0|1` over a manifold is a closed form.  If the values of a theory on
connected families are the sums of the values of two others, its form is the sum of their forms; if
they are the products, its form is the wedge product.

## Main results

* `FurtherTheorems.StolzTeichner.closedForm_eq_add`: the form of a sum.
* `FurtherTheorems.StolzTeichner.closedForm_eq_wedge`: the form of a product.
-/

open CategoryTheory Manifold Supermanifold
open Supermanifold.EuclideanFieldTheory
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

universe u uE uH

namespace FurtherTheorems.StolzTeichner

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X] {m n : ℤ}

/-- The form of a theory is read off on any universal family. -/
theorem closedForm_eq_forms (U : UniversalOddPath I X) (Φ : EuclideanFieldTheory n I X) :
    Φ.closedForm.1 = (U.forms (Φ.onPath U.eval)).1 :=
  (Φ.hasValue_closedForm U).symm

/-- **The form of a sum of theories is the sum of their forms.** -/
theorem closedForm_eq_add {Φ Ψ Θ : EuclideanFieldTheory n I X}
    (h : ∀ {S : Supermanifold.{u}} (P : OddPath I X S), Θ.onPath P =
      Φ.onPath P + Ψ.onPath P) :
    Θ.closedForm = Φ.closedForm + Ψ.closedForm := by
  obtain ⟨U⟩ := OddTangent.nonempty_universalOddPath I X
  refine Subtype.ext ?_
  rw [Submodule.coe_add, closedForm_eq_forms U, closedForm_eq_forms U Φ, closedForm_eq_forms U Ψ,
    h, map_add]
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [SecondCountableTopology X] in
/-- The value on a connected family is pulled back from the universal one. -/
theorem value_single_of_universal (U : UniversalOddPath I X) (Φ : EuclideanFieldTheory n I X)
    {S : Supermanifold.{u}} (P : OddPath I X S) :
    Φ.onPath P = (U.classify P).onGlobal (Φ.onPath U.eval) := by
  rw [← Φ.onPath_comp, U.comp_classify]

/-- **The form of a product of theories is the wedge product of their forms.** -/
theorem closedForm_eq_wedge {Φ : EuclideanFieldTheory m I X} {Ψ : EuclideanFieldTheory n I X}
    {k : ℤ} {Θ : EuclideanFieldTheory k I X}
    (h : ∀ {S : Supermanifold.{u}} (P : OddPath I X S), Θ.onPath P =
      Φ.onPath P * Ψ.onPath P)
    (r : ℕ) (x : X) (v : Fin r → TangentSpace I x) :
    Θ.closedForm.1 r x v = ∑ k : Finset.antidiagonal r,
      wedgeForms (Φ.closedForm.1 k.1.1) (Ψ.closedForm.1 k.1.2) x
        (v ∘ Fin.cast (Finset.mem_antidiagonal.1 k.2)) := by
  obtain ⟨U⟩ := OddTangent.nonempty_universalOddPath I X
  rw [closedForm_eq_forms U, closedForm_eq_forms U Φ, closedForm_eq_forms U Ψ, h]
  exact FurtherNotions.Superfamily.forms_mul U _ _ r x v

end FurtherTheorems.StolzTeichner
