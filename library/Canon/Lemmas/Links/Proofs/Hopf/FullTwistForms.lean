import Canon.Hopf.Clasp
import Canon.Lemmas.Links.Proofs.Hopf.RibbonElement
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FullTwistValue

/-!
# Full twist forms of a ribbon Hopf algebra

Two definitions of a pair of full twist forms on a ribbon Hopf algebra ask for two ad-invariant
functionals that send the first factor of the clasp to the ribbon element and to its inverse. In
`Hopf.IsFullTwistForms` the clasp is the element `(S ⊗ id)(R₂₁ R)`; in `Canon.IsFullTwistForms` it
is the universal invariant of the clasp tangle, computed from its diagram. Over a field the same
pairs satisfy both definitions.

## Main results

* `Published.Links.FullTwistForms.isFullTwistForms_iff`: the full twist forms are the same.
-/

open scoped TensorProduct
open HopfAlgebra

namespace Published.Links.FullTwistForms

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}

/-- A functional on the first factor of the element `Hopf.claspElement` is, after the antipode, the
value of the Drinfeld map. -/
theorem lid_rTensor_claspElement (T : H →ₗ[k] k) :
    TensorProduct.lid k H (T.rTensor H (Hopf.claspElement k R)) =
      Canon.drinfeldMap R (T ∘ₗ antipode k) := by
  rw [Hopf.claspElement, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  rfl

/-- **Full twist forms.** In a Hopf algebra over a field with universal R-matrix `R` and ribbon
element `v` the pairs of functionals `Canon.IsFullTwistForms` are the pairs
`Hopf.IsFullTwistForms`. -/
theorem isFullTwistForms_iff (hv : Canon.IsRibbonElement R v) {Tp Tm : H →ₗ[k] k} :
    Canon.IsFullTwistForms hv Tp Tm ↔ Hopf.IsFullTwistForms k R v Tp Tm := by
  have hinv : Ring.inverse v = ((hv.isUnit.unit⁻¹ : Hˣ) : H) :=
    Ring.inverse_of_isUnit hv.isUnit
  rw [Canon.isFullTwistForms_iff, ← lid_rTensor_claspElement, ← lid_rTensor_claspElement, ← hinv]
  exact ⟨fun h => ⟨(RibbonElement.isRibbonElement_iff R v).1 hv, h.1, h.2.1, h.2.2.1, h.2.2.2⟩,
    fun h => ⟨h.isAdInvariant_pos, h.isAdInvariant_neg, h.apply_pos, h.apply_neg⟩⟩

/-- `Hopf.IsFullTwistForms` contains the condition that `v` is a ribbon element for `R`, which
`Canon.IsFullTwistForms` takes as given. -/
theorem isFullTwistForms_iff_exists {Tp Tm : H →ₗ[k] k} :
    Hopf.IsFullTwistForms k R v Tp Tm ↔
      ∃ hv : Canon.IsRibbonElement R v, Canon.IsFullTwistForms hv Tp Tm :=
  ⟨fun h => ⟨(RibbonElement.isRibbonElement_iff R v).2 h.isRibbonElement,
    (isFullTwistForms_iff _).2 h⟩, fun ⟨hv, h⟩ => (isFullTwistForms_iff hv).1 h⟩

end Published.Links.FullTwistForms
