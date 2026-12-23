/-
The group beneath the homology over the polynomials.
-/
import Canon.Lemmas.HeegaardFloer.PolynomialHomology

/-!
# The group beneath the homology over the polynomials

The homology of an endomorphism `δ` is a module over the polynomials when the variable acts by an
endomorphism that commutes with `δ`.  As a group it is the kernel of `δ` modulo the image.

## Main results

* `HeegaardFloer.PolynomialHomology.nonempty_addEquiv`: the kernel modulo the image.
-/

noncomputable section

namespace HeegaardFloer.PolynomialHomology

/-- As a group, the homology of `δ` does not depend on the action of the variable. -/
theorem nonempty_addEquiv {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {U δ : Module.End R M} (h : Commute U δ) :
    Nonempty ((↥(LinearMap.ker δ) ⧸ (LinearMap.range δ).submoduleOf (LinearMap.ker δ)) ≃+
      polynomialHomology U δ) := by
  let f : ↥(LinearMap.ker δ) →+ polynomialHomology U δ :=
    { toFun := fun x => cycleClass h x x.2
      map_zero' := rfl
      map_add' := fun x y => rfl }
  have hf (x) : f x = 0 ↔ (x : M) ∈ LinearMap.range δ := cycleClass_eq_zero h (hv := x.2)
  let g := QuotientAddGroup.lift ((LinearMap.range δ).submoduleOf (LinearMap.ker δ)).toAddSubgroup f
    fun x hx => (hf x).2 hx
  have hg : Function.Bijective g := by
    refine ⟨(injective_iff_map_eq_zero g).2 fun x hx => ?_, fun c => ?_⟩
    · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact (QuotientAddGroup.eq_zero_iff x).2 ((hf x).1 hx)
    · obtain ⟨x, hx, rfl⟩ := exists_cycleClass_eq h c
      exact ⟨QuotientAddGroup.mk ⟨x, hx⟩, rfl⟩
  exact ⟨AddEquiv.ofBijective g hg⟩

end HeegaardFloer.PolynomialHomology
