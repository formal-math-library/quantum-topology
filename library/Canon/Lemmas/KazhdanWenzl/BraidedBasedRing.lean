/-
The based ring of a braided categorification.
-/
import Canon.KazhdanWenzl.BraidedCategorification
import Canon.Lemmas.Grothendieck.BasedRing
import Canon.Lemmas.Grothendieck.SimpleClasses

/-!
# The based ring of a braided categorification

A braided categorification is given for any ring `A` with any set `B` of elements.  Only based rings
with their bases have one: `TubaWenzl.BraidedCategorification.exists_isBasedRing`.
-/

open TensorCat

namespace TubaWenzl.BraidedCategorification

/-- **The ring is a based ring.**  A set `B` of elements of a ring `A` that has a braided
categorification is a basis of `A` over `ℤ`, and `A` is a based ring with this basis, so that the
categorification is an isomorphism of based rings from `A` to the Grothendieck ring. -/
theorem exists_isBasedRing {k : Type*} [Field k] [IsAlgClosed k] {A : Type*} [Ring A] {B : Set A}
    (𝒞 : BraidedCategorification k B) :
    ∃ b : Module.Basis B ℤ A, (∀ x : B, b x = x) ∧ IsBasedRing b := by
  have := 𝒞.isTensor
  have := 𝒞.isSemisimple
  have hB : Submodule.span ℤ B = ⊤ := by
    refine Submodule.span_eq_top_of_ringEquiv_image 𝒞.iso.1 ?_
    rw [𝒞.iso.2]
    exact GrothendieckRing.span_simpleClasses_of_isLocallyFinite k 𝒞.C
  have hi : LinearIndependent ℤ fun x : B => (x : A) := by
    refine LinearIndependent.of_ringEquiv_image 𝒞.iso.1 ?_
    rw [𝒞.iso.2]
    exact GrothendieckRing.linearIndependent_simpleClasses k 𝒞.C
  let b := Module.Basis.mk hi (by rw [Subtype.range_coe, hB])
  have hb (x : B) : b x = x := Module.Basis.mk_apply ..
  refine ⟨b, hb, IsBasedRing.of_map_ringEquiv 𝒞.iso.1 b
    (GrothendieckRing.isBasedRing_of_range_eq k _ ?_)⟩
  refine Eq.trans ?_ 𝒞.iso.2
  have h : Set.range (𝒞.iso.1 ∘ b) = 𝒞.iso.1 '' B := by
    rw [Set.range_comp, funext hb, Subtype.range_coe]
  exact h

end TubaWenzl.BraidedCategorification
