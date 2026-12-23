import Canon.Lemmas.Links2.SuperLine.Basic
import Canon.Published2.SuperLine

/-!
# The exchange of graded lines

The exchange of the factors in the tensor product of an invertible module with itself is the
identity. So the exchange of a graded line with itself is the multiplication by a sign: `-1` for an
odd line.

## Main results

* `Published2.SuperLine.braiding_tmul`: the exchange of two graded lines on elements.
* `Published2.SuperLine.braiding_self_eq_id_iff`: the lines whose exchange with themselves is
  trivial.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

namespace Published2.SuperLine

variable {R : Type u} [CommRing R]

/-- The exchange of two graded lines on elements. -/
theorem braiding_tmul (L M : SuperLine R) (x : L.line) (y : M.line) :
    (β_ L M).hom.iso.hom.hom (x ⊗ₜ[R] y) =
      (((-1 : ℤˣ) ^ (L.degree * M.degree) : ℤˣ) : ℤ) • (y ⊗ₜ[R] x) :=
  rfl

/-- The exchange of a graded line with itself is the multiplication by a sign. -/
theorem braiding_self_apply (L : SuperLine R) (z : L.line ⊗[R] L.line) :
    (β_ L L).hom.iso.hom.hom z = (((-1 : ℤˣ) ^ (L.degree * L.degree) : ℤˣ) : ℤ) • z := by
  have h : (β_ L L).hom.iso.hom.hom z = (((-1 : ℤˣ) ^ (L.degree * L.degree) : ℤˣ) : ℤ) •
      TensorProduct.comm R L.line L.line z := rfl
  rw [h, Module.Invertible.tensorProductComm_eq_refl]
  rfl

/-- The exchange of a graded line with itself is trivial exactly for the even lines, if the ring
does not have characteristic two. -/
theorem braiding_self_eq_id_iff (L : SuperLine R) :
    (β_ L L).hom = 𝟙 (L ⊗ L) ↔ L.degree = 0 ∨ (-1 : R) = 1 := by
  have h : (β_ L L).hom = 𝟙 (L ⊗ L) ↔ ∀ z : L.line ⊗[R] L.line,
      (((-1 : ℤˣ) ^ (L.degree * L.degree) : ℤˣ) : ℤ) • z = z := by
    refine ⟨fun h z => ?_, fun h => Hom.ext (Iso.ext (ModuleCat.hom_ext (LinearMap.ext fun z =>
      (braiding_self_apply L z).trans (h z))))⟩
    rw [← braiding_self_apply, h]
    rfl
  rw [h]
  rcases (by decide : ∀ d : ZMod 2, d = 0 ∨ d = 1) L.degree with hd | hd
  · simp [hd]
  · have hs : (((-1 : ℤˣ) ^ (L.degree * L.degree) : ℤˣ) : ℤ) = -1 := by
      rw [hd]
      decide
    rw [hs, hd]
    refine ⟨fun h => .inr ?_, ?_⟩
    · refine FaithfulSMul.eq_of_smul_eq_smul (α := L.line ⊗[R] L.line) fun z => ?_
      simpa using h z
    · rintro (h | h) z
      · exact absurd h (by decide)
      · have := congrArg (· • z) h
        simpa using this

end Published2.SuperLine
