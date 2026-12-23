/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homology.PageComputation
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The terms of a spectral sequence as subquotients of the graded pieces

The term `E_r^p` of a filtered complex is a quotient of `Z_r^p`, the elements of the step `p` whose
boundary lies in the step `p + r`.  Adding the next step of the filtration to the numerator and to
the denominator changes nothing.

## Main result

* `FilteredComplex.exists_page_equiv_sup`: the two quotients agree.
-/

namespace FilteredComplex

variable {R : Type*} [Ring R] {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C]

/-- **The terms of the spectral sequence.**  For a filtered complex the term `E_r^p` is the quotient
`(Z_r^p + F^(p+1)) / (d Z_(r-1)^(p-r+1) + F^(p+1))`, and the classes of one element of `Z_r^p`
correspond. -/
theorem exists_page_equiv_sup {dIn : A →ₗ[R] B} {dOut : B →ₗ[R] C} (h : dOut ∘ₗ dIn = 0)
    (FA : ℤ → Submodule R A) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (r p : ℤ) :
    ∃ e : page dIn dOut FA FB FC r p ≃ₗ[R]
        (↥(cycles dOut FB FC r p ⊔ FB (p + 1)) ⧸
          ((cycles dIn FA FB (r - 1) (p - r + 1)).map dIn ⊔ FB (p + 1)).submoduleOf
            (cycles dOut FB FC r p ⊔ FB (p + 1))),
      ∀ z : cycles dOut FB FC r p, e (Submodule.Quotient.mk z) =
        Submodule.Quotient.mk ⟨z, Submodule.mem_sup_left z.2⟩ := by
  let φ : ↥(cycles dOut FB FC r p) →ₗ[R] (↥(cycles dOut FB FC r p ⊔ FB (p + 1)) ⧸
      ((cycles dIn FA FB (r - 1) (p - r + 1)).map dIn ⊔ FB (p + 1)).submoduleOf
        (cycles dOut FB FC r p ⊔ FB (p + 1))) :=
    Submodule.mkQ _ ∘ₗ Submodule.inclusion le_sup_left
  have hsurj : Function.Surjective φ := by
    intro x
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨z, hz, u, hu, rfl⟩ := Submodule.mem_sup.1 hx
    refine ⟨⟨z, hz⟩, (Submodule.Quotient.eq _).2 ?_⟩
    refine Submodule.mem_sup_right ?_
    change z - (z + u) ∈ FB (p + 1)
    rw [sub_add_cancel_left]
    exact neg_mem hu
  have hker : (boundaries dIn dOut FA FB FC r p).submoduleOf (cycles dOut FB FC r p) =
      LinearMap.ker φ := by
    ext ⟨z, hz⟩
    rw [LinearMap.mem_ker]
    refine Iff.trans ?_ (Submodule.Quotient.mk_eq_zero _).symm
    change z ∈ boundaries dIn dOut FA FB FC r p ↔
      z ∈ (cycles dIn FA FB (r - 1) (p - r + 1)).map dIn ⊔ FB (p + 1)
    have e2 : p - r + 1 + (r - 1) = p := by ring
    constructor
    · intro hz'
      obtain ⟨u, a, hu, -, ha, hda, rfl⟩ := mem_boundaries.1 hz'
      exact add_mem (Submodule.mem_sup_right hu) (Submodule.mem_sup_left
        ⟨a, ⟨ha, by rwa [e2]⟩, rfl⟩)
    · intro hz'
      obtain ⟨_, ⟨a, ha, rfl⟩, u, hu, rfl⟩ := Submodule.mem_sup.1 hz'
      have h0 : dOut (dIn a) = 0 := LinearMap.congr_fun h a
      have ha' := ha.2
      rw [e2] at ha'
      refine mem_boundaries.2 ⟨u, a, hu, ?_, ha.1, ha', add_comm _ _⟩
      simpa [h0] using hz.2
  exact ⟨(Submodule.quotEquivOfEq _ _ hker).trans (φ.quotKerEquivOfSurjective hsurj), fun _ => rfl⟩

end FilteredComplex
