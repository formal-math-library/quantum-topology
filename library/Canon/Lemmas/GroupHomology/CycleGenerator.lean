/-
Degree-two homology from one cycle and one cocycle.
-/
import Canon.Lemmas.GroupHomology.UniversalCocycle
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Second homology from one cycle

Let `G` be a group, `ζ` a cycle class whose multiples are all cycle classes and `τ` an integer
cocycle that is not zero at `ζ`.  Then the classes of cycles form a copy of `ℤ`.

## Main statements

* `GroupHomologyTwo.nonempty_cycleClasses_addEquiv_int`
-/

open Finsupp

namespace GroupHomologyTwo

universe u

variable {G : Type u} [Group G]

variable (G) in
/-- The classes of cycles: the second homology with integer coefficients. -/
noncomputable abbrev cycleClasses : AddSubgroup (Coeff G) := (classBoundary (G := G)).ker

variable {ζ : Coeff G}

/-- If `ζ` generates the classes of cycles and a cocycle is not zero at it, they are a copy of
the integers. -/
theorem nonempty_cycleClasses_addEquiv_int (hζ : ζ ∈ cycleClasses G)
    (hgen : ∀ z ∈ cycleClasses G, z ∈ AddSubgroup.zmultiples ζ) (τ : GroupTwoCocycle G ℤ)
    (hτ : eval τ ζ ≠ 0) : Nonempty (cycleClasses G ≃+ ℤ) := by
  refine ⟨(AddEquiv.ofBijective (zmultiplesHom (cycleClasses G) ⟨ζ, hζ⟩) ⟨?_, ?_⟩).symm⟩
  · refine (injective_iff_map_eq_zero _).2 fun n hn => ?_
    have h : n • ζ = 0 := by simpa using congrArg Subtype.val hn
    have h' := congrArg (eval τ) h
    rw [map_zsmul, map_zero, smul_eq_zero] at h'
    exact h'.resolve_right hτ
  · rintro ⟨z, hz⟩
    obtain ⟨n, hn⟩ := hgen z hz
    exact ⟨n, Subtype.ext (by simpa using hn)⟩

end GroupHomologyTwo
