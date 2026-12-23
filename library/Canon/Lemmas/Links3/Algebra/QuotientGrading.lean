/-
The grading of a quotient of a graded group by a graded subgroup.
-/
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.DirectSum.Module

/-!
# Quotients of graded groups

Let an additive group be the internal direct sum of subgroups, and let a surjective homomorphism
kill, with every element, its components.  Then its target is the internal direct sum of the images.

## Main results

* `Published3.isInternal_map_of_surjective`: the grading of the quotient.
-/

namespace Published3

open DirectSum

/-- **The grading of a quotient.** If the kernel of a surjective homomorphism contains the
components of its elements, then the images of the summands form an internal direct sum. -/
theorem isInternal_map_of_surjective {V W Γ : Type*} [AddCommGroup V] [AddCommGroup W]
    [DecidableEq Γ] {P : Γ → AddSubgroup V} (hP : IsInternal P) (q : V →+ W)
    (hq : Function.Surjective q)
    (hker : ∀ x : ⨁ g, P g, q (DirectSum.coeAddMonoidHom P x) = 0 → ∀ g, q (x g) = 0) :
    IsInternal fun g => (P g).map q := by
  classical
  let f : ∀ g, P g →+ (P g).map q := fun g =>
    (q.comp (P g).subtype).codRestrict ((P g).map q) fun x => ⟨x, x.2, rfl⟩
  have hf : ∀ x : ⨁ g, P g, DirectSum.coeAddMonoidHom (fun g => (P g).map q) (DirectSum.map f x) =
      q (DirectSum.coeAddMonoidHom P x) := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of g x =>
      rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
      rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  have hfs : Function.Surjective (DirectSum.map f) := by
    refine (DirectSum.map_surjective f).2 fun g => ?_
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    obtain ⟨x, rfl⟩ := hfs y
    rw [hf] at hy
    ext g
    rw [DirectSum.map_apply]
    exact hker x hy g
  · intro w
    obtain ⟨v, rfl⟩ := hq w
    obtain ⟨x, rfl⟩ := hP.2 v
    exact ⟨DirectSum.map f x, hf x⟩

end Published3
