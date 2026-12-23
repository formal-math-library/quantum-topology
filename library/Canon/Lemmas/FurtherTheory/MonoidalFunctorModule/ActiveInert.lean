/-
The factorisation of a morphism of the simplex category into an active and an inert one.
-/
import Canon.Lemmas.InfinityCat.ActiveArrows

/-!
# The active-inert factorisation

A morphism of the simplex category is an active morphism into the interval between its least and
its greatest value, followed by the inclusion of that interval.

## Main results

* `FurtherTheory.ActiveInert.exists_active_inert`: the factorisation exists.
-/

open CategoryTheory Simplicial InfinityCat

namespace FurtherTheory.ActiveInert

/-- Every morphism of the simplex category is an active morphism followed by an inert one. -/
theorem exists_active_inert {b d : SimplexCategory} (g : b ⟶ d) :
    ∃ (c : SimplexCategory) (h : b ⟶ c) (i : c ⟶ d),
      IsActiveMap h ∧ IsInertMap i ∧ h ≫ i = g := by
  let l : ℕ := g.toOrderHom 0
  let m : ℕ := g.toOrderHom (Fin.last _)
  have hlm : l ≤ m := g.toOrderHom.monotone (Fin.zero_le _)
  have hm : m < d.len + 1 := (g.toOrderHom (Fin.last _)).isLt
  let i : ⦋m - l⦌ ⟶ d := SimplexCategory.mkHom
    { toFun := fun j => ⟨l + j, by have : (j : ℕ) < m - l + 1 := j.isLt; omega⟩
      monotone' := fun j j' hj => Fin.le_def.2 (Nat.add_le_add_left (Fin.le_def.1 hj) l) }
  have hi : IsInertMap i := fun j => rfl
  obtain ⟨h, hh⟩ := hi.exists_comp_eq g (le_of_eq (Nat.add_zero l))
    (ge_of_eq (Nat.add_sub_cancel' hlm))
  have hv : ∀ y, l + (h.toOrderHom y : ℕ) = (g.toOrderHom y : ℕ) := fun y => by
    rw [← hh]
    rfl
  refine ⟨_, h, i, ⟨Fin.ext ?_, Fin.ext ?_⟩, hi, hh⟩
  · exact Nat.add_left_cancel ((hv 0).trans (Nat.add_zero l).symm)
  · exact Nat.add_left_cancel ((hv (Fin.last _)).trans (Nat.add_sub_cancel' hlm).symm)

end FurtherTheory.ActiveInert
