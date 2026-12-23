/-
Conjugates of the generators of a right-angled Coxeter group.
-/
import Canon.Lemmas.GroupTheory.RFRS.Coxeter
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Conjugates of generators

In a right-angled Coxeter group different generators are not conjugate, and no conjugate of a
generator commutes with a conjugate of a generator that is not adjacent to it.

## Main results

* `UniversalPairing.eq_of_conj_simple`, `UniversalPairing.not_commute_conj_simple`.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

noncomputable section

namespace UniversalPairing

variable {F : Type*} {D : SimpleGraph F}

/-- Conjugate generators are equal. -/
theorem eq_of_conj_simple {x y : F} {a : D.coxeterMatrix.Group}
    (h : a * D.coxeterMatrix.toCoxeterSystem.simple x * a⁻¹ =
      D.coxeterMatrix.toCoxeterSystem.simple y) : x = y := by
  classical
  let f := D.coxeterLift (fun v => if v = x then (-1 : ℤˣ) else 1)
    (fun v => by split_ifs <;> simp) fun _ _ _ => Commute.all _ _
  have h' := congrArg f h
  by_contra hne
  simp [f, Ne.symm hne] at h'

/-- Conjugates of generators that are not adjacent do not commute. -/
theorem not_commute_conj_simple {x y : F} (hne : x ≠ y) (hadj : ¬ D.Adj x y)
    (a b : D.coxeterMatrix.Group) :
    ¬ Commute (a * D.coxeterMatrix.toCoxeterSystem.simple x * a⁻¹)
      (b * D.coxeterMatrix.toCoxeterSystem.simple y * b⁻¹) := by
  classical
  intro h
  let f : F → DihedralGroup 4 := fun v => if v = x then .sr 0 else if v = y then .sr 1 else 1
  have hsq : ∀ v, f v * f v = 1 := fun v => by
    simp only [f]
    split_ifs <;> simp
  have hcomm : ∀ v w, D.Adj v w → Commute (f v) (f w) := fun v w hvw => by
    simp only [f]
    by_cases hvx : v = x
    · have : w ≠ x ∧ w ≠ y := ⟨fun e => hvw.ne (hvx.trans e.symm), fun e => hadj (hvx ▸ e ▸ hvw)⟩
      simp [this]
    by_cases hvy : v = y
    · have : w ≠ x ∧ w ≠ y :=
        ⟨fun e => hadj (hvy ▸ e ▸ hvw).symm, fun e => hvw.ne (hvy.trans e.symm)⟩
      simp [this]
    simp [hvx, hvy]
  have key : ∀ a b : DihedralGroup 4, ¬ Commute (a * .sr 0 * a⁻¹) (b * .sr 1 * b⁻¹) := by
    unfold Commute SemiconjBy
    decide
  have h' := h.map (D.coxeterLift f hsq hcomm)
  refine key (D.coxeterLift f hsq hcomm a) (D.coxeterLift f hsq hcomm b) ?_
  simpa only [map_mul, map_inv, SimpleGraph.coxeterLift_simple, f, ↓reduceIte, hne.symm] using h'

end UniversalPairing

end
