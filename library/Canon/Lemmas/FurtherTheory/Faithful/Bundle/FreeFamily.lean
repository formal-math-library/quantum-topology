/-
Families of homomorphisms from a free group to the units of a Banach algebra.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.ToeplitzFamily
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Families of homomorphisms from a free group

A family of elements of a Banach algebra indexed by the generators of a free group gives a
homomorphism to the algebra where the elements are invertible.  Its values depend smoothly on the
elements and are carried to each other by the automorphisms of the algebra.

## Main definitions and results

* `FurtherTheory.Faithful.liftUnits`: the homomorphism.
* `FurtherTheory.Faithful.contDiffAt_liftUnits`: its values are smooth.
-/

open scoped ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {S 𝔸 : Type*}

section Monoid

variable [Monoid 𝔸]

/-- The homomorphism from a free group to a monoid with given values at the generators, where the
values that are not invertible are replaced by `1`. -/
def liftUnits (a : S → 𝔸) : FreeGroup S →* 𝔸 :=
  open Classical in
  (Units.coeHom 𝔸).comp (FreeGroup.lift fun y => if h : IsUnit (a y) then h.unit else 1)

/-- The value at a generator. -/
theorem liftUnits_of {a : S → 𝔸} {y : S} (h : IsUnit (a y)) :
    liftUnits a (FreeGroup.of y) = a y := by
  simp [liftUnits, h]

/-- Two homomorphisms from a free group to a monoid that agree on the generators. -/
theorem freeGroup_hom_ext {φ ψ : FreeGroup S →* 𝔸}
    (h : ∀ y, φ (FreeGroup.of y) = ψ (FreeGroup.of y)) : φ = ψ := by
  have h' : φ.toHomUnits = ψ.toHomUnits := FreeGroup.ext_hom _ _ fun y => Units.ext (h y)
  exact MonoidHom.ext fun w => congrArg Units.val (DFunLike.congr_fun h' w)

/-- The values of a homomorphism that comes from a group. -/
theorem liftUnits_comp {G : Type*} [Group G] (j : G →* 𝔸) (ρ : S → G) :
    liftUnits (fun y => j (ρ y)) = j.comp (FreeGroup.lift ρ) :=
  freeGroup_hom_ext fun y => by
    rw [liftUnits_of (a := fun y => j (ρ y)) ((Group.isUnit (ρ y)).map j), MonoidHom.comp_apply,
      FreeGroup.lift_apply_of]

/-- The image of a homomorphism from a free group under an isomorphism. -/
theorem liftUnits_map {𝔹 : Type*} [Monoid 𝔹] (φ : 𝔸 ≃* 𝔹) (a : S → 𝔸) (w : FreeGroup S) :
    liftUnits (fun y => φ (a y)) w = φ (liftUnits a w) := by
  refine DFunLike.congr_fun (freeGroup_hom_ext (φ := liftUnits fun y => φ (a y))
    (ψ := φ.toMonoidHom.comp (liftUnits a)) fun y => ?_) w
  by_cases h : IsUnit (a y)
  · rw [liftUnits_of (a := fun y => φ (a y)) (h.map φ), MonoidHom.comp_apply, liftUnits_of h]
    rfl
  · simp [liftUnits, h]

/-- An element that commutes with the values at the generators commutes with all values. -/
theorem commute_liftUnits {a : S → 𝔸} {T : 𝔸} (h : ∀ y, Commute T (a y)) (w : FreeGroup S) :
    Commute T (liftUnits a w) := by
  induction w using FreeGroup.induction_on with
  | C1 => rw [map_one]; exact Commute.one_right T
  | of y =>
    by_cases hy : IsUnit (a y)
    · rw [liftUnits_of hy]
      exact h y
    · simp [liftUnits, hy]
  | inv_of y _ =>
    by_cases hy : IsUnit (a y)
    · have h' := h y
      rw [← hy.unit_spec] at h'
      simpa [liftUnits, hy] using h'.units_inv_right
    · simp [liftUnits, hy]
  | mul v w hv hw => rw [map_mul]; exact hv.mul_right hw

end Monoid

/-- The values of a smooth family of homomorphisms from a free group are smooth. -/
theorem contDiffAt_liftUnits [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [HasSummableGeomSeries 𝔸]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E → S → 𝔸} {x : E}
    (h : ∀ y, ContDiffAt ℝ ∞ (fun z => a z y) x ∧ IsUnit (a x y)) (w : FreeGroup S) :
    ContDiffAt ℝ ∞ (fun z => liftUnits (a z) w) x := by
  have hu : ∀ y, ∀ᶠ z in 𝓝 x, IsUnit (a z y) := fun y =>
    (h y).1.continuousAt.eventually (Units.isOpen.mem_nhds (h y).2)
  induction w using FreeGroup.induction_on with
  | C1 => simpa only [map_one] using contDiffAt_const
  | of y => exact (h y).1.congr_of_eventuallyEq ((hu y).mono fun z hz => liftUnits_of hz)
  | inv_of y _ =>
    refine (ContDiffAt.ringInverse' (h y).1 (h y).2).congr_of_eventuallyEq
      ((hu y).mono fun z hz => ?_)
    have e : liftUnits (a z) (FreeGroup.of y)⁻¹ * a z y = 1 := by
      rw [← liftUnits_of (a := a z) hz, ← map_mul, inv_mul_cancel, map_one]
    exact left_inv_eq_right_inv e (Ring.mul_inverse_cancel _ hz)
  | mul v w hv hw => simp only [map_mul]; exact hv.mul hw

end FurtherTheory.Faithful
