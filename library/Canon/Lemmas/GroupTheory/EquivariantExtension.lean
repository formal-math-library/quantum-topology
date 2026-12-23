/-
Equivariant maps with given values.
-/
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Equivariant maps with given values

Values at some points of a set on which a group acts extend to an equivariant map, if the group
respects them and the elements that fix a point act trivially on the values.

## Main results

* `MulAction.exists_equivariant_eq`
-/

namespace MulAction

/-- **An equivariant map with given values.** -/
theorem exists_equivariant_eq {G H P ι : Type*} [Group G] [MulAction G H] [MulAction G P]
    [Nonempty P] (hfix : ∀ (g : G) (y : H), g • y = y → ∀ p : P, g • p = p) {x : ι → H} {q : ι → P}
    (hq : ∀ i j (g : G), g • x i = x j → g • q i = q j) :
    ∃ ψ : H → P, (∀ (g : G) y, ψ (g • y) = g • ψ y) ∧ ∀ i, ψ (x i) = q i := by
  classical
  let r (y : H) : H := (Quotient.mk (orbitRel G H) y).out
  have hr (g : G) (y : H) : r (g • y) = r y :=
    congrArg Quotient.out (Quotient.sound (orbitRel_apply.2 ⟨g, rfl⟩))
  choose c hc using fun y : H => show ∃ g : G, g • y = r y from
    orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G H) y)
  have hv (y : H) : ∃ p : P, ∀ i (g : G), g • x i = y → g • q i = p := by
    by_cases h : ∃ i, ∃ g : G, g • x i = y
    · obtain ⟨i, g, hg⟩ := h
      refine ⟨g • q i, fun j k hk => ?_⟩
      rw [← hq j i (g⁻¹ * k) (by rw [mul_smul, hk, ← hg, inv_smul_smul]), mul_smul, smul_inv_smul]
    · exact ⟨Classical.arbitrary P, fun i g hg => (h ⟨i, g, hg⟩).elim⟩
  choose v hv using hv
  refine ⟨fun y => (c y)⁻¹ • v (r y), fun g y => ?_, fun i =>
    inv_smul_eq_iff.2 (hv _ i _ (hc _)).symm⟩
  have h : (c (g • y) * g * (c y)⁻¹) • r y = r y := by
    rw [← hc y, mul_smul, inv_smul_smul, mul_smul, hc, hr, hc]
  beta_reduce
  rw [hr, inv_smul_eq_iff, ← mul_smul, ← mul_smul]
  exact (hfix _ _ h _).symm

end MulAction
