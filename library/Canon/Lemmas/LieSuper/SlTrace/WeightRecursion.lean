/-
The recursion of the weight multiplicities from the Casimir element.
-/
import Canon.Lemmas.LieSuper.SlTrace.WeightSpace

/-!
# The Casimir element on a weight space

The trace of `E a b * E b a` on a weight space satisfies a recursion along the string of the root,
and the sum of these traces over all pairs is the scalar of the Casimir element times the
multiplicity.  Together these are Freudenthal's formula.

## Main definitions and results

* `SlTrace.unitsTrace`, `SlTrace.casimirValue`
* `SlTrace.unitsTrace_sub`: the recursion along a root string.
* `SlTrace.sum_unitsTrace`: the trace of the Casimir element.
* `SlTrace.finrank_weightSpace_eq`: the symmetry of the multiplicities.
-/

noncomputable section

open Finset Module Module.End Matrix

namespace SlTrace

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ V) (ν : Fin n → ℂ)
  (hρ : ∀ x y, ρ (x * y - y * x) = ρ x * ρ y - ρ y * ρ x)

/-- The opposite roots cancel. -/
theorem root_add_root (a b : Fin n) : root a b + root b a = 0 := by
  simp [root]

include hρ in
/-- A matrix unit after its opposite preserves the weight spaces. -/
theorem mapsTo_units (a b : Fin n) (d : Fin n → ℤ) :
    ∀ w ∈ weightSpace ρ ν d,
      (ρ (Matrix.single a b 1) * ρ (Matrix.single b a 1)) w ∈ weightSpace ρ ν d := by
  intro w hw
  have h := apply_single_mem ρ ν hρ (apply_single_mem ρ ν hρ hw b a) a b
  rwa [add_assoc, root_add_root, add_zero] at h

/-- The trace of `E a b * E b a` on a weight space. -/
def unitsTrace (a b : Fin n) (d : Fin n → ℤ) : ℂ :=
  LinearMap.trace ℂ (weightSpace ρ ν d)
    ((ρ (Matrix.single a b 1) * ρ (Matrix.single b a 1)).restrict (mapsTo_units ρ ν hρ a b d))

/-- The value of the Casimir element on a highest vector of weight `ν`. -/
def casimirValue : ℂ :=
  ∑ i, ν i ^ 2 + ∑ p ∈ orderedPairs n, (ν p.2 - ν p.1)

/-- The trace vanishes where the weight space does. -/
theorem unitsTrace_eq_zero {a b : Fin n} {d : Fin n → ℤ} (hd : weightSpace ρ ν d = ⊥) :
    unitsTrace ρ ν hρ a b d = 0 := by
  have : Subsingleton (weightSpace ρ ν d) := Submodule.subsingleton_iff_eq_bot.2 hd
  rw [unitsTrace, Subsingleton.elim (LinearMap.restrict _ _) 0, map_zero]

variable [FiniteDimensional ℂ V]

/-- The trace of a product of opposite units read on the neighbouring weight space. -/
theorem unitsTrace_comm (a b : Fin n) (d : Fin n → ℤ) :
    unitsTrace ρ ν hρ a b d = unitsTrace ρ ν hρ b a (d + root b a) := by
  have hg : ∀ w ∈ weightSpace ρ ν (d + root b a),
      ρ (Matrix.single a b 1) w ∈ weightSpace ρ ν d := fun w hw => by
    have h := apply_single_mem ρ ν hρ hw a b
    rwa [add_assoc, add_comm (root b a), root_add_root, add_zero] at h
  exact LinearMap.trace_comp_comm'
    ((ρ (Matrix.single b a 1)).restrict fun w hw => apply_single_mem ρ ν hρ hw b a)
    ((ρ (Matrix.single a b 1)).restrict hg)

/-- The recursion along a root string. -/
theorem unitsTrace_sub (a b : Fin n) (d : Fin n → ℤ) :
    unitsTrace ρ ν hρ a b d - unitsTrace ρ ν hρ a b (d + root a b) =
      (ν a + d a - (ν b + d b)) * finrank ℂ (weightSpace ρ ν d) := by
  rw [← unitsTrace_comm ρ ν hρ b a d, unitsTrace, unitsTrace, ← map_sub,
    ← LinearMap.trace_id ℂ (weightSpace ρ ν d), ← smul_eq_mul (α := ℂ), ← map_smul]
  refine congrArg _ (LinearMap.ext fun w => Subtype.ext ?_)
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.restrict_apply,
    Submodule.coe_sub, Submodule.coe_smul, Module.End.mul_apply]
  rw [apply_commutator ρ hρ a b b a, if_pos rfl, if_pos rfl,
    (mem_weightSpace ρ ν).1 w.2 a, (mem_weightSpace ρ ν).1 w.2 b, sub_smul, add_sub_cancel_left]

/-- The trace of the square of a diagonal unit. -/
theorem unitsTrace_self (a : Fin n) (d : Fin n → ℤ) :
    unitsTrace ρ ν hρ a a d = (ν a + d a) ^ 2 * finrank ℂ (weightSpace ρ ν d) := by
  rw [unitsTrace, ← LinearMap.trace_id ℂ (weightSpace ρ ν d), ← smul_eq_mul (α := ℂ), ← map_smul]
  refine congrArg _ (LinearMap.ext fun w => Subtype.ext ?_)
  simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.restrict_apply,
    Submodule.coe_smul, Module.End.mul_apply]
  rw [(mem_weightSpace ρ ν).1 w.2 a, map_smul, (mem_weightSpace ρ ν).1 w.2 a, smul_smul, sq]

include hρ

/-- **The symmetry of the multiplicities**, at an integer difference of two coordinates. -/
theorem finrank_weightSpace_eq {a b : Fin n} (hab : a ≠ b) (d : Fin n → ℤ) (k : ℤ)
    (hk : ν a + d a - (ν b + d b) = k) :
    finrank ℂ (weightSpace ρ ν (d - k • root a b)) = finrank ℂ (weightSpace ρ ν d) := by
  have key : ∀ (d : Fin n → ℤ) (k : ℤ), ν a + d a - (ν b + d b) = k →
      finrank ℂ (weightSpace ρ ν d) ≤ finrank ℂ (weightSpace ρ ν (d - k • root a b)) := by
    intro d k hk
    obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · have h := finrank_weightSpace_le ρ ν hρ hab d m (by simpa using hk)
      rwa [eq_neg_of_add_eq_zero_right (root_add_root a b), smul_neg, ← sub_eq_add_neg,
        ← natCast_zsmul] at h
    · have h := finrank_weightSpace_le ρ ν hρ hab.symm d m
        (by rw [← neg_sub, hk]; push_cast; ring)
      rwa [neg_smul, sub_neg_eq_add, natCast_zsmul]
  refine le_antisymm ((key _ (-k) ?_).trans_eq ?_) (key d k hk)
  · simp [root, hab, hab.symm]
    linear_combination hk
  · rw [neg_smul, sub_neg_eq_add, sub_add_cancel]

variable (hirr : ∀ W : Submodule ℂ V, (∀ x, ∀ w ∈ W, ρ x w ∈ W) → W = ⊥ ∨ W = ⊤)
  {v : V} (hv : v ≠ 0) (hup : ∀ a b, b < a → ρ (Matrix.single a b 1) v = 0)
  (hwt : v ∈ weightSpace ρ ν 0)
include hirr hv hup hwt

omit [FiniteDimensional ℂ V] in
/-- The Casimir element is a scalar. -/
theorem sum_units_apply (w : V) :
    ∑ a, ∑ b, ρ (Matrix.single a b 1) (ρ (Matrix.single b a 1) w) = casimirValue ν • w := by
  set C : Module.End ℂ V := ∑ a, ∑ b, ρ (Matrix.single a b 1) * ρ (Matrix.single b a 1)
  have hC : ∀ w, C w = ∑ a, ∑ b, ρ (Matrix.single a b 1) (ρ (Matrix.single b a 1) w) := fun w => by
    simp [C, LinearMap.sum_apply]
  have hcomm : ∀ c e w, C (ρ (Matrix.single c e 1) w) = ρ (Matrix.single c e 1) (C w) := by
    intro c e w
    have hterm : ∀ a b, ρ (Matrix.single c e 1) (ρ (Matrix.single a b 1)
        (ρ (Matrix.single b a 1) w)) =
          ρ (Matrix.single a b 1) (ρ (Matrix.single b a 1) (ρ (Matrix.single c e 1) w)) +
            ((if e = b then ρ (Matrix.single a b 1) (ρ (Matrix.single c a 1) w) else 0) -
              if a = c then ρ (Matrix.single a b 1) (ρ (Matrix.single b e 1) w) else 0) +
            ((if e = a then ρ (Matrix.single c b 1) (ρ (Matrix.single b a 1) w) else 0) -
              if b = c then ρ (Matrix.single a e 1) (ρ (Matrix.single b a 1) w) else 0) := by
      intro a b
      rw [apply_commutator ρ hρ c e a b, apply_commutator ρ hρ c e b a, map_add, map_sub,
        apply_ite (ρ (Matrix.single a b 1)), apply_ite (ρ (Matrix.single a b 1)), map_zero]
    simp only [hC, map_sum, hterm, sum_add_distrib, sum_sub_distrib, sum_ite_eq, sum_ite_eq',
      sum_ite_irrel, sum_const_zero, mem_univ, if_true]
    abel
  have hCv : C v = casimirValue ν • v := by
    have hwt' := (mem_weightSpace ρ ν).1 hwt
    simp only [Pi.zero_apply, Int.cast_zero, add_zero] at hwt'
    have hterm : ∀ a b, ρ (Matrix.single a b 1) (ρ (Matrix.single b a 1) v) =
        (if a = b then ν a ^ 2 else if b < a then ν a - ν b else 0) • v := fun a b => by
      rcases lt_trichotomy a b with h | rfl | h
      · rw [if_neg h.ne, if_neg h.not_gt, hup b a h, map_zero, zero_smul]
      · rw [if_pos rfl, hwt', map_smul, hwt', smul_smul, sq]
      · rw [if_neg h.ne', if_pos h, apply_commutator ρ hρ, if_pos rfl, if_pos rfl, hup a b h,
          map_zero, zero_add, hwt', hwt', sub_smul]
    simp only [hC, hterm, ← sum_smul]
    congr 1
    rw [casimirValue, orderedPairs, sum_filter, Fintype.sum_prod_type,
      sum_comm (f := fun b a => if (b, a).1 < (b, a).2 then ν (b, a).2 - ν (b, a).1 else 0),
      ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← Fintype.sum_ite_eq a (fun _ => ν a ^ 2), ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rcases eq_or_ne a b with rfl | h
    · simp
    · simp [h]
  set K := Module.End.eigenspace C (casimirValue ν)
  have hK : ∀ x, ∀ w ∈ K, ρ x w ∈ K := apply_mem_of_forall_single ρ fun c e w hw => by
    rw [Module.End.mem_eigenspace_iff] at hw ⊢
    rw [hcomm, hw, map_smul]
  rcases hirr K hK with h | h
  · exact absurd ((Submodule.mem_bot ℂ).1 (h ▸ Module.End.mem_eigenspace_iff.2 hCv)) hv
  · rw [← hC]
    have hw : w ∈ K := h.symm ▸ Submodule.mem_top
    exact Module.End.mem_eigenspace_iff.1 hw

/-- **The trace of the Casimir element on a weight space.** -/
theorem sum_unitsTrace (d : Fin n → ℤ) :
    ∑ a, ∑ b, unitsTrace ρ ν hρ a b d = casimirValue ν * finrank ℂ (weightSpace ρ ν d) := by
  simp only [unitsTrace, ← map_sum]
  rw [← LinearMap.trace_id ℂ (weightSpace ρ ν d), ← smul_eq_mul (α := ℂ), ← map_smul]
  refine congrArg _ (LinearMap.ext fun w => Subtype.ext ?_)
  simpa [LinearMap.sum_apply] using sum_units_apply ρ ν hρ hirr hv hup hwt (w : V)

end SlTrace

end
