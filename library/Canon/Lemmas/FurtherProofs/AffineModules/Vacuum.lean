/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.AffineModules.Generation

/-!
# The vacuum vector

The generator of an integrable module of weight `0` is killed by all loops without pole.

## Main results

* `LieAlgebra.AffineDatum.IsIntegrable.f_apply_eq_zero`: lowering generators of value zero.
* `LieAlgebra.AffineDatum.IsIntegrable.regular_apply`: loops without pole.
-/

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.AffineDatum

open AffineLaurent

variable {ι : Type*} [Fintype ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g] {D : AffineDatum ι g}
  {ℓ : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M] {ρ : D.LevelModule ℓ M} {w : ι → ℂ} {v : M}

/-- A lowering generator at whose coroot the weight vanishes kills the highest weight vector. -/
theorem IsIntegrable.f_apply_eq_zero (h : D.IsIntegrable ρ w v)
    {o : Option ι} (ho : D.value ℓ w o = 0) : ρ.toLieHom (D.f o) v = 0 := by
  classical
  obtain ⟨k, hk, hmin⟩ : ∃ k, (ρ.toLieHom (D.f o) ^ k) v = 0 ∧
      ∀ j < k, (ρ.toLieHom (D.f o) ^ j) v ≠ 0 :=
    ⟨Nat.find (h.nil o), Nat.find_spec (h.nil o), fun j hj => Nat.find_min (h.nil o) hj⟩
  obtain _ | _ | j := k
  · exact absurd hk h.ne_zero
  · rwa [zero_add, pow_one] at hk
  · have h1 := lower_apply_pow_succ ρ.toLieHom (e := D.e o) (f := D.f o) (m := 0)
      (by rw [e_lie_f, h_lie_f, D.isChevalley.diag, ← Int.cast_smul_eq_zsmul ℂ]; norm_num)
      (h.e_apply o) (by rw [e_lie_f, h.h_apply, ho]) (j + 1)
    rw [hk, map_zero] at h1
    refine (hmin _ (Nat.lt_succ_self _) ((smul_eq_zero.1 h1.symm).resolve_left
      (mul_ne_zero (Nat.cast_add_one_ne_zero _) ?_))).elim
    rw [zero_sub, neg_ne_zero]
    exact Nat.cast_ne_zero.2 j.succ_ne_zero

/-- **The vacuum vector is killed by all loops without pole.** -/
theorem IsIntegrable.regular_apply (h : D.IsIntegrable ρ 0 v)
    (c : LaurentSeries ℂ) (hc : ∀ k < 0, c.coeff k = 0) (x : g) :
    ρ.toLieHom (loop _ _ (c ⊗ₜ x)) v = 0 := by
  let Q : LieSubalgebra ℂ g :=
    { coefficients (annihilator ρ.toLieHom v) 0 with
      lie_mem' := fun {a b} ha hb => mem_coefficients.2 (by
        rw [← mono_zero_lie_mono]
        exact LieSubalgebra.lie_mem _ ha hb) }
  have hQ : ∀ y, ρ.toLieHom (D.mono 0 y) v = 0 := fun y => by
    have h1 : LieSubalgebra.lieSpan ℂ g (Set.range D.gen.e ∪ Set.range D.gen.f) ≤ Q := by
      refine LieSubalgebra.lieSpan_le.2 (Set.union_subset ?_ ?_)
      · rintro _ ⟨i, rfl⟩
        exact h.raise i
      · rintro _ ⟨i, rfl⟩
        exact h.f_apply_eq_zero (o := some i) rfl
    rw [D.gen.span_ef] at h1
    exact h1 (LieSubalgebra.mem_top y)
  have hsplit : c = c.coeff 0 • HahnSeries.single 0 (1 : ℂ) +
      (c - c.coeff 0 • HahnSeries.single 0 (1 : ℂ)) := (add_sub_cancel _ _).symm
  rw [hsplit, TensorProduct.add_tmul, map_add, map_add, LinearMap.add_apply,
    ← TensorProduct.smul_tmul', map_smul, map_smul, LinearMap.smul_apply]
  refine (congrArg₂ (· + ·) ((congrArg _ (hQ x)).trans (smul_zero _))
    (h.pos _ x fun k hk => ?_)).trans (add_zero _)
  rcases hk.lt_or_eq with hk | rfl
  · rw [HahnSeries.coeff_sub, hc k hk, HahnSeries.coeff_smul, HahnSeries.coeff_single_of_ne hk.ne,
      smul_zero, sub_zero]
  · simp

end LieAlgebra.AffineDatum
