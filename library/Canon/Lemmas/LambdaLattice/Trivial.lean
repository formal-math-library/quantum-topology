import Canon.Lemmas.LambdaLattice.Basic
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.NormNum

/-!
# The trivial λ-lattice

On the algebra `ℂ` there is a λ-lattice of modulus `1`, all of whose algebras are the scalars and
all of whose Jones projections are `1`: the lattice of higher relative commutants of a factor in
itself.

Every λ-lattice of modulus `1` is isomorphic to it: its Jones projections have trace `1`, so
they are `1`, and then each `A i j` is contained in `A i (j - 1)`.

## Main definitions

* `LambdaLattice.trivial`: this λ-lattice.

## Main results

* `LambdaLattice.isomorphic_trivial_of_modulus_eq_one`: a λ-lattice of modulus `1` is isomorphic
  to the trivial lattice.
-/

namespace LambdaLattice

/-- The trivial λ-lattice on `ℂ`: every `A i j` is `ℂ`, every Jones projection is `1`, the trace
and the conditional expectations are the identity, and the modulus is `1`. -/
noncomputable def trivial : LambdaLattice ℂ where
  alg _ _ := ⊥
  tr := LinearMap.id
  cond _ _ := LinearMap.id
  e j := if j = 0 then 0 else 1
  modulus := 1
  alg_eq_bot _ _ _ := rfl
  alg_mono _ _ _ _ _ _ := le_rfl
  alg_finite _ _ :=
    (Subalgebra.finiteDimensional_toSubmodule (S := (⊥ : StarSubalgebra ℂ ℂ).toSubalgebra)).1
      inferInstance
  exists_mem_alg x := ⟨0, StarSubalgebra.mem_bot.2 ⟨x, rfl⟩⟩
  tr_one := rfl
  tr_mul_comm x y := mul_comm x y
  tr_star_mul_self_pos x hx := by
    refine ⟨Complex.normSq x, Complex.normSq_pos.2 hx, ?_⟩
    rw [LinearMap.id_apply, mul_comm]
    exact Complex.mul_conj x
  cond_mem _ _ x := StarSubalgebra.mem_bot.2 ⟨x, rfl⟩
  tr_cond_mul _ _ _ _ _ := rfl
  cond_cond _ _ _ _ _ _ _ _ := rfl
  e_zero := if_pos rfl
  e_mem j _ := StarSubalgebra.mem_bot.2 ⟨_, rfl⟩
  e_isStarProjection j hj := by
    rw [if_neg (by omega)]
    exact IsStarProjection.one ℂ
  e_mul_comm _ _ _ _ := mul_comm _ _
  modulus_pos := one_pos
  e_mul_e_succ_mul_e j hj := by
    rw [if_neg (by omega), if_neg (by omega)]
    norm_num
  e_succ_mul_e_mul_e_succ j hj := by
    rw [if_neg (by omega), if_neg (by omega)]
    norm_num
  e_mul_mul_e i j hij x _ := by
    rw [if_neg (by omega), LinearMap.id_apply]
    ring
  e_mul_mul_e' i j hi _ x _ := by
    rw [if_neg (by omega), LinearMap.id_apply]
    ring
  finrank_alg_succ _ _ _ := rfl
  finrank_alg_mul_e i j hij := by
    rw [if_neg (by omega)]
    have : LinearMap.mulRight ℂ (1 : ℂ) = LinearMap.id := LinearMap.ext fun x => mul_one x
    rw [this, Submodule.map_id]
    rfl
  cond_e i j hij := by
    rw [if_neg (by omega), LinearMap.id_apply]
    norm_num
  cond_e' j k hj _ := by
    rw [if_neg (by omega), LinearMap.id_apply]
    norm_num

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- In a λ-lattice of modulus `1` the Jones projections are `1`: the projection `1 - e j` has
trace zero. -/
theorem e_eq_one_of_modulus_eq_one (L : LambdaLattice 𝔄) (h : L.modulus = 1) {j : ℕ}
    (hj : 1 ≤ j) : L.e j = 1 := by
  have he := L.e_isStarProjection j hj
  have hq : IsStarProjection (1 - L.e j) := he.one_sub
  have htr : L.tr (star (1 - L.e j) * (1 - L.e j)) = 0 := by
    rw [hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq, map_sub, L.tr_one, L.tr_e hj, h]
    norm_num
  exact (sub_eq_zero.1 (L.eq_zero_of_tr_star_mul_self htr)).symm

/-- In a λ-lattice of modulus `1` every algebra `A i j` is the scalars. -/
theorem alg_eq_bot_of_modulus_eq_one (L : LambdaLattice 𝔄) (h : L.modulus = 1) (i j : ℕ) :
    L.alg i j = ⊥ := by
  induction j with
  | zero => exact L.alg_eq_bot i 0 (Nat.zero_le i)
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with hij | hij
    · refine le_antisymm (fun x hx => ?_) bot_le
      have hx' := L.e_mul_mul_e i (j + 1) hij x hx
      rw [L.e_eq_one_of_modulus_eq_one h (by omega), one_mul, mul_one, mul_one,
        Nat.add_sub_cancel] at hx'
      rw [← ih, hx']
      exact L.cond_mem i j x
    · exact L.alg_eq_bot i (j + 1) hij

/-- The algebra of a λ-lattice of modulus `1` is the scalars. -/
theorem algebraMap_bijective_of_modulus_eq_one (L : LambdaLattice 𝔄) (h : L.modulus = 1) :
    Function.Bijective (algebraMap ℂ 𝔄) := by
  refine ⟨fun a b hab => ?_, fun x => ?_⟩
  · rw [← L.tr_algebraMap a, hab, L.tr_algebraMap]
  · obtain ⟨n, hn⟩ := L.exists_mem_alg x
    rw [L.alg_eq_bot_of_modulus_eq_one h] at hn
    exact StarSubalgebra.mem_bot.1 hn

/-- A λ-lattice of modulus `1` is isomorphic to the trivial λ-lattice. -/
theorem isomorphic_trivial_of_modulus_eq_one (L : LambdaLattice 𝔄) (h : L.modulus = 1) :
    L.Isomorphic trivial := by
  have hb := L.algebraMap_bijective_of_modulus_eq_one h
  let ψ : ℂ ≃⋆ₐ[ℂ] 𝔄 := StarAlgEquiv.ofBijective (StarAlgHom.ofId ℂ 𝔄) hb
  have hψ : ∀ x, algebraMap ℂ 𝔄 (ψ.symm x) = x := fun x => ψ.apply_symm_apply x
  refine ⟨ψ.symm, fun i j x => ?_, fun j => ?_, fun x => ?_⟩
  · rw [L.alg_eq_bot_of_modulus_eq_one h]
    exact ⟨fun _ => StarSubalgebra.mem_bot.2 ⟨_, rfl⟩,
      fun _ => StarSubalgebra.mem_bot.2 ⟨_, hψ x⟩⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [L.e_zero, map_zero]
      exact trivial.e_zero.symm
    · rw [L.e_eq_one_of_modulus_eq_one h hj, map_one]
      exact (if_neg (by omega)).symm
  · nth_rewrite 2 [← hψ x]
    rw [L.tr_algebraMap]
    rfl

end LambdaLattice
