/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ConformalBlock.Coordinates.LocallyNilpotentExp
import Canon.Lemmas.FurtherProofs.BasicBundle.LoopAction

/-!
# Exponentials of root loops with parameters

If the monomial loops of a root vector `e` act locally nilpotently on a smooth module `V` of the
affine algebra, each loop `f ⊗ e` with coefficients in a `ℂ`-algebra `R` has an exponential, an
automorphism of `R ⊗ V`.  It carries the action of a loop to that of its conjugate, up to a scalar.

## Main definition and result

* `LieAlgebra.AffineLaurent.loopExp`: the automorphism.
* `LieAlgebra.AffineLaurent.loopExp_seriesAction`: **conjugation of loops.**
-/

noncomputable section

open Finset Module.End
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.AffineLaurent

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : LevelModule hκ hκs ℓ V} (hρ : IsSmoothModule ρ) {R : Type*} [CommRing R] [Algebra ℂ R]
  {e : g} (he : κ e e = 0) (hn : ∀ (m : ℤ) (v : V), ∃ k, (modeMap ρ m e ^ k) v = 0)

include he hn in
/-- Loops of a root vector act locally nilpotently, over the complex numbers. -/
theorem exists_pow_restrictScalars_apply_eq_zero (f : LaurentSeries R) (w : R ⊗[ℂ] V) :
    ∃ k, ((seriesAction hρ R (f ⊗ₜ e)).restrictScalars ℂ ^ k) w = 0 := by
  obtain ⟨k, hk⟩ := exists_pow_seriesAction_apply_eq_zero hρ he hn f w
  exact ⟨k, by rwa [pow_apply] at hk ⊢⟩

/-- The exponential of a loop of a root vector. -/
def loopExp (f : LaurentSeries R) : (R ⊗[ℂ] V) ≃ₗ[R] (R ⊗[ℂ] V) :=
  { locExpEquiv ((seriesAction hρ R (f ⊗ₜ e)).restrictScalars ℂ)
      (exists_pow_restrictScalars_apply_eq_zero hρ he hn f) with
    map_smul' := fun r w => by
      have hD := exists_pow_restrictScalars_apply_eq_zero hρ he hn f
      have hr : ∀ n, ((seriesAction hρ R (f ⊗ₜ e)).restrictScalars ℂ ^ n) (r • w) =
          r • ((seriesAction hρ R (f ⊗ₜ e)).restrictScalars ℂ ^ n) w := fun n => by
        have := map_smul (seriesAction hρ R (f ⊗ₜ e) ^ n) r w
        rwa [pow_apply, pow_apply] at this ⊢
      obtain ⟨n, h0⟩ := hD w
      change locExp _ hD (r • w) = r • locExp _ hD w
      rw [locExp_apply_eq_truncExp hD h0 le_rfl, locExp_apply_eq_truncExp hD (N := n)
        (by rw [hr, h0, smul_zero]) le_rfl, truncExp_apply, truncExp_apply, smul_sum]
      exact sum_congr rfl fun n _ => by rw [hr, smul_comm] }

/-- The values of the exponential of a loop. -/
theorem loopExp_apply (f : LaurentSeries R) (w : R ⊗[ℂ] V) : loopExp hρ he hn f w =
    expSum (k := ℂ) ((seriesAction hρ R (f ⊗ₜ e)).restrictScalars ℂ) w :=
  rfl

/-- The brackets of a loop of `e` with the action of any loop. -/
theorem pow_commutator_seriesAction (f : LaurentSeries R) (x : LaurentSeries R ⊗[ℂ] g) (n : ℕ) :
    ((LinearMap.mulLeft ℂ (seriesAction hρ R (f ⊗ₜ e)) -
      LinearMap.mulRight ℂ (seriesAction hρ R (f ⊗ₜ e))) ^ (n + 1)) (seriesAction hρ R x) =
        seriesAction hρ R ((loopAd f e ^ (n + 1)) x) +
          (ℓ • loopResidue κ f e ((loopAd f e ^ n) x)) • 1 := by
  induction n with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, one_apply]
    exact seriesAction_commutator_loopAd hρ f e x
  | succ n ih =>
    rw [pow_succ', mul_apply, ih, map_add, LinearMap.sub_apply, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, seriesAction_commutator_loopAd, mul_smul_one, smul_one_mul,
      sub_self, add_zero, pow_succ' _ (n + 1), mul_apply]

variable (κ) in
/-- The residue by which the conjugate of the action of a loop `x` by the exponential of `f ⊗ e`
differs from the action of the conjugate, at level one. -/
def expResidue (f : LaurentSeries R) (e : g) (N : ℕ) (x : LaurentSeries R ⊗[ℂ] g) : R :=
  ∑ n ∈ range N, ((n + 1).factorial : ℂ)⁻¹ • loopResidue κ f e ((loopAd f e ^ n) x)

/-- The exponential series of the brackets with a loop of `e`. -/
theorem truncExp_commutator_seriesAction (f : LaurentSeries R) {x : LaurentSeries R ⊗[ℂ] g}
    {N I : ℕ} (hx : (loopAd f e ^ N) x = 0) (hI : N < I) :
    truncExp (LinearMap.mulLeft ℂ (seriesAction hρ R (f ⊗ₜ e)) -
      LinearMap.mulRight ℂ (seriesAction hρ R (f ⊗ₜ e))) I (seriesAction hρ R x) =
        seriesAction hρ R (truncExp (loopAd f e) N x) + (ℓ • expResidue κ f e N x) • 1 := by
  obtain ⟨J, rfl⟩ := Nat.exists_eq_add_of_lt hI
  have h1 : truncExp (loopAd f e) N x = truncExp (loopAd f e) (N + J + 1) x := by
    rw [truncExp_apply, truncExp_apply, add_assoc, sum_range_add, left_eq_add]
    exact sum_eq_zero fun n _ => by rw [pow_map_zero_of_le (by omega) hx, smul_zero]
  have h2 : expResidue κ f e N x = expResidue κ f e (N + J) x := by
    rw [expResidue, expResidue, sum_range_add, left_eq_add]
    exact sum_eq_zero fun n _ => by rw [pow_map_zero_of_le (by omega) hx, map_zero, smul_zero]
  rw [h1, h2, truncExp_apply, truncExp_apply, sum_range_succ', sum_range_succ', expResidue]
  simp only [pow_commutator_seriesAction, smul_add, sum_add_distrib, map_add, map_sum, map_smul,
    pow_zero, one_apply, smul_sum, sum_smul, smul_assoc, smul_comm ℓ]
  abel

/-- **The exponential of a loop conjugates the action of loops.** -/
theorem loopExp_seriesAction (f : LaurentSeries R) {x : LaurentSeries R ⊗[ℂ] g} {N : ℕ}
    (hx : (loopAd f e ^ N) x = 0) (w : R ⊗[ℂ] V) :
    loopExp hρ he hn f (seriesAction hρ R x w) =
      seriesAction hρ R (truncExp (loopAd f e) N x) (loopExp hρ he hn f w) +
        (ℓ • expResidue κ f e N x) • loopExp hρ he hn f w := by
  have hD := exists_pow_restrictScalars_apply_eq_zero hρ he hn f
  set D := seriesAction hρ R (f ⊗ₜ e) with hD0
  obtain ⟨M, hM⟩ := hD w
  obtain ⟨K, hK⟩ := hD (seriesAction hρ R x w)
  let B : Module.End R (R ⊗[ℂ] V) →ₗ[ℂ] (R ⊗[ℂ] V) →ₗ[ℂ] (R ⊗[ℂ] V) :=
    LinearMap.mk₂ ℂ (fun T w => T w) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun T _ _ => map_add T _ _) fun c T w => T.map_smul_of_tower c w
  have key := truncExp_bilin_sub_mem B (DA := LinearMap.mulLeft ℂ D - LinearMap.mulRight ℂ D)
    (DV := D.restrictScalars ℂ) (DW := D.restrictScalars ℂ) (fun T w => ?_) (seriesAction hρ R x) w
    ⊥ (N + 1 + M + K) fun i j hij => ?_
  · rw [truncExp_commutator_seriesAction hρ f hx (by omega), Submodule.mem_bot, sub_eq_zero,
      ← locExp_apply_eq_truncExp hD hM (by omega)] at key
    exact (locExp_apply_eq_truncExp hD hK (by omega)).trans key.symm
  · change D (T w) = (D * T - T * D) w + T (D w)
    rw [LinearMap.sub_apply, mul_apply, mul_apply, sub_add_cancel]
  · rw [Submodule.mem_bot]
    rcases lt_or_ge i (N + 1) with hi | hi
    · rw [pow_map_zero_of_le (by omega) hM, map_zero]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [show N + 1 + k = N + k + 1 by omega, pow_commutator_seriesAction,
        pow_map_zero_of_le (by omega) hx, pow_map_zero_of_le (by omega) hx]
      simp

end LieAlgebra.AffineLaurent
