/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ConformalBlock.Propagation.Loops
import Canon.Lemmas.FurtherProofs.VerlindeLoops.Basic

/-!
# The commutators of loops with parameters

Loops with coefficients in a `ℂ`-algebra `R` act on `R ⊗ V` for each smooth module `V` of the affine
algebra, with the commutators of the affine algebra: those of the loop algebra and a residue.

## Main results

* `LieAlgebra.AffineLaurent.seriesAction_commutator`: **the commutator of two loops.**
* `LieAlgebra.AffineLaurent.exists_pow_seriesAction_apply_eq_zero`: **loops of a root vector act
  locally nilpotently.**
-/

noncomputable section

open HahnSeries LaurentSeries
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaurentSeries

variable {R M : Type*} [CommRing R] [AddCommGroup M]

/-- A Laurent series without its terms below `N`. -/
theorem coeff_sub_sum_single (f : LaurentSeries R) {k N : ℤ} (hk : k < N) :
    (f - ∑ k ∈ Finset.Ico f.order N, single k (f.coeff k)).coeff k = 0 := by
  rw [coeff_sub, HahnSeries.coeff_sum]
  rcases le_or_gt f.order k with h1 | h1
  · rw [Finset.sum_eq_single_of_mem k (Finset.mem_Ico.2 ⟨h1, hk⟩) fun j _ hj =>
      coeff_single_of_ne hj.symm, coeff_single_same, sub_self]
  · rw [coeff_eq_zero_of_lt_order h1, Finset.sum_eq_zero fun j hj =>
      coeff_single_of_ne (h1.trans_le (Finset.mem_Ico.1 hj).1).ne, sub_zero]

/-- An additive map on Laurent series vanishes if it does on the monomials and on the series of high
order. -/
theorem eq_zero_of_single {B : LaurentSeries R →+ M} {N : ℤ}
    (hN : ∀ f : LaurentSeries R, (∀ k < N, f.coeff k = 0) → B f = 0)
    (h : ∀ m r, B (single m r) = 0) (f : LaurentSeries R) : B f = 0 := by
  have h0 := hN _ fun k => coeff_sub_sum_single f
  rwa [map_sub, map_sum, Finset.sum_eq_zero fun k _ => h k _, sub_zero] at h0

/-- The orders of two series add up at least. -/
theorem coeff_mul_eq_zero_of_add_lt {f h : LaurentSeries R} {M N : ℤ}
    (hf : ∀ k < M, f.coeff k = 0) (hh : ∀ k < N, h.coeff k = 0) {k : ℤ} (hk : k < M + N) :
    (f * h).coeff k = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  have := (Finset.mem_antidiagonal.1 hij).2.2
  rcases lt_or_ge ij.1 M with h1 | h1
  · rw [hf _ h1, zero_mul]
  · rw [hh _ (by omega), mul_zero]

/-- The residue of an exact differential vanishes. -/
theorem coeff_derivative_mul_add (f h : LaurentSeries R) :
    (derivative R f * h).coeff (-1) + (derivative R h * f).coeff (-1) = 0 := by
  have hd : ∀ {f : LaurentSeries R} {N : ℤ}, (∀ k < N, f.coeff k = 0) →
      ∀ k < N - 1, (derivative R f).coeff k = 0 := fun hf k hk => by
    rw [derivative_apply, hasseDeriv_coeff, hf _ (by push_cast; omega), smul_zero]
  have key : ∀ f h : LaurentSeries R,
      (∀ m r, (derivative R (single m r) * h).coeff (-1) +
        (derivative R h * single m r).coeff (-1) = 0) →
      (derivative R f * h).coeff (-1) + (derivative R h * f).coeff (-1) = 0 := fun f h hs => by
    have hh : ∀ k < h.order, h.coeff k = 0 := fun k hk => coeff_eq_zero_of_lt_order hk
    refine eq_zero_of_single (B := AddMonoidHom.mk' (fun f => (derivative R f * h).coeff (-1) +
      (derivative R h * f).coeff (-1)) fun f f' => ?_) (N := 1 - h.order) (fun f hf => ?_) hs f
    · simp only [map_add, add_mul, mul_add, coeff_add]
      abel
    · rw [AddMonoidHom.mk'_apply, coeff_mul_eq_zero_of_add_lt (hd hf) hh (by omega),
        coeff_mul_eq_zero_of_add_lt (hd hh) hf (by omega), add_zero]
  refine key f h fun m r => ?_
  rw [add_comm]
  refine key h _ fun n s => ?_
  simp only [derivative_apply, hasseDeriv_single, single_mul_single, coeff_single,
    Ring.choose_one_right, Nat.cast_one]
  by_cases hmn : m + n = 0
  · rw [if_pos (by omega), if_pos (by omega), eq_neg_of_add_eq_zero_right hmn, neg_smul, neg_mul,
      smul_mul_assoc, smul_mul_assoc, mul_comm s r, neg_add_cancel]
  · rw [if_neg (by omega), if_neg (by omega), add_zero]

end LaurentSeries

namespace LieAlgebra.AffineLaurent

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : LevelModule hκ hκs ℓ V} (hρ : IsSmoothModule ρ) {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The action of a monomial loop on a pure tensor. -/
theorem seriesAction_single_tmul (m : ℤ) (r s : R) (x : g) (v : V) :
    seriesAction hρ R (single m r ⊗ₜ x) (s ⊗ₜ v) = (s * r) ⊗ₜ modeMap ρ m x v := by
  rw [seriesAction_tmul, finsum_eq_single _ m, coeff_single_same, TensorProduct.smul_tmul',
    smul_eq_mul]
  intro n hn
  rw [coeff_single_of_ne hn, TensorProduct.zero_tmul]

/-- Loops of high order kill a vector. -/
theorem exists_forall_seriesAction_apply_eq_zero (w : R ⊗[ℂ] V) : ∃ N : ℤ,
    ∀ (f : LaurentSeries R) (x : g), (∀ k < N, f.coeff k = 0) →
      seriesAction hρ R (f ⊗ₜ x) w = 0 := by
  induction w with
  | zero => exact ⟨0, fun f x _ => map_zero _⟩
  | tmul r v =>
    obtain ⟨N, hN⟩ := hρ v
    refine ⟨N, fun f x hf => ?_⟩
    rw [seriesAction_tmul, finsum_eq_zero_of_forall_eq_zero, smul_zero]
    intro n
    rcases lt_or_ge n N with h | h
    · rw [hf n h, TensorProduct.zero_tmul]
    · rw [show modeMap ρ n x v = 0 from
        hN _ x fun k hk => coeff_single_of_ne (by omega), TensorProduct.tmul_zero]
  | add w w' hw hw' =>
    obtain ⟨N, hN⟩ := hw
    obtain ⟨N', hN'⟩ := hw'
    refine ⟨max N N', fun f x hf => ?_⟩
    rw [map_add, hN f x fun k hk => hf k (lt_max_of_lt_left hk),
      hN' f x fun k hk => hf k (lt_max_of_lt_right hk), add_zero]

/-- The commutator of two monomial loops. -/
theorem seriesAction_commutator_single (m n : ℤ) (r s : R) (x y : g) :
    seriesAction hρ R (single m r ⊗ₜ x) * seriesAction hρ R (single n s ⊗ₜ y) -
        seriesAction hρ R (single n s ⊗ₜ y) * seriesAction hρ R (single m r ⊗ₜ x) =
      seriesAction hρ R ((single m r * single n s) ⊗ₜ ⁅x, y⁆) +
        (algebraMap ℂ R (ℓ * κ x y) * (derivative R (single m r) * single n s).coeff (-1)) •
          1 := by
  refine TensorProduct.AlgebraTensorModule.ext fun t v => ?_
  have h := LinearMap.congr_fun ((currents ρ hρ).commutator m n x y) v
  change modeMap ρ m x (modeMap ρ n y v) - modeMap ρ n y (modeMap ρ m x v) = _ at h
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.add_apply]
  simp only [single_mul_single, seriesAction_single_tmul]
  rw [mul_right_comm t s r, mul_assoc t r s, ← TensorProduct.tmul_sub, h]
  rw [derivative_apply, hasseDeriv_single, single_mul_single, coeff_single]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
    TensorProduct.tmul_add]
  congr 1
  by_cases hmn : m + n = 0
  · rw [if_pos hmn, if_pos (by push_cast; omega), TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', Ring.choose_one_right, Algebra.smul_def,
      zsmul_eq_mul, smul_eq_mul, map_mul, map_intCast]
    congr 1
    ring
  · rw [if_neg hmn, if_neg (by push_cast; omega), zero_smul, TensorProduct.tmul_zero, mul_zero,
      zero_smul]

variable {hρ} in
/-- The commutator of two loops, if it is known for the monomials in place of the first. -/
theorem seriesAction_commutator_of_single {h : LaurentSeries R} {x y : g}
    (hs : ∀ m (r : R), seriesAction hρ R (single m r ⊗ₜ x) * seriesAction hρ R (h ⊗ₜ y) -
        seriesAction hρ R (h ⊗ₜ y) * seriesAction hρ R (single m r ⊗ₜ x) =
      seriesAction hρ R ((single m r * h) ⊗ₜ ⁅x, y⁆) +
        (algebraMap ℂ R (ℓ * κ x y) * (derivative R (single m r) * h).coeff (-1)) • 1)
    (f : LaurentSeries R) :
    seriesAction hρ R (f ⊗ₜ x) * seriesAction hρ R (h ⊗ₜ y) -
        seriesAction hρ R (h ⊗ₜ y) * seriesAction hρ R (f ⊗ₜ x) =
      seriesAction hρ R ((f * h) ⊗ₜ ⁅x, y⁆) +
        (algebraMap ℂ R (ℓ * κ x y) * (derivative R f * h).coeff (-1)) • 1 := by
  refine LinearMap.ext fun w => sub_eq_zero.1 ?_
  obtain ⟨N, hN⟩ := exists_forall_seriesAction_apply_eq_zero hρ w
  obtain ⟨N', hN'⟩ := exists_forall_seriesAction_apply_eq_zero hρ (seriesAction hρ R (h ⊗ₜ y) w)
  have hh : ∀ k < h.order, h.coeff k = 0 := fun k hk => coeff_eq_zero_of_lt_order hk
  let B : LaurentSeries R →+ R ⊗[ℂ] V := AddMonoidHom.mk' (fun f =>
      (seriesAction hρ R (f ⊗ₜ x) * seriesAction hρ R (h ⊗ₜ y) -
        seriesAction hρ R (h ⊗ₜ y) * seriesAction hρ R (f ⊗ₜ x)) w -
      (seriesAction hρ R ((f * h) ⊗ₜ ⁅x, y⁆) +
        (algebraMap ℂ R (ℓ * κ x y) * (derivative R f * h).coeff (-1)) • 1) w) fun f f' => by
    simp only [TensorProduct.add_tmul, map_add, add_mul, mul_add, coeff_add, add_smul,
      LinearMap.add_apply, LinearMap.sub_apply]
    abel
  refine eq_zero_of_single (B := B) (N := max (max N N') (max (N - h.order) (1 - h.order)))
    (fun f hf => ?_) (fun m r => ?_) f
  · have h1 : ∀ {M : ℤ}, M ≤ max (max N N') (max (N - h.order) (1 - h.order)) →
        ∀ k < M, f.coeff k = 0 := fun hM k hk => hf k (hk.trans_le hM)
    simp only [B, AddMonoidHom.mk'_apply, LinearMap.sub_apply, LinearMap.add_apply,
      Module.End.mul_apply, LinearMap.smul_apply]
    rw [hN' f x (h1 (by simp)), hN f x (h1 (by simp)), map_zero,
      hN (f * h) _ fun k hk => coeff_mul_eq_zero_of_add_lt (M := N - h.order) (h1 (by simp)) hh
        (by omega),
      coeff_mul_eq_zero_of_add_lt (M := -h.order) (fun k hk => ?_) hh (by omega)]
    · simp
    · rw [derivative_apply, hasseDeriv_coeff, h1 (M := 1 - h.order) (by simp) _
        (by push_cast; omega), smul_zero]
  · exact sub_eq_zero.2 (LinearMap.congr_fun (hs m r) w)

/-- **The commutator of two loops with parameters.** -/
theorem seriesAction_commutator (f h : LaurentSeries R) (x y : g) :
    seriesAction hρ R (f ⊗ₜ x) * seriesAction hρ R (h ⊗ₜ y) -
        seriesAction hρ R (h ⊗ₜ y) * seriesAction hρ R (f ⊗ₜ x) =
      seriesAction hρ R ((f * h) ⊗ₜ ⁅x, y⁆) +
        (algebraMap ℂ R (ℓ * κ x y) * (derivative R f * h).coeff (-1)) • 1 := by
  refine seriesAction_commutator_of_single (fun m r => ?_) f
  have h1 := seriesAction_commutator_of_single (x := y) (y := x) (h := single m r)
    (fun n s => seriesAction_commutator_single hρ n m s r y x) h
  rw [← neg_sub, h1, ← lie_skew y x, TensorProduct.tmul_neg, map_neg, neg_add, neg_neg, mul_comm h,
    eq_neg_of_add_eq_zero_right (coeff_derivative_mul_add h (single m r)), mul_neg,
    show κ x y = κ y x from hκs.eq x y]
  exact congrArg _ (neg_smul _ _).symm

variable {e : g} (he : κ e e = 0)

include he in
/-- Loops of an isotropic element commute. -/
theorem seriesAction_commute (f h : LaurentSeries R) :
    Commute (seriesAction hρ R (f ⊗ₜ e)) (seriesAction hρ R (h ⊗ₜ e)) := by
  have h1 := seriesAction_commutator hρ f h e e
  rwa [lie_self, TensorProduct.tmul_zero, map_zero, he, mul_zero, map_zero, zero_mul, zero_smul,
    add_zero, sub_eq_zero] at h1

include he in
/-- **Loops of a root vector act locally nilpotently** if the monomials do. -/
theorem exists_pow_seriesAction_apply_eq_zero
    (hn : ∀ (m : ℤ) (v : V), ∃ k, (modeMap ρ m e ^ k) v = 0) (f : LaurentSeries R)
    (w : R ⊗[ℂ] V) : ∃ k, (seriesAction hρ R (f ⊗ₜ e) ^ k) w = 0 := by
  have hs : ∀ (m : ℤ) (r : R) (w : R ⊗[ℂ] V),
      ∃ k, (((seriesAction hρ R (single m r ⊗ₜ e)).restrictScalars ℂ) ^ k) w = 0 := fun m r w => by
    induction w with
    | zero => exact ⟨0, map_zero _⟩
    | tmul s v =>
      obtain ⟨k, hk⟩ := hn m v
      refine ⟨k, ?_⟩
      have h1 : ∀ j, (((seriesAction hρ R (single m r ⊗ₜ e)).restrictScalars ℂ) ^ j) (s ⊗ₜ v) =
          (s * r ^ j) ⊗ₜ (modeMap ρ m e ^ j) v := fun j => by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ', Module.End.mul_apply, ih, LinearMap.restrictScalars_apply,
            seriesAction_single_tmul, pow_succ, mul_assoc, pow_succ', Module.End.mul_apply]
      rw [h1, hk, TensorProduct.tmul_zero]
    | add w w' hw hw' =>
      obtain ⟨k, hk⟩ := hw
      obtain ⟨k', hk'⟩ := hw'
      exact ⟨max k k', by rw [map_add, Module.End.pow_map_zero_of_le (le_max_left _ _) hk,
        Module.End.pow_map_zero_of_le (le_max_right _ _) hk', add_zero]⟩
  obtain ⟨N, hN⟩ := exists_forall_seriesAction_apply_eq_zero hρ w
  have hc : ∀ f h : LaurentSeries R, Commute ((seriesAction hρ R (f ⊗ₜ e)).restrictScalars ℂ)
      ((seriesAction hρ R (h ⊗ₜ e)).restrictScalars ℂ) := fun f h =>
    LinearMap.ext fun v => LinearMap.congr_fun (seriesAction_commute hρ he f h).eq v
  obtain ⟨k, hk⟩ := CFT.Propagation.exists_pow_sum_eq_zero (Finset.Ico f.order N)
    (fun k => (seriesAction hρ R (single k (f.coeff k) ⊗ₜ e)).restrictScalars ℂ)
    (fun i j => hc _ _) w fun i _ => hs _ _ w
  refine ⟨k, ?_⟩
  set f₀ := ∑ k ∈ Finset.Ico f.order N, single k (f.coeff k) with hf₀
  have h0 : ∑ k ∈ Finset.Ico f.order N,
      (seriesAction hρ R (single k (f.coeff k) ⊗ₜ e)).restrictScalars ℂ =
        (seriesAction hρ R (f₀ ⊗ₜ e)).restrictScalars ℂ := LinearMap.ext fun v => by
    simp [hf₀, TensorProduct.sum_tmul, LinearMap.sum_apply]
  have h1 : ∀ j, (seriesAction hρ R (f ⊗ₜ e) ^ j) w = (seriesAction hρ R (f₀ ⊗ₜ e) ^ j) w :=
    fun j => by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply, ← sub_eq_zero,
          ← LinearMap.sub_apply, ← map_sub, ← TensorProduct.sub_tmul, ← Module.End.mul_apply,
          ((seriesAction_commute hρ he _ _).pow_right j).eq, Module.End.mul_apply,
          hN _ _ fun k => coeff_sub_sum_single f, map_zero]
  rw [h0, Module.End.pow_apply] at hk
  rw [h1, Module.End.pow_apply]
  exact hk

/-- The bracket with the loop `f ⊗ e` in the loop algebra. -/
def loopAd (f : LaurentSeries R) (e : g) : Module.End ℂ (LaurentSeries R ⊗[ℂ] g) :=
  TensorProduct.map (LinearMap.mulLeft ℂ f) (ad ℂ g e)

variable (κ) in
/-- The residue of a loop against `f ⊗ e`. -/
def loopResidue (f : LaurentSeries R) (e : g) : LaurentSeries R ⊗[ℂ] g →ₗ[ℂ] R :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun h y => κ e y • (derivative R f * h).coeff (-1))
    (fun h h' y => by rw [mul_add, coeff_add, smul_add])
    (fun c h y => by rw [mul_smul_comm, HahnSeries.coeff_smul, smul_comm])
    (fun h y y' => by rw [map_add, add_smul])
    (fun c h y => by rw [map_smul, smul_eq_mul, mul_smul]))

/-- The commutator of the loop `f ⊗ e` with any loop. -/
theorem seriesAction_commutator_loopAd (f : LaurentSeries R) (e : g)
    (x : LaurentSeries R ⊗[ℂ] g) :
    seriesAction hρ R (f ⊗ₜ e) * seriesAction hρ R x -
        seriesAction hρ R x * seriesAction hρ R (f ⊗ₜ e) =
      seriesAction hρ R (loopAd f e x) + (ℓ • loopResidue κ f e x) • 1 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, mul_add, add_mul, add_sub_add_comm, hx, hy, map_add, map_add, smul_add,
      add_smul]
    exact add_add_add_comm _ _ _ _
  | tmul h y =>
    rw [seriesAction_commutator]
    refine congrArg (fun r : R => seriesAction hρ R _ + r • 1) ?_
    rw [map_mul, mul_assoc, ← Algebra.smul_def, ← Algebra.smul_def]
    rfl

end LieAlgebra.AffineLaurent
