/-
Automorphisms of a filtered Lie algebra as exponentials.
-/
import Mathlib.Algebra.Lie.Derivation.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Tactic.Module

/-!
# Automorphisms of a filtered Lie algebra

Let a Lie algebra have a finite decreasing filtration and an element that acts on the `m`-th
quotient by the number `m`. An automorphism that is the identity on all quotients is then
`exp (ad z)` for an element `z` of the first step: to first order it is an inner derivation, and
one corrects `z` step by step.

* `FurtherTheory.DualPoissonExp.IsGradedBy`: the filtrations.
* `FurtherTheory.DualPoissonExp.IsGradedBy.exists_exp_ad_eq`: the automorphisms.
-/

noncomputable section

namespace FurtherTheory.DualPoissonExp

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- A finite decreasing filtration of a Lie algebra, with an element `h` that acts by `m` on the
`m`-th quotient. -/
structure IsGradedBy (F : ℤ → Submodule ℂ L) (h : L) (N : ℕ) : Prop where
  antitone : Antitone F
  lie_mem : ∀ {a b : ℤ} {x y : L}, x ∈ F a → y ∈ F b → ⁅x, y⁆ ∈ F (a + b)
  mem_zero : h ∈ F 0
  lie_sub_mem : ∀ {m : ℤ} {x : L}, x ∈ F m → ⁅h, x⁆ - (m : ℂ) • x ∈ F (m + 1)
  top : F (-N) = ⊤
  bot : F N = ⊥

/-- The linear maps that raise the filtration by `k`. -/
def raising (F : ℤ → Submodule ℂ L) (k : ℤ) : Submodule ℂ (Module.End ℂ L) where
  carrier := {f | ∀ m, ∀ x ∈ F m, f x ∈ F (m + k)}
  zero_mem' := fun _ _ _ => zero_mem _
  add_mem' := fun hf hg m x hx => add_mem (hf m x hx) (hg m x hx)
  smul_mem' := fun c _ hf m x hx => Submodule.smul_mem _ c (hf m x hx)

variable {F : ℤ → Submodule ℂ L} {h : L} {N : ℕ}

/-- A product raises by the sum. -/
theorem mul_mem_raising {k l : ℤ} {f g : Module.End ℂ L} (hf : f ∈ raising F k)
    (hg : g ∈ raising F l) : f * g ∈ raising F (k + l) := fun m x hx => by
  have := hf _ _ (hg m x hx)
  rwa [add_assoc, add_comm l] at this

/-- The identity raises by zero. -/
theorem one_mem_raising : (1 : Module.End ℂ L) ∈ raising F 0 := fun m x hx => by
  rwa [add_zero]

/-- A power raises by the exponent. -/
theorem pow_mem_raising {f : Module.End ℂ L} (hf : f ∈ raising F 1) (n : ℕ) :
    f ^ n ∈ raising F n := by
  induction n with
  | zero => exact one_mem_raising
  | succ n ih => rw [pow_succ, Nat.cast_succ]; exact mul_mem_raising ih hf

/-- The exponential of `ad z` preserves the bracket. -/
theorem exp_ad_lie {z : L} (hz : IsNilpotent (LieAlgebra.ad ℂ L z)) (x y : L) :
    letI : Module ℚ (Module.End ℂ L) := Module.compHom _ (algebraMap ℚ ℂ)
    IsNilpotent.exp (LieAlgebra.ad ℂ L z) ⁅x, y⁆ =
      ⁅IsNilpotent.exp (LieAlgebra.ad ℂ L z) x, IsNilpotent.exp (LieAlgebra.ad ℂ L z) y⁆ := by
  let : Module ℚ L := Module.compHom _ (algebraMap ℚ ℂ)
  let := LieRing.toNonUnitalNonAssocRing L
  have : SMulCommClass ℂ L L := LieAlgebra.smulCommClass ℂ L
  have : IsScalarTower ℂ L L := LieAlgebra.isScalarTower ℂ L
  exact Module.End.exp_mul_of_derivation ℂ L (LieAlgebra.ad ℂ L z)
    (fun a b => (leibniz_lie z a b).trans (add_comm _ _)) hz x y

namespace IsGradedBy

variable (hF : IsGradedBy F h N)
include hF

/-- A map that raises by more raises by less. -/
theorem raising_mono {k l : ℤ} (hkl : k ≤ l) : raising F l ≤ raising F k :=
  fun _ hf m x hx => hF.antitone (by omega) (hf m x hx)

/-- A map that raises by the length of the filtration vanishes. -/
theorem eq_zero {k : ℤ} (hk : 2 * N ≤ k) {f : Module.End ℂ L} (hf : f ∈ raising F k) : f = 0 :=
  LinearMap.ext fun x => by
    have h1 := hF.antitone (show (N : ℤ) ≤ -N + k by omega) (hf (-N) x (by rw [hF.top]; trivial))
    rwa [hF.bot, Submodule.mem_bot] at h1

/-- A map that raises by one is nilpotent. -/
theorem pow_eq_zero {f : Module.End ℂ L} (hf : f ∈ raising F 1) : f ^ (2 * N) = 0 :=
  hF.eq_zero (k := (2 * N : ℕ)) (by push_cast; exact le_rfl) (pow_mem_raising hf _)

/-- The adjoint action of an element of a step raises by the step. -/
theorem ad_mem {k : ℤ} {x : L} (hx : x ∈ F k) : LieAlgebra.ad ℂ L x ∈ raising F k :=
  fun m y hy => by
    have := hF.lie_mem hx hy
    rwa [add_comm] at this

/-- The difference of an automorphism and the identity is to first order an inner derivation. -/
theorem sub_ad_mem {ψ : Module.End ℂ L} (hψ : ∀ x y, ψ ⁅x, y⁆ = ⁅ψ x, ψ y⁆) {k : ℤ} (hk : 1 ≤ k)
    (h1 : ψ - 1 ∈ raising F k) :
    ψ - 1 - LieAlgebra.ad ℂ L (-(k : ℂ)⁻¹ • (ψ h - h)) ∈ raising F (k + 1) := by
  intro m x hx
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hd : ψ x - x ∈ F (m + k) := h1 m x hx
  have he : ψ h - h ∈ F k := by simpa using h1 0 h hF.mem_zero
  have hd' := h1 _ _ (hF.lie_sub_mem hx)
  have hd'' := hF.lie_sub_mem hd
  have hed : ⁅ψ h - h, ψ x - x⁆ ∈ F (m + (k + 1)) :=
    hF.antitone (by omega) (hF.lie_mem he hd)
  have key : (k : ℂ) • (ψ x - x) + ⁅ψ h - h, x⁆ =
      (ψ - 1) (⁅h, x⁆ - (m : ℂ) • x) - (⁅h, ψ x - x⁆ - ((m + k : ℤ) : ℂ) • (ψ x - x)) -
        ⁅ψ h - h, ψ x - x⁆ := by
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, hψ, map_smul, lie_sub, sub_lie,
      Int.cast_add]
    module
  have e : (ψ - 1 - LieAlgebra.ad ℂ L (-(k : ℂ)⁻¹ • (ψ h - h))) x =
      (k : ℂ)⁻¹ • ((k : ℂ) • (ψ x - x) + ⁅ψ h - h, x⁆) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hk0, one_smul]
    simp only [LinearMap.sub_apply, Module.End.one_apply, LieAlgebra.ad_apply, smul_lie, neg_smul,
      neg_lie, sub_neg_eq_add]
  rw [e, key]
  refine Submodule.smul_mem _ _ (sub_mem (sub_mem ?_ ?_) hed)
  · rwa [add_assoc, add_comm 1] at hd'
  · rwa [add_assoc] at hd''

/-- The exponential as a sum. -/
theorem exp_eq_sum {f : Module.End ℂ L} (hf : f ∈ raising F 1) :
    letI : Module ℚ (Module.End ℂ L) := Module.compHom _ (algebraMap ℚ ℂ)
    IsNilpotent.exp f = ∑ i ∈ Finset.range (2 * N + 2), ((i.factorial : ℂ)⁻¹) • f ^ i := by
  let : Module ℚ (Module.End ℂ L) := Module.compHom _ (algebraMap ℚ ℂ)
  rw [IsNilpotent.exp_eq_sum (k := 2 * N + 2) (by rw [pow_add, hF.pow_eq_zero hf, zero_mul])]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (algebraMap ℚ ℂ ((i.factorial : ℚ)⁻¹)) • f ^ i = _
  rw [map_inv₀, map_natCast]

/-- The exponential is the identity to first order. -/
theorem exp_sub_one_mem {f : Module.End ℂ L} (hf : f ∈ raising F 1) :
    letI : Module ℚ (Module.End ℂ L) := Module.compHom _ (algebraMap ℚ ℂ)
    IsNilpotent.exp f - 1 ∈ raising F 1 := by
  rw [hF.exp_eq_sum hf, Finset.sum_range_succ', Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    pow_zero, add_sub_cancel_right]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (hF.raising_mono (by push_cast; omega) (pow_mem_raising hf (i + 1)))

/-- Changing `X` by `D` changes its powers to higher order. -/
theorem pow_add_sub_mem {X D : Module.End ℂ L} {k : ℤ} (hk : 1 ≤ k) (hX : X ∈ raising F 1)
    (hD : D ∈ raising F k) (m : ℕ) : (X + D) ^ (m + 1) - X ^ (m + 1) ∈ raising F (k + m) := by
  induction m with
  | zero => simpa using hD
  | succ m ih =>
    have e : (X + D) ^ (m + 1 + 1) - X ^ (m + 1 + 1) =
        (X + D) * ((X + D) ^ (m + 1) - X ^ (m + 1)) + D * X ^ (m + 1) := by
      rw [pow_succ' (X + D), pow_succ' X]
      noncomm_ring
    rw [e]
    refine add_mem (hF.raising_mono ?_ (mul_mem_raising (add_mem hX (hF.raising_mono hk hD)) ih))
      (hF.raising_mono ?_ (mul_mem_raising hD (pow_mem_raising hX (m + 1)))) <;>
    · push_cast; omega

/-- Changing `X` by `D` changes the exponential by `D` to first order. -/
theorem exp_add_sub_mem {X D : Module.End ℂ L} {k : ℤ} (hk : 1 ≤ k) (hX : X ∈ raising F 1)
    (hD : D ∈ raising F k) :
    letI : Module ℚ (Module.End ℂ L) := Module.compHom _ (algebraMap ℚ ℂ)
    IsNilpotent.exp (X + D) - IsNilpotent.exp X - D ∈ raising F (k + 1) := by
  rw [hF.exp_eq_sum hX, hF.exp_eq_sum (add_mem hX (hF.raising_mono hk hD)),
    ← Finset.sum_sub_distrib, Finset.sum_range_succ', Finset.sum_range_succ']
  have e : ∀ (S : Module.End ℂ L), S + (((0 + 1 : ℕ).factorial : ℂ)⁻¹ • (X + D) ^ (0 + 1) -
      ((0 + 1 : ℕ).factorial : ℂ)⁻¹ • X ^ (0 + 1)) + (((0 : ℕ).factorial : ℂ)⁻¹ • (X + D) ^ 0 -
        ((0 : ℕ).factorial : ℂ)⁻¹ • X ^ 0) - D = S := fun S => by simp
  rw [e]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← smul_sub]
  exact Submodule.smul_mem _ _ (hF.raising_mono (by push_cast; omega)
    (hF.pow_add_sub_mem hk hX hD (i + 1)))

/-- **An automorphism that is the identity to first order is `exp (ad z)`.** -/
theorem exists_exp_ad_eq {φ : Module.End ℂ L} (hφ : ∀ x y, φ ⁅x, y⁆ = ⁅φ x, φ y⁆)
    (h1 : φ - 1 ∈ raising F 1) :
    letI : Module ℚ (Module.End ℂ L) := Module.compHom _ (algebraMap ℚ ℂ)
    ∃ z ∈ F 1, IsNilpotent (LieAlgebra.ad ℂ L z) ∧ φ = IsNilpotent.exp (LieAlgebra.ad ℂ L z) := by
  let : Module ℚ (Module.End ℂ L) := Module.compHom _ (algebraMap ℚ ℂ)
  suffices H : ∀ k : ℕ, ∃ z ∈ F 1,
      φ - IsNilpotent.exp (LieAlgebra.ad ℂ L z) ∈ raising F ((k : ℤ) + 1) by
    obtain ⟨z, hz, hk⟩ := H (2 * N)
    exact ⟨z, hz, ⟨_, hF.pow_eq_zero (hF.ad_mem hz)⟩,
      sub_eq_zero.1 (hF.eq_zero (by push_cast; omega) hk)⟩
  intro k
  induction k with
  | zero => exact ⟨0, zero_mem _, by simpa using h1⟩
  | succ k ih =>
    obtain ⟨z, hz, hR⟩ := ih
    have hn : IsNilpotent (LieAlgebra.ad ℂ L z) := ⟨_, hF.pow_eq_zero (hF.ad_mem hz)⟩
    set X := LieAlgebra.ad ℂ L z with hX
    have hnX : LieAlgebra.ad ℂ L (-z) = -X := map_neg _ z
    set ψ := IsNilpotent.exp (-X) * φ with hψ
    have hψlie : ∀ x y, ψ ⁅x, y⁆ = ⁅ψ x, ψ y⁆ := fun x y => by
      have h2 := exp_ad_lie (z := -z) (hnX ▸ hn.neg) (φ x) (φ y)
      rw [hnX] at h2
      rw [hψ, Module.End.mul_apply, hφ, h2]
      rfl
    have hX1 : X ∈ raising F 1 := hF.ad_mem hz
    have hψ1 : ψ - 1 ∈ raising F ((k : ℤ) + 1) := by
      have e : ψ - 1 = (IsNilpotent.exp (-X) - 1) * (φ - IsNilpotent.exp X) +
          (φ - IsNilpotent.exp X) := by
        rw [hψ, sub_mul, mul_sub, IsNilpotent.exp_neg_mul_exp_self hn]
        noncomm_ring
      rw [e]
      exact add_mem (hF.raising_mono (by omega)
        (mul_mem_raising (hF.exp_sub_one_mem (neg_mem hX1)) hR)) hR
    have hk : (1 : ℤ) ≤ (k : ℤ) + 1 := by omega
    set w := -(((k : ℤ) + 1 : ℤ) : ℂ)⁻¹ • (ψ h - h) with hw
    have hwF : w ∈ F ((k : ℤ) + 1) := Submodule.smul_mem _ _ (by simpa using hψ1 0 h hF.mem_zero)
    refine ⟨z + w, add_mem hz (hF.antitone hk hwF), ?_⟩
    have h3 := hF.sub_ad_mem hψlie hk hψ1
    rw [← hw] at h3
    have h4 := hF.exp_add_sub_mem hk hX1 (hF.ad_mem hwF)
    have h5 : IsNilpotent.exp X * (ψ - 1) = φ - IsNilpotent.exp X := by
      rw [hψ, mul_sub, ← mul_assoc, IsNilpotent.exp_mul_exp_neg_self hn, one_mul, mul_one]
    have e : φ - IsNilpotent.exp (LieAlgebra.ad ℂ L (z + w)) =
        (IsNilpotent.exp X - 1) * (ψ - 1) + (ψ - 1 - LieAlgebra.ad ℂ L w) -
          (IsNilpotent.exp (X + LieAlgebra.ad ℂ L w) - IsNilpotent.exp X -
            LieAlgebra.ad ℂ L w) := by
      rw [map_add, ← hX, sub_mul, one_mul, h5]
      abel
    rw [e, Nat.cast_succ]
    refine sub_mem (add_mem (hF.raising_mono (by omega)
      (mul_mem_raising (hF.exp_sub_one_mem hX1) hψ1)) h3) h4

end IsGradedBy

end FurtherTheory.DualPoissonExp

end
