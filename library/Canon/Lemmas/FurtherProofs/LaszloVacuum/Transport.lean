/-
Homomorphisms to the module of functions on a flow-stable set carry exponentials to flows.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Canon.Lemmas.FurtherProofs.LaszloVacuum.FunctionModule

/-!
# Exponentials and flows

Let a module of affine `sl_N` map to the module of functions on a flow-stable set `𝒯` of linear
forms.  The value at `T` of the image of `exp (a x) u`, for a root loop `x`, is the value of the
image of `u` at the end of the flow of `x` from `T`, as long as the flow stays in `𝒯`.

## Main results

* `LaszloVacuum.eq_sum_of_hasDerivAt`: functions whose derivatives of some order vanish.
* `LaszloVacuum.valueAt_flow`: exponentials and flows.
-/

noncomputable section

open Finset LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear Module Topology
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloVacuum

/-- Taylor's formula for successive derivatives the last of which vanishes. -/
theorem eq_sum_of_hasDerivAt {r : ℝ} (n : ℕ) (p : ℕ → ℂ → ℂ)
    (hp : ∀ j, ∀ b ∈ Metric.ball (0 : ℂ) r, HasDerivAt (p j) (p (j + 1) b) b)
    (hn : ∀ b ∈ Metric.ball (0 : ℂ) r, p n b = 0) {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) r) :
    p 0 a = ∑ j ∈ range n, (j.factorial : ℂ)⁻¹ * a ^ j * p j 0 := by
  induction n generalizing p a with
  | zero => exact hn a ha
  | succ n ih =>
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r :=
      Metric.mem_ball_self (dist_nonneg.trans_lt (Metric.mem_ball.1 ha))
    have h1 : ∀ b ∈ Metric.ball (0 : ℂ) r, HasDerivAt (fun b => p 0 b -
        ∑ j ∈ range (n + 1), (j.factorial : ℂ)⁻¹ * b ^ j * p j 0) 0 b := by
      intro b hb
      have h2 := ih (fun j => p (j + 1)) (fun j => hp (j + 1)) hn hb
      have h3 : HasDerivAt (fun b => ∑ j ∈ range (n + 1), (j.factorial : ℂ)⁻¹ * b ^ j * p j 0)
          (∑ j ∈ range (n + 1), (j.factorial : ℂ)⁻¹ * (j * b ^ (j - 1)) * p j 0) b :=
        HasDerivAt.fun_sum fun j _ => ((hasDerivAt_pow j b).const_mul _).mul_const _
      have h5 : p (0 + 1) b -
          ∑ j ∈ range (n + 1), (j.factorial : ℂ)⁻¹ * (j * b ^ (j - 1)) * p j 0 = 0 := by
        rw [zero_add, sub_eq_zero, h2, sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
        refine sum_congr rfl fun j _ => ?_
        rw [Nat.add_sub_cancel, Nat.factorial_succ]
        have h4 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero j)
        push_cast at h4 ⊢
        field_simp
      have h6 := (hp 0 b hb).fun_sub h3
      rwa [h5] at h6
    have h2 := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
      (fun b hb => (h1 b hb).differentiableAt.differentiableWithinAt)
      (fun b hb => (h1 b hb).deriv) ha h0
    rw [sum_range_succ' _ n] at h2
    simpa [sub_eq_zero, sum_range_succ', zero_pow] using h2

variable {n : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin (n + 2)) ℂ)} {hκs : κ.IsSymm} {ℓ ℓ' : ℂ}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {ρ : LevelModule hκ hκs ℓ W}
  {M : Type*} [AddCommGroup M] [Module ℂ M] {ρ' : LevelModule hκ hκs ℓ' M}
  {S 𝒯 : Set (Dual ℂ W)} {c : ℂ}

/-- **Exponentials and flows.** -/
theorem valueAt_flow (htr : ∀ X Y : sl (Fin (n + 2)) ℂ, κ X Y = (X.1 * Y.1).trace)
    (hρ : IsSmoothModule ρ)
    {hnil : ∀ (i j : Fin (n + 2)) (h : i ≠ j) (m : ℤ) (w : W),
      ∃ k, (ρ.toLieHom (rootLoop hκ hκs i j h m) ^ k) w = 0}
    (hnil' : ∀ (i j : Fin (n + 2)) (h : i ≠ j) (m : ℤ) (u : M),
      ∃ k, (ρ'.toLieHom (rootLoop hκ hκs i j h m) ^ k) u = 0) (h𝒯 : IsFlowStable hnil 𝒯)
    (hS : IsLineOpen S) (h𝒯S : 𝒯 ⊆ S) (hℓ : ℓ * c = ℓ')
    {Φ : M →ₗ[ℂ] homogeneousFunctions hS c ⧸ vanishingFunctions hS c 𝒯}
    (hΦ : ∀ f x u, Φ (ρ'.toLieHom (loop hκ hκs (f ⊗ₜ x)) u) =
      (functionModule htr hρ h𝒯 hS h𝒯S hℓ).toLieHom (loop hκ hκs (f ⊗ₜ x)) (Φ u))
    {i j : Fin (n + 2)} (h : i ≠ j) (m : ℤ) {T : Dual ℂ W} (hT : T ∈ 𝒯) {r : ℝ}
    (hr : ∀ b ∈ Metric.ball (0 : ℂ) r, T ∘ₗ flow (hnil i j h m) b ∈ 𝒯) {a : ℂ}
    (ha : a ∈ Metric.ball (0 : ℂ) r) (u : M) :
    valueAt hS c (hr a ha) (Φ u) = valueAt hS c hT (Φ (flow (hnil' i j h m) a u)) := by
  set D := ρ'.toLieHom (rootLoop hκ hκs i j h m)
  choose f hf using fun u => Submodule.mkQ_surjective _ (Φ u)
  obtain ⟨k, hk⟩ := hnil' i j h m u
  have hval : ∀ (T : Dual ℂ W) (hT : T ∈ 𝒯) (u : M), valueAt hS c hT (Φ u) = (f u).1 T :=
    fun T hT u => by rw [← hf u]; rfl
  have hder : ∀ (v : M), ∀ b ∈ Metric.ball (0 : ℂ) r, HasDerivAt
      (fun b => (f v).1 (T ∘ₗ flow (hnil i j h m) b))
        ((f (D v)).1 (T ∘ₗ flow (hnil i j h m) b)) b := by
    intro v b hb
    have h1 : Φ (D v) = Submodule.mkQ _ (loopRep ρ hS c (rootLoop hκ hκs i j h m) (f v)) := by
      rw [show Φ (D v) = _ from hΦ _ _ v, ← hf v]
      rfl
    have h2 : (f (D v)).1 (T ∘ₗ flow (hnil i j h m) b) =
        along S (ρ.toLieHom (rootLoop hκ hκs i j h m)) (f v) (T ∘ₗ flow (hnil i j h m) b) := by
      rw [← hval _ (hr b hb), h1]
      rfl
    rw [h2]
    refine (f v).2.1.hasDerivAt_flow hS _ ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hb] with b' hb' using h𝒯S (hr b' hb')
  have key := eq_sum_of_hasDerivAt k (fun l b => (f ((D ^ l) u)).1 (T ∘ₗ flow (hnil i j h m) b))
    (fun l b hb => by rw [pow_succ', End.mul_apply]; exact hder _ b hb)
    (fun b hb => by rw [← hval _ (hr b hb), hk, map_zero, map_zero]) ha
  rw [hval]
  refine key.trans ?_
  rw [flow_apply _ a hk, map_sum, map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, hval, flow_zero]
  rfl

end LaszloVacuum

end
