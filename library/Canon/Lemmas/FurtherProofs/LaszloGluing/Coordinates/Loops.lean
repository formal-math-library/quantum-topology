/-
Loops of words without their poles.
-/
import Canon.Lemmas.FurtherProofs.LaszloRoute.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Loops without their poles

The loop of a word with smooth coefficients is meromorphic at zero, and so is its inverse.  Their
poles are removed by a power of the coordinate that does not depend on the parameter.

## Main result

* `LaszloRoute.exists_regular_loop`
-/

noncomputable section

open Topology QuantumRep.SUn
open scoped ContDiff Matrix.Norms.L2Operator

namespace LaszloRoute

variable {N : ℕ} {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {t₀ : T}

/-- **Loops without their poles**: a power of the coordinate makes the loop of a word and its
inverse holomorphic. -/
theorem exists_regular_loop (L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (T → ℂ)))
    (hL : ∀ f ∈ L, ContDiffAt ℝ ∞ f.2.2 t₀) :
    ∃ (m : ℕ) (Q P : T → ℂ → Matrix (Fin N) (Fin N) ℂ),
      (∀ s, ContDiffAt ℝ ∞ (fun q : T × ℂ => Q q.1 q.2) (t₀, s) ∧
        ContDiffAt ℝ ∞ (fun q : T × ℂ => P q.1 q.2) (t₀, s)) ∧
      (∀ t, Differentiable ℂ (Q t) ∧ Differentiable ℂ (P t)) ∧
      ∀ t, ∀ s ≠ 0, Q t s = s ^ m • loopMatrix (wordAt L t) s ∧
        loopMatrix (wordAt L t) s * P t s = s ^ m • 1 := by
  induction L with
  | nil => exact ⟨0, fun _ _ => 1, fun _ _ => 1, fun s => ⟨contDiffAt_const, contDiffAt_const⟩,
      fun t => ⟨differentiable_const _, differentiable_const _⟩, fun t s hs => by
        have h : loopMatrix (wordAt [] t) s = (1 : Matrix (Fin N) (Fin N) ℂ) := rfl
        simp [h]⟩
  | cons f L ih =>
    obtain ⟨p, k, a⟩ := f
    obtain ⟨m, Q, P, hc, hd, he⟩ := ih fun f hf => hL f (List.mem_cons_of_mem _ hf)
    have ha : ContDiffAt ℝ ∞ a t₀ := hL _ List.mem_cons_self
    let R : ℂ → T → ℂ → Matrix (Fin N) (Fin N) ℂ := fun c t s =>
      s ^ k.natAbs • 1 + (c * a t * s ^ (k.natAbs + k).toNat) • Matrix.single p.1.1 p.1.2 1
    have hRc : ∀ c s, ContDiffAt ℝ ∞ (fun q : T × ℂ => R c q.1 q.2) (t₀, s) := fun c s => by
      have h1 : ContDiffAt ℝ ∞ (fun q : T × ℂ => a q.1) (t₀, s) := ha.comp (t₀, s) contDiffAt_fst
      exact ((contDiffAt_snd.pow _).smul contDiffAt_const).add
        (((contDiffAt_const.mul h1).mul (contDiffAt_snd.pow _)).smul contDiffAt_const)
    have hRd : ∀ c t, Differentiable ℂ (R c t) := fun c t => by
      exact ((differentiable_id.pow _).smul_const _).add
        (((differentiable_const _).mul (differentiable_id.pow _)).smul_const _)
    have hR : ∀ c t, ∀ s ≠ 0, R c t s =
        s ^ k.natAbs • (1 + Matrix.single p.1.1 p.1.2 (c * a t * s ^ k)) := fun c t s hs => by
      have h1 : s ^ (k.natAbs + k).toNat = s ^ k.natAbs * s ^ k := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_add₀ hs, zpow_natCast]
      change s ^ k.natAbs • 1 + _ • _ = _
      rw [smul_add, Matrix.smul_single, Matrix.smul_single, smul_eq_mul, smul_eq_mul, mul_one, h1,
        mul_left_comm]
    refine ⟨k.natAbs + m, fun t s => R 1 t s * Q t s, fun t s => P t s * R (-1) t s,
      fun s => ⟨(hRc 1 s).mul (hc s).1, (hc s).2.mul (hRc (-1) s)⟩,
      fun t => ⟨(hRd 1 t).mul (hd t).1, (hd t).2.mul (hRd (-1) t)⟩, fun t s hs => ⟨?_, ?_⟩⟩
    · change R 1 t s * Q t s = s ^ (k.natAbs + m) •
        ((1 + Matrix.single p.1.1 p.1.2 (a t * s ^ k)) * loopMatrix (wordAt L t) s)
      rw [hR 1 t s hs, (he t s hs).1, smul_mul_smul_comm, ← pow_add, one_mul]
    · change (1 + Matrix.single p.1.1 p.1.2 (a t * s ^ k)) * loopMatrix (wordAt L t) s *
        (P t s * R (-1) t s) = _
      have h1 : (1 + Matrix.single p.1.1 p.1.2 (a t * s ^ k)) *
          (1 + Matrix.single p.1.1 p.1.2 (-1 * a t * s ^ k)) = (1 : Matrix (Fin N) (Fin N) ℂ) := by
        rw [mul_add, mul_one, add_mul, one_mul, Matrix.single_mul_single_of_ne _ _ _ _ p.2.symm,
          add_zero, add_assoc, ← Matrix.single_add]
        simp
      rw [mul_assoc, ← mul_assoc (loopMatrix _ _), (he t s hs).2, hR (-1) t s hs,
        smul_mul_smul_comm, one_mul, mul_smul_comm, h1, ← pow_add, add_comm m]

end LaszloRoute

end
