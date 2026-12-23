/-
Strands given over one turn, extended to all angles by a monodromy and windings.
-/
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Extension of strands from one turn to all angles

A monodromy `π` and windings `m` act on lifted slots by `(a, l) ↦ (π a, l + m a)`.  Functions
given over the turn `[σ, σ + 2π)` extend to all angles by this action, and the extension is smooth
when near `σ` the functions continue by the action.

## Main definitions

* `Homfly.TorusLoop.extend π m σ f`: the extension.

## Main results

* `Homfly.TorusLoop.extend_add_two_pi`, `Homfly.TorusLoop.contDiff_extend`.
-/

noncomputable section

namespace Homfly.TorusLoop

open Set
open scoped ContDiff Topology

variable {n : ℕ} (π : Equiv.Perm (Fin n)) (m : Fin n → ℤ) (σ : ℝ) (f : Fin n → ℝ → ℝ)

/-- The action of a turn on lifted slots. -/
def turn : Equiv.Perm (Fin n × ℤ) where
  toFun c := (π c.1, c.2 + m c.1)
  invFun c := (π.symm c.1, c.2 - m (π.symm c.1))
  left_inv c := by simp
  right_inv c := by simp

/-- A turn commutes with moving the lift. -/
theorem turn_zpow_apply (j : ℤ) (a : Fin n) (l : ℤ) :
    (turn π m ^ j) (a, l) = (((turn π m ^ j) (a, 0)).1, ((turn π m ^ j) (a, 0)).2 + l) := by
  let S : Equiv.Perm (Fin n × ℤ) := Equiv.prodCongr (Equiv.refl _) (Equiv.addRight l)
  have hS : Commute S (turn π m) := Equiv.ext fun c => by
    simp [S, turn, add_right_comm]
  have h := DFunLike.congr_fun (hS.zpow_right j).eq (a, 0)
  simpa [S, Prod.map] using h.symm

/-- The turn which holds the angle `θ`. -/
def turnIndex (θ : ℝ) : ℤ := ⌊(θ - σ) / (2 * Real.pi)⌋

/-- The value of the lifted slot `c` at the angle `θ` moved back `j` turns. -/
def piece (j : ℤ) (a : Fin n) (θ : ℝ) : ℝ :=
  f ((turn π m ^ j) (a, 0)).1 (θ - 2 * Real.pi * j) + 2 * Real.pi * ((turn π m ^ j) (a, 0)).2

/-- The extension of `f` from `[σ, σ + 2π)` to all angles. -/
def extend (a : Fin n) (θ : ℝ) : ℝ :=
  piece π m f (turnIndex σ θ) a θ

/-- The turn which holds a point of `[σ + 2π j, σ + 2π (j + 1))` is `j`. -/
theorem turnIndex_eq {θ : ℝ} {j : ℤ} (h₁ : σ + 2 * Real.pi * j ≤ θ)
    (h₂ : θ < σ + 2 * Real.pi * (j + 1)) : turnIndex σ θ = j :=
  Int.floor_eq_iff.2 ⟨(le_div_iff₀ Real.two_pi_pos).2 (by linarith),
    (div_lt_iff₀ Real.two_pi_pos).2 (by linarith)⟩

/-- Over the turn `[σ, σ + 2π)` the extension is `f`. -/
theorem extend_eq {θ : ℝ} (hθ : θ ∈ Ico σ (σ + 2 * Real.pi)) (a : Fin n) :
    extend π m σ f a θ = f a θ := by
  rw [extend, turnIndex_eq σ (j := 0) (by simpa using hθ.1) (by simpa using hθ.2)]
  simp [piece]

/-- After a turn the extension goes on in the next slot, moved by the winding. -/
theorem extend_add_two_pi (a : Fin n) (θ : ℝ) :
    extend π m σ f a (θ + 2 * Real.pi) =
      extend π m σ f (π a) θ + 2 * Real.pi * m a := by
  have hj : turnIndex σ (θ + 2 * Real.pi) = turnIndex σ θ + 1 := by
    rw [turnIndex, turnIndex, ← Int.floor_add_one]
    congr 1
    field_simp
    ring
  rw [extend, extend, hj, piece, piece, zpow_add_one, Equiv.Perm.mul_apply,
    show turn π m (a, 0) = (π a, 0 + m a) from rfl, turn_zpow_apply π m _ _ (0 + m a)]
  simp only [zero_add]
  push_cast
  ring_nf

/-- After a turn an extension without windings goes on in the next slot. -/
theorem extend_zero_add_two_pi (a : Fin n) (θ : ℝ) :
    extend π 0 σ f a (θ + 2 * Real.pi) = extend π 0 σ f (π a) θ := by
  rw [extend_add_two_pi]; simp

variable {π} {m} {σ} {f}

/-- The extension is smooth when near `σ` the functions continue by the action of a turn. -/
theorem contDiff_extend (hf : ∀ a, ContDiff ℝ ∞ (f a))
    (hj : ∀ a, ∀ᶠ θ in 𝓝 σ, f a (θ + 2 * Real.pi) = f (π a) θ + 2 * Real.pi * m a) (a : Fin n) :
    ContDiff ℝ ∞ (extend π m σ f a) := by
  refine contDiff_iff_contDiffAt.2 fun θ₀ => ?_
  set j := turnIndex σ θ₀ with hjdef
  have hp : ∀ i : ℤ, ContDiff ℝ ∞ (piece π m f i a) := fun i =>
    ((hf _).comp (contDiff_id.sub contDiff_const)).add contDiff_const
  refine ((hp j).contDiffAt).congr_of_eventuallyEq ?_
  have h₁ : σ + 2 * Real.pi * j ≤ θ₀ := by
    have := (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le ((θ₀ - σ) / (2 * Real.pi)))
    rw [← turnIndex, ← hjdef] at this
    linarith
  have h₂ : θ₀ < σ + 2 * Real.pi * (j + 1) := by
    have := (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one ((θ₀ - σ) / (2 * Real.pi)))
    rw [← turnIndex, ← hjdef] at this
    linarith
  rcases h₁.lt_or_eq with h | h
  · filter_upwards [Ioo_mem_nhds h h₂] with θ hθ
    rw [extend, turnIndex_eq σ hθ.1.le hθ.2]
  · rw [← h] at h₂ ⊢
    set c := (turn π m ^ (j - 1)) (a, 0) with hc
    have hnext : (turn π m ^ j) (a, 0) = (π c.1, c.2 + m c.1) := by
      rw [show j = 1 + (j - 1) by ring, zpow_one_add, Equiv.Perm.mul_apply, ← hc]
      rfl
    have ht : Filter.Tendsto (fun θ : ℝ => θ - 2 * Real.pi * j) (𝓝 (σ + 2 * Real.pi * j)) (𝓝 σ) :=
      (continuous_id.sub continuous_const).tendsto' _ _ (by simp)
    filter_upwards [ht.eventually (hj c.1),
      Ioo_mem_nhds (show σ + 2 * Real.pi * (j - 1) < σ + 2 * Real.pi * j by linarith [Real.pi_pos])
        h₂] with θ e hθ
    rcases lt_or_ge θ (σ + 2 * Real.pi * j) with hlt | hge
    · rw [extend, turnIndex_eq σ (j := j - 1) (by push_cast; linarith [hθ.1])
        (by push_cast; linarith), piece, piece, hnext, ← hc]
      rw [show θ - 2 * Real.pi * ((j - 1 : ℤ) : ℝ) = θ - 2 * Real.pi * j + 2 * Real.pi by
        push_cast; ring, e]
      push_cast
      ring
    · rw [extend, turnIndex_eq σ hge hθ.2]

end Homfly.TorusLoop
