/-
Closed curves of period one as parametrised links.
-/
import Canon.Knot.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Closed curves of period one as parametrised links

Disjoint embedded closed curves of period `1` in three-space, run through over `[0, 2π]` instead,
form a parametrised link.

## Main definitions

* `Homfly.Writhe.loopLink`: the link.
-/

noncomputable section

namespace Homfly.Writhe

open Set Function
open scoped ContDiff Manifold

/-- The derivative of a curve of period `1` run through over the period `2π`. -/
theorem deriv_comp_div {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {γ : ℝ → F}
    (hγ : Differentiable ℝ γ) (s : ℝ) :
    deriv (fun s => γ (s / (2 * Real.pi))) s =
      (2 * Real.pi)⁻¹ • deriv γ (s / (2 * Real.pi)) :=
  ((hγ _).hasDerivAt.scomp s
    (by simpa [div_eq_mul_inv] using (hasDerivAt_id' s).div_const (2 * Real.pi))).deriv

/-- Disjoint embedded closed curves of period `1`, as a link with curves of period `2π`. -/
def loopLink {n : ℕ} (c : Fin n → ℝ → EuclideanSpace ℝ (Fin 3))
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) (hp : ∀ i, Periodic (c i) 1)
    (hd : ∀ i t, deriv (c i) t ≠ 0)
    (hi : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, s - t = k) :
    Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n where
  toFun i s := c i (s / (2 * Real.pi))
  contMDiff' i := ((hc i).comp (contDiff_id.div_const _)).contMDiff
  periodic' i s := by
    show c i ((s + 2 * Real.pi) / (2 * Real.pi)) = c i (s / (2 * Real.pi))
    rw [add_div, div_self (by positivity), hp i]
  mfderiv_ne_zero' i s h := by
    have h1 : deriv (fun s => c i (s / (2 * Real.pi))) s = 0 := by
      rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, h]
      rfl
    rw [deriv_comp_div ((hc i).differentiable (by simp))] at h1
    exact hd i _ ((smul_eq_zero.1 h1).resolve_left (by positivity))
  injective' i j s t h := by
    obtain ⟨hij, k, hk⟩ := hi i j _ _ h
    refine ⟨hij, k, ?_⟩
    field_simp at hk
    linarith

/-- The components of the link of closed curves of period `1`. -/
@[simp]
theorem loopLink_apply {n : ℕ} (c : Fin n → ℝ → EuclideanSpace ℝ (Fin 3))
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) (hp : ∀ i, Periodic (c i) 1)
    (hd : ∀ i t, deriv (c i) t ≠ 0)
    (hi : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, s - t = k) (i : Fin n) (s : ℝ) :
    loopLink c hc hp hd hi i s = c i (s / (2 * Real.pi)) :=
  rfl

end Homfly.Writhe
