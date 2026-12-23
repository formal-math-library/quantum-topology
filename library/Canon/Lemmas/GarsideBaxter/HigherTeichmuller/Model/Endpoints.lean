/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.GarsideBaxter.Anosov.Endpoints
import Mathlib.Data.ZMod.Basic

/-!
# The vertices of an opposite sided polygon are endpoints of closed geodesics

Let a `2n`-gon, `n` odd, have its vertices carried to one another by elements of a group as the
opposite sided pairings do, the vertex `k + (n + 1)` going to the vertex `k`.  If two adjacent
vertices are endpoints of closed geodesics, then so are all.

## Main statements

* `GarsideBaxter.HigherTeichmuller.forall_mem_geodesicEndpoints`: the statement about polygons.
-/

open Matrix FockGoncharov Projectivization
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace GarsideBaxter.HigherTeichmuller

variable {Γ : Type*} [Group Γ] {ρ : Γ →* PSL(2, ℝ)}

/-- The endpoints are moved to endpoints by the image of `ρ`. -/
theorem map_smul_mem_geodesicEndpoints (δ : Γ) {x : ℙ ℝ (Fin 2 → ℝ)}
    (hx : x ∈ geodesicEndpoints ρ) : ρ δ • x ∈ geodesicEndpoints ρ := by
  obtain ⟨N, hN⟩ := QuotientGroup.mk_surjective (ρ δ)
  rw [← hN]
  exact Anosov.smul_mem_endpoints hN hx

/-- **Vertices of a polygon with opposite sides paired.**  If two adjacent vertices are endpoints
and each vertex `k + (n + 1)` is moved to the vertex `k`, then all vertices are endpoints. -/
theorem forall_mem_geodesicEndpoints {n : ℕ} [NeZero n] (γ : ZMod (2 * n) → Γ)
    (P : ZMod (2 * n) → ℙ ℝ (Fin 2 → ℝ))
    (hP : ∀ k, ρ (γ k) • P (k + n + 1) = P k) (h0 : P 0 ∈ geodesicEndpoints ρ)
    (h1 : P 1 ∈ geodesicEndpoints ρ) (k : ZMod (2 * n)) : P k ∈ geodesicEndpoints ρ := by
  have hstep : ∀ j, P j ∈ geodesicEndpoints ρ → P (j - 2) ∈ geodesicEndpoints ρ := fun j hj => by
    have h : ∀ i, P i ∈ geodesicEndpoints ρ → P (i - n - 1) ∈ geodesicEndpoints ρ := fun i hi => by
      have e := hP (i - n - 1)
      rw [show i - n - 1 + n + 1 = i by ring] at e
      exact e ▸ map_smul_mem_geodesicEndpoints _ hi
    have e : j - n - 1 - n - 1 = j - 2 - ((2 * n : ℕ) : ZMod (2 * n)) := by
      push_cast
      ring
    rw [ZMod.natCast_self, sub_zero] at e
    exact e ▸ h _ (h _ hj)
  have hdesc : ∀ m : ℕ, P (-(2 * m)) ∈ geodesicEndpoints ρ ∧
      P (1 - 2 * m) ∈ geodesicEndpoints ρ := fun m => by
    induction m with
    | zero => simpa using And.intro h0 h1
    | succ m ih =>
      refine ⟨?_, ?_⟩
      · rw [show -(2 * ((m + 1 : ℕ) : ZMod (2 * n))) = -(2 * m) - 2 by push_cast; ring]
        exact hstep _ ih.1
      · rw [show 1 - 2 * ((m + 1 : ℕ) : ZMod (2 * n)) = 1 - 2 * m - 2 by push_cast; ring]
        exact hstep _ ih.2
  obtain ⟨m, hm⟩ := Nat.even_or_odd' (-k).val
  have hk : k = -((-k).val : ZMod (2 * n)) := by rw [ZMod.natCast_zmod_val, neg_neg]
  rcases hm with hm | hm
  · rw [hk, hm]
    push_cast
    exact (hdesc m).1
  · rw [hk, hm, show -((2 * m + 1 : ℕ) : ZMod (2 * n)) = 1 - 2 * ((m + 1 : ℕ) : ZMod (2 * n)) by
      push_cast; ring]
    exact (hdesc (m + 1)).2

end GarsideBaxter.HigherTeichmuller
