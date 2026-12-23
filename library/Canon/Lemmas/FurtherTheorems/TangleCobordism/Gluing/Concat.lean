/-
Closed curves made of pieces: the curve that runs through finitely many smooth arcs in turn.
-/
import Canon.Knot.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Curves made of pieces

Let `c j` be smooth curves, for `j` in a finite type, and let `σ` be a permutation such that the
end of the piece `c j` at the parameter `1` is continued by the start of the piece `c (σ j)` at
the parameter `0`: the two curves agree there up to the shift of the parameter by `1`.  The curve
`FurtherTheorems.TangleCobordism.concat σ c j` runs through the pieces `j`, `σ j`, `σ (σ j)`, …, one
for each unit of the parameter.  It is smooth, also in further parameters, and closed.

## Main results

* `FurtherTheorems.TangleCobordism.contDiff_concat`: smoothness, for families of pieces.
* `FurtherTheorems.TangleCobordism.concat_add_int`: the pieces follow one another.
-/

open scoped ContDiff Topology
open Filter

namespace FurtherTheorems.TangleCobordism

variable {J V : Type*}

/-- The point of parameter `t` of the curve that runs through the pieces `j`, `σ j`, `σ (σ j)`, …,
one for each unit of the parameter. -/
noncomputable def concat (σ : Equiv.Perm J) (c : J → ℝ → V) (j : J) (t : ℝ) : V :=
  c ((σ ^ ⌊t⌋) j) (t - ⌊t⌋)

/-- The first piece of the curve. -/
theorem concat_of_mem_Ico (σ : Equiv.Perm J) (c : J → ℝ → V) (j : J) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) 1) : concat σ c j t = c j t := by
  have h : ⌊t⌋ = 0 := Int.floor_eq_iff.2 ⟨by exact_mod_cast ht.1, by simpa using ht.2⟩
  rw [concat, h, zpow_zero, Equiv.Perm.one_apply, Int.cast_zero, sub_zero]

/-- After `k` units of the parameter the curve runs on from the piece `σ ^ k j`. -/
theorem concat_add_int (σ : Equiv.Perm J) (c : J → ℝ → V) (j : J) (t : ℝ) (k : ℤ) :
    concat σ c j (t + k) = concat σ c ((σ ^ k) j) t := by
  rw [concat, concat, Int.floor_add_intCast, zpow_add, Equiv.Perm.mul_apply, Int.cast_add,
    add_sub_add_right_eq_sub]

section Smooth

variable {E : Type*}

/-- Near the parameter `t₀` the curve is one piece, if consecutive pieces continue one another. -/
theorem concat_eventuallyEq [TopologicalSpace E] {σ : Equiv.Perm J} {c : J → E → ℝ → V}
    (hσ : ∀ j u₀, ∀ᶠ p : E × ℝ in 𝓝 (u₀, 0), c j p.1 (1 + p.2) = c (σ j) p.1 p.2) (j : J)
    (u₀ : E) (t₀ : ℝ) :
    (fun p : E × ℝ => concat σ (fun j => c j p.1) j p.2) =ᶠ[𝓝 (u₀, t₀)]
      fun p => c ((σ ^ ⌊t₀⌋) j) p.1 (p.2 - ⌊t₀⌋) := by
  obtain ⟨k, hk⟩ : ∃ k, ⌊t₀⌋ = k := ⟨_, rfl⟩
  rw [hk]
  have hle : (k : ℝ) ≤ t₀ := hk ▸ Int.floor_le t₀
  have hlt : ∀ᶠ p : E × ℝ in 𝓝 (u₀, t₀), p.2 < k + 1 :=
    (continuous_snd.tendsto (u₀, t₀)).eventually (gt_mem_nhds (hk ▸ Int.lt_floor_add_one t₀))
  rcases hle.eq_or_lt with rfl | h
  · have hsub : Tendsto (fun p : E × ℝ => (p.1, p.2 - k)) (𝓝 (u₀, (k : ℝ))) (𝓝 (u₀, 0)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by rw [sub_self])
    have hgt : ∀ᶠ p : E × ℝ in 𝓝 (u₀, (k : ℝ)), (k : ℝ) - 1 < p.2 :=
      (continuous_snd.tendsto (u₀, (k : ℝ))).eventually (lt_mem_nhds (by
        show (k : ℝ) - 1 < k
        exact sub_lt_self _ zero_lt_one))
    filter_upwards [hsub.eventually (hσ ((σ ^ (k - 1)) j) u₀), hlt, hgt] with p hp h1 h2
    rcases lt_or_ge p.2 k with h3 | h3
    · have hf : ⌊p.2⌋ = k - 1 := Int.floor_eq_iff.2 ⟨by push_cast; exact h2.le, by
        push_cast; exact sub_lt_iff_lt_add.1 (sub_lt_sub_right h3 _)⟩
      have e : (σ ^ k) j = σ ((σ ^ (k - 1)) j) := by
        rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel]
      rw [concat, hf, e, ← hp]
      congr 1
      push_cast
      ring
    · rw [concat, Int.floor_eq_iff.2 ⟨h3, h1⟩]
  · have hgt : ∀ᶠ p : E × ℝ in 𝓝 (u₀, t₀), (k : ℝ) < p.2 :=
      (continuous_snd.tendsto (u₀, t₀)).eventually (lt_mem_nhds h)
    filter_upwards [hlt, hgt] with p h1 h2
    rw [concat, Int.floor_eq_iff.2 ⟨h2.le, h1⟩]

/-- The curve that runs through smooth pieces which continue one another is smooth, also in the
parameters of a family. -/
theorem contDiff_concat [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {σ : Equiv.Perm J} {c : J → E → ℝ → V}
    (hσ : ∀ j u₀, ∀ᶠ p : E × ℝ in 𝓝 (u₀, 0), c j p.1 (1 + p.2) = c (σ j) p.1 p.2)
    (hc : ∀ j, ContDiff ℝ ∞ fun p : E × ℝ => c j p.1 p.2) (j : J) :
    ContDiff ℝ ∞ fun p : E × ℝ => concat σ (fun j => c j p.1) j p.2 := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  refine ContDiffAt.congr_of_eventuallyEq ?_ (concat_eventuallyEq hσ j p.1 p.2)
  exact ((hc _).comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))).contDiffAt

end Smooth

end FurtherTheorems.TangleCobordism
