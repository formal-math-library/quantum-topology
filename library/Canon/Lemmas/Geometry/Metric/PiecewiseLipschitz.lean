/-
Curves that are Lipschitz on the sets of a finite closed cover.
-/
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Piecewise Lipschitz curves

A curve in a metric space that is Lipschitz on each set of a finite closed cover of an interval is
Lipschitz on the interval, whatever the order of the pieces.
-/

open Set

namespace Metric

variable {X β : Type*} [PseudoMetricSpace X]

/-- A curve that is `v`-Lipschitz on finitely many closed sets covering `[u, T]` moves at most
`v * (T - u)` from `u` to `T`. -/
theorem dist_le_of_finite_closed_cover {γ : ℝ → X} {v : ℝ} (s : Finset β) (A : β → Set ℝ)
    (hA : ∀ b ∈ s, IsClosed (A b))
    (hlip : ∀ b ∈ s, ∀ u ∈ A b, ∀ t ∈ A b, u ≤ t → dist (γ u) (γ t) ≤ v * (t - u))
    {u T : ℝ} (huT : u ≤ T) (hcov : ∀ t ∈ Icc u T, ∃ b ∈ s, t ∈ A b) :
    dist (γ u) (γ T) ≤ v * (T - u) := by
  classical
  induction s using Finset.strongInduction generalizing u with
  | _ s ih =>
    obtain ⟨b, hb, hub⟩ := hcov u ⟨le_rfl, huT⟩
    obtain ⟨t₁, ht₁, hmax⟩ := (isCompact_Icc.inter_left (hA b hb)).exists_isMaxOn
      ⟨u, hub, le_rfl, huT⟩ continuousOn_id
    have h₁ := hlip b hb u hub t₁ ht₁.1 ht₁.2.1
    rcases eq_or_lt_of_le ht₁.2.2 with e | hlt
    · rwa [e] at h₁
    have hsub : Ioc t₁ T ⊆ ⋃ b' ∈ s.erase b, A b' := fun t ht => by
      obtain ⟨b', hb', htb'⟩ := hcov t ⟨ht₁.2.1.trans ht.1.le, ht.2⟩
      simp only [mem_iUnion, exists_prop, Finset.mem_erase]
      refine ⟨b', ⟨?_, hb'⟩, htb'⟩
      rintro rfl
      exact absurd (hmax (a := t) ⟨htb', ht₁.2.1.trans ht.1.le, ht.2⟩) (not_le.2 ht.1)
    have hcov' : ∀ t ∈ Icc t₁ T, ∃ b' ∈ s.erase b, t ∈ A b' := fun t ht => by
      have := closure_minimal hsub
        (isClosed_biUnion_finset fun b' hb' => hA b' (Finset.mem_of_mem_erase hb'))
        (show t ∈ closure (Ioc t₁ T) by rwa [closure_Ioc hlt.ne])
      simpa using this
    have h₂ := ih _ (Finset.erase_ssubset hb) (fun b' hb' => hA b' (Finset.mem_of_mem_erase hb'))
      (fun b' hb' => hlip b' (Finset.mem_of_mem_erase hb')) ht₁.2.2 hcov'
    calc dist (γ u) (γ T) ≤ dist (γ u) (γ t₁) + dist (γ t₁) (γ T) := dist_triangle _ _ _
      _ ≤ v * (t₁ - u) + v * (T - t₁) := add_le_add h₁ h₂
      _ = v * (T - u) := by rw [← mul_add]; congr 1; abel

end Metric
