/-
A flow which raises a function at unit speed near a regular level.
-/
import Canon.Bridge.Proofs.Waldhausen.Sweep.SideDiscs

/-!
# The flow at a regular level

A smooth function on a closed three-manifold with regular zeros is raised at unit speed near its
zeros by a flow.  So the flow carries the sides of a level to those of a nearby level.

## Main results

* `UniversalPairing.IsLevelFlow`, `UniversalPairing.exists_levelFlow`: the flow.
* `UniversalPairing.IsLevelFlow.eq_zero_iff`, `UniversalPairing.IsLevelFlow.pos_iff`: the sides.
-/

open Set Function Topology Canon
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {g : N → ℝ} {Φ : ℝ → N → N} {δ : ℝ}

/-- The flow `Φ` raises the function `g` at unit speed where it is small. -/
structure IsLevelFlow (g : N → ℝ) (Φ : ℝ → N → N) (δ : ℝ) : Prop where
  pos : 0 < δ
  contMDiff : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × N => Φ p.1 p.2
  zero : ∀ x, Φ 0 x = x
  add : ∀ s t x, Φ (s + t) x = Φ s (Φ t x)
  apply_flow : ∀ x t, |g x| < δ → |g x + t| < δ → g (Φ t x) = g x + t

/-- **A flow raises a function at unit speed near its regular zeros.** -/
theorem exists_levelFlow [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (hreg : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0) :
    ∃ Φ δ, IsLevelFlow g Φ δ := by
  obtain ⟨Φ, X, δ₀, Ω, hc, hΩ, -, hδ₀⟩ := exists_isFlowCollar isOpen_univ hg.contMDiffOn
    (isClosed_eq hg.continuous continuous_const).isCompact (subset_univ _)
    (fun x hx => hreg x hx) fun x hx => hx
  obtain ⟨δ₁, hδ₁, h⟩ : ∃ δ₁ > 0, ∀ x, |g x| < δ₁ → x ∈ Ω := by
    rcases Ωᶜ.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x _ => not_not.1 (h ▸ notMem_empty x : x ∉ Ωᶜ)⟩
    · obtain ⟨x, hx, hmin⟩ := hc.isOpen.isClosed_compl.isCompact.exists_isMinOn h
        hg.continuous.abs.continuousOn
      exact ⟨|g x|, abs_pos.2 fun h0 => hx (hΩ h0), fun y hy =>
        not_not.1 fun hyΩ => (isMinOn_iff.1 hmin y hyΩ).not_gt hy⟩
  exact ⟨Φ, min δ₀ δ₁, lt_min hδ₀ hδ₁, hc.contMDiff_flow, hc.zero, hc.add, fun x t hx ht =>
    (hc.move x (h x (hx.trans_le (min_le_right _ _))) t (ht.trans_le (min_le_left _ _))).2⟩

namespace IsLevelFlow

variable (h : IsLevelFlow g Φ δ)
include h

theorem neg_apply (t : ℝ) (x : N) : Φ (-t) (Φ t x) = x := by
  rw [← h.add, neg_add_cancel, h.zero]

theorem apply_neg (t : ℝ) (x : N) : Φ t (Φ (-t) x) = x := by
  rw [← h.add, add_neg_cancel, h.zero]

theorem contMDiff_time (t : ℝ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (Φ t) :=
  h.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

theorem apply_flow_zero {x : N} (hx : g x = 0) {t : ℝ} (ht : |t| < δ) : g (Φ t x) = t := by
  rw [h.apply_flow x t (by rw [hx, abs_zero]; exact h.pos) (by rwa [hx, zero_add]), hx, zero_add]

/-- The flow carries levels to levels. -/
theorem eq_zero_iff {x : N} {s : ℝ} (hs : |s| < δ) : g (Φ (-s) x) = 0 ↔ g x = s := by
  constructor
  · intro hx
    rw [← h.apply_neg s x, h.apply_flow_zero hx hs]
  · intro hx
    rw [h.apply_flow x (-s) (by rwa [hx]) (by rw [hx, add_neg_cancel, abs_zero]; exact h.pos), hx,
      add_neg_cancel]

/-- **The flow carries sides to sides.** -/
theorem pos_iff (hg : Continuous g) {x : N} {s : ℝ} (hs : |s| < δ) :
    0 < g (Φ (-s) x) ↔ s < g x := by
  by_cases h0 : g x = s
  · rw [(h.eq_zero_iff hs).2 h0, h0]
    exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  -- on the way the level which moves along is not crossed
  let G : ℝ → ℝ := fun r => g (Φ (-(r * s)) x) - (1 - r) * s
  have hG : Continuous G := (hg.comp (h.contMDiff.continuous.comp
    ((continuous_id.mul continuous_const).neg.prodMk continuous_const))).sub
      ((continuous_const.sub continuous_id).mul continuous_const)
  have hG0 : G 0 = g x - s := by simp [G, h.zero]
  have hG1 : G 1 = g (Φ (-s) x) := by simp [G]
  have hne : (0 : ℝ) ∉ uIcc (G 0) (G 1) := fun hmem => by
    obtain ⟨r, hr, hr0⟩ := intermediate_value_uIcc hG.continuousOn hmem
    rw [uIcc_of_le zero_le_one] at hr
    have h1 : |(1 - r) * s| < δ := by
      refine lt_of_le_of_lt ?_ hs
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hr.2)]
      exact mul_le_of_le_one_left (abs_nonneg s) (by linarith [hr.1])
    have h2 := (h.eq_zero_iff h1).2 (sub_eq_zero.1 hr0)
    rw [← h.add, show -((1 - r) * s) + -(r * s) = -s by ring] at h2
    exact h0 ((h.eq_zero_iff hs).1 h2)
  rw [← sub_pos (b := s), ← hG0, ← hG1]
  constructor <;> intro hpos <;> by_contra hle
  · exact hne (mem_uIcc.2 (.inl ⟨not_lt.1 hle, hpos.le⟩))
  · exact hne (mem_uIcc.2 (.inr ⟨not_lt.1 hle, hpos.le⟩))

end IsLevelFlow

end UniversalPairing
