/-
Morse charts at all critical points without moving a regular level.
-/
import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.Manifold.LocalExtremum
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.GradientField

/-!
# Morse charts keeping a level

A Morse function whose zero level is regular is changed near its critical points to one with
Morse charts there, with the same critical points, values and second derivatives at them, and the
same sign everywhere.

## Main results

* `HandleCalculus.Trisect.exists_morseCharts_keep_sign`
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]

/-- A Morse function with regular zero level gets Morse charts at all critical points, keeping
its sign everywhere. -/
theorem exists_morseCharts_keep_sign {g : M → ℝ} (hg : IsMorseFunction (𝓡 n) g)
    (hg0 : ∀ q, IsCriticalPoint (𝓡 n) g q → g q ≠ 0) :
    ∃ f' : M → ℝ, IsMorseFunction (𝓡 n) f' ∧
      (∀ q, IsCriticalPoint (𝓡 n) f' q ↔ IsCriticalPoint (𝓡 n) g q) ∧
      (∀ q, IsCriticalPoint (𝓡 n) g q →
        f' q = g q ∧ chartHessian (𝓡 n) f' q = chartHessian (𝓡 n) g q ∧
          ∃ i, HasMorseIndex n f' q i) ∧
      ∀ x, (g x < 0 → f' x < 0) ∧ (0 < g x → 0 < f' x) ∧ (g x = 0 → f' x = 0) := by
  obtain ⟨f', hf', heq, hhess, hiff, hval, hchart⟩ :=
    exists_isMorseFunction_forall_isMorseChart_of_finite hg hg.finite_setOf_isCriticalPoint
      (C := {x | g x = 0}) (isClosed_eq hg.1.continuous continuous_const)
  have hcrit : ∀ q, IsCriticalPoint (𝓡 n) f' q → f' q = g q :=
    fun q hq => hval q ((hiff q).1 hq)
  have hextr : ∀ {y}, IsLocalExtr f' y → IsCriticalPoint (𝓡 n) f' y := fun {y} hy => by
    refine (isCriticalPoint_iff_fderiv_eq_zero BoundarylessManifold.isInteriorPoint
      (hf'.1.mdifferentiable (by simp) y)).2 (IsLocalExtr.fderiv_eq_zero ?_)
    have hc := (continuousAt_extChartAt_symm (I := 𝓡 n) y).tendsto
    rw [extChartAt_to_inv] at hc
    have h1 : IsExtrFilter f' (𝓝 y) ((extChartAt (𝓡 n) y).symm (extChartAt (𝓡 n) y y)) := by
      rw [extChartAt_to_inv]
      exact hy
    exact h1.comp_tendsto hc
  have hside : ∀ x, (g x < 0 → f' x < 0) ∧ (0 < g x → 0 < f' x) ∧ (g x = 0 → f' x = 0) := by
    intro x
    refine ⟨fun hx => ?_, fun hx => ?_, fun hx => (heq hx).trans hx⟩
    · obtain ⟨m, hm, hmax⟩ := (isClosed_le hg.1.continuous continuous_const).isCompact
        |>.exists_isMaxOn ⟨x, hx.le⟩ hf'.1.continuous.continuousOn
      by_contra hcon
      have hxm : f' x ≤ f' m := hmax hx.le
      obtain ⟨y, hy, hym⟩ : ∃ y, g y < 0 ∧ f' m ≤ f' y := by
        rcases (show g m ≤ 0 from hm).lt_or_eq with h' | h'
        · exact ⟨m, h', le_rfl⟩
        · exact ⟨x, hx, ((heq h').trans h').le.trans (not_lt.1 hcon)⟩
      have hc : IsCriticalPoint (𝓡 n) f' y := by
        refine hextr (.inr ?_)
        filter_upwards [(isOpen_lt hg.1.continuous continuous_const).mem_nhds hy] with z hz
        exact (show f' z ≤ f' m from hmax (le_of_lt (show g z < 0 from hz))).trans hym
      have hy' : f' y < 0 := (hcrit y hc) ▸ hy
      linarith [not_lt.1 hcon]
    · obtain ⟨m, hm, hmin⟩ := (isClosed_le continuous_const hg.1.continuous).isCompact
        |>.exists_isMinOn ⟨x, hx.le⟩ hf'.1.continuous.continuousOn
      by_contra hcon
      have hxm : f' m ≤ f' x := hmin hx.le
      obtain ⟨y, hy, hym⟩ : ∃ y, 0 < g y ∧ f' y ≤ f' m := by
        rcases (show 0 ≤ g m from hm).lt_or_eq with h' | h'
        · exact ⟨m, h', le_rfl⟩
        · exact ⟨x, hx, (not_lt.1 hcon).trans ((heq h'.symm).trans h'.symm).ge⟩
      have hc : IsCriticalPoint (𝓡 n) f' y := by
        refine hextr (.inl ?_)
        filter_upwards [(isOpen_lt continuous_const hg.1.continuous).mem_nhds hy] with z hz
        exact hym.trans (show f' m ≤ f' z from hmin (le_of_lt (show 0 < g z from hz)))
      have hy' : 0 < f' y := (hcrit y hc) ▸ hy
      linarith [not_lt.1 hcon]
  refine ⟨f', hf', hiff, fun q hq => ⟨hval q hq, hhess q hq, ?_⟩, hside⟩
  obtain ⟨i, χ, hχa, hχp, hχ0, hχf⟩ := hchart q hq (hg0 q hq)
  exact ⟨min i n, min_le_right _ _, χ, hχa, hχp, hχ0,
    fun w hw => by simpa only [morseSign_min] using hχf w hw⟩

end HandleCalculus.Trisect

end
