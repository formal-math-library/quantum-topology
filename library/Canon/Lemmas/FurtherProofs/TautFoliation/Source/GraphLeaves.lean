/-
Leaves of an equation with Lipschitz coefficients that are graphs over a strip.
-/
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Leaves that are graphs

Near a closed curve in a leaf, cut open at a point, a foliation of a three-manifold is given by an
equation `ds = q dt + r dy` with Lipschitz coefficients.  The solutions of `ds/dt = q` that start at
the same height form a leaf, because they agree with the leaf through each of their points.

## Main results

* `FurtherProofs.TautFoliation.exists_leafHeights`
-/

open Set Filter Metric
open scoped ContDiff NNReal Topology

namespace FurtherProofs.TautFoliation

/-- The differential at `p` of a function whose graph passes through `(p, s)` and solves the
equation `ds = q dt + r dy`. -/
def leafSlope (q r : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ) (s : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  q (p.1, p.2, s) • ContinuousLinearMap.fst ℝ ℝ ℝ + r (p.1, p.2, s) • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem leafSlope_apply (q r : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ) (s a b : ℝ) :
    leafSlope q r p s (a, b) = q (p.1, p.2, s) * a + r (p.1, p.2, s) * b := rfl

variable {q r : ℝ × ℝ × ℝ → ℝ} {K : ℝ≥0} {w g : ℝ × ℝ → ℝ}

theorem hasDerivAt_leafSlope_fst {p : ℝ × ℝ} (h : HasFDerivAt w (leafSlope q r p (w p)) p) :
    HasDerivAt (fun t => w (t, p.2)) (q (p.1, p.2, w p)) p.1 := by
  have h1 : HasDerivAt (fun t : ℝ => (t, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, p.2)) p.1 h h1).congr_deriv
    (by simp [leafSlope_apply])

theorem hasDerivAt_leafSlope_snd {p : ℝ × ℝ} (h : HasFDerivAt w (leafSlope q r p (w p)) p) :
    HasDerivAt (fun y => w (p.1, y)) (r (p.1, p.2, w p)) p.2 := by
  have h1 : HasDerivAt (fun y : ℝ => (p.1, y)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (HasFDerivAt.comp_hasDerivAt (f := fun y : ℝ => (p.1, y)) p.2 h h1).congr_deriv
    (by simp [leafSlope_apply])

/-- A Lipschitz function is Lipschitz in the last variable. -/
theorem lipschitzWith_mk (hq : LipschitzWith K q) (t y : ℝ) :
    LipschitzWith K fun s => q (t, y, s) :=
  LipschitzWith.of_dist_le_mul fun s s' => (hq.dist_le_mul _ _).trans_eq (by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, max_eq_right dist_nonneg,
      max_eq_right dist_nonneg])

/-- A leaf that is a graph over a rectangle contains the solutions that start on it. -/
theorem eventually_eq_of_hasDerivAt (hq : LipschitzWith K q) (hr : LipschitzWith K r)
    {a b c d t₀ y₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (hy₀ : y₀ ∈ Ioo c d)
    (hw : ∀ t ∈ Ioo a b, ∀ y ∈ Ioo c d, HasFDerivAt w (leafSlope q r (t, y) (w (t, y))) (t, y))
    (hg : ∀ t ∈ Ioo a b, ∀ y ∈ Ioo c d,
      HasDerivAt (fun t => g (t, y)) (q (t, y, g (t, y))) t)
    (hg' : ∀ᶠ y in 𝓝 y₀, HasDerivAt (fun y => g (t₀, y)) (r (t₀, y, g (t₀, y))) y)
    (h0 : w (t₀, y₀) = g (t₀, y₀)) :
    ∀ᶠ y in 𝓝 y₀, ∀ t ∈ Ioo a b, w (t, y) = g (t, y) := by
  have h1 : (fun y => w (t₀, y)) =ᶠ[𝓝 y₀] fun y => g (t₀, y) :=
    ODE_solution_unique_of_eventually (v := fun y s => r (t₀, y, s)) (s := fun _ => univ) (K := K)
      (.of_forall fun y => (lipschitzWith_mk hr t₀ y).lipschitzOnWith)
      (eventually_of_mem (Ioo_mem_nhds hy₀.1 hy₀.2) fun y hy =>
        ⟨hasDerivAt_leafSlope_snd (hw t₀ ht₀ y hy), trivial⟩)
      (hg'.mono fun y hy => ⟨hy, trivial⟩) h0
  filter_upwards [h1, Ioo_mem_nhds hy₀.1 hy₀.2] with y h2 hy
  exact ODE_solution_unique_of_mem_Ioo (v := fun t s => q (t, y, s)) (s := fun _ => univ) (K := K)
    (fun t _ => (lipschitzWith_mk hq t y).lipschitzOnWith) ht₀
    (fun t ht => ⟨hasDerivAt_leafSlope_fst (hw t ht y hy), trivial⟩)
    (fun t ht => ⟨hg t ht y hy, trivial⟩) h2

/-- The solutions that start on a leaf stay on leaves. -/
theorem eventually_hasFDerivAt (hq : LipschitzWith K q) (hr : LipschitzWith K r)
    {a b c d t₀ y₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (hy₀ : y₀ ∈ Ioo c d)
    (hw : ∀ t ∈ Ioo a b, ∃ w : ℝ × ℝ → ℝ, w (t, y₀) = g (t, y₀) ∧
      ∀ᶠ p in 𝓝 (t, y₀), HasFDerivAt w (leafSlope q r p (w p)) p)
    (hg : ∀ t ∈ Ioo a b, ∀ y ∈ Ioo c d,
      HasDerivAt (fun t => g (t, y)) (q (t, y, g (t, y))) t)
    (h0 : ∀ᶠ p in 𝓝 (t₀, y₀), HasFDerivAt g (leafSlope q r p (g p)) p) {t : ℝ} (ht : t ∈ Ioo a b) :
    ∀ᶠ p in 𝓝 (t, y₀), HasFDerivAt g (leafSlope q r p (g p)) p := by
  refine (isPreconnected_Ioo.induction₂' (fun t t' : ℝ =>
    (∀ᶠ p in 𝓝 (t, y₀), HasFDerivAt g (leafSlope q r p (g p)) p) →
      ∀ᶠ p in 𝓝 (t', y₀), HasFDerivAt g (leafSlope q r p (g p)) p) (fun t ht => ?_)
        (fun _ _ _ _ _ _ h1 h2 h => h2 (h1 h)) ht₀ ht) h0
  obtain ⟨w, hwt, hwd⟩ := hw t ht
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hwd.and (prod_mem_nhds (Ioo_mem_nhds ht.1 ht.2) (Ioo_mem_nhds hy₀.1 hy₀.2)))
  rw [← ball_prod_same, Real.ball_eq_Ioo, Real.ball_eq_Ioo] at hball
  have htδ : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hyδ : y₀ ∈ Ioo (y₀ - δ) (y₀ + δ) := ⟨by linarith, by linarith⟩
  -- along the central line the solution is on the leaf
  have h1 : ∀ t' ∈ Ioo (t - δ) (t + δ), w (t', y₀) = g (t', y₀) :=
    ODE_solution_unique_of_mem_Ioo (v := fun t s => q (t, y₀, s)) (s := fun _ => univ) (K := K)
      (fun t _ => (lipschitzWith_mk hq t y₀).lipschitzOnWith) htδ
      (fun t' ht' => ⟨hasDerivAt_leafSlope_fst (hball (t', y₀) ⟨ht', hyδ⟩).1, trivial⟩)
      (fun t' ht' => ⟨hg t' (hball (t', y₀) ⟨ht', hyδ⟩).2.1 y₀ hy₀, trivial⟩) hwt
  have key : ∀ t₁ ∈ Ioo (t - δ) (t + δ), ∀ t₂ ∈ Ioo (t - δ) (t + δ),
      (∀ᶠ p in 𝓝 (t₁, y₀), HasFDerivAt g (leafSlope q r p (g p)) p) →
        ∀ᶠ p in 𝓝 (t₂, y₀), HasFDerivAt g (leafSlope q r p (g p)) p := fun t₁ ht₁ t₂ ht₂ h => by
    have h2 := eventually_eq_of_hasDerivAt hq hr ht₁ hyδ
      (fun t ht y hy => (hball (t, y) ⟨ht, hy⟩).1)
      (fun t ht y hy => hg t (hball (t, y) ⟨ht, hy⟩).2.1 y (hball (t, y) ⟨ht, hy⟩).2.2)
      (((Continuous.prodMk_right t₁).tendsto y₀).eventually h |>.mono fun y hy =>
        hasDerivAt_leafSlope_snd hy) (h1 t₁ ht₁)
    have h3 : w =ᶠ[𝓝 (t₂, y₀)] g := by
      filter_upwards [prod_mem_nhds (Ioo_mem_nhds ht₂.1 ht₂.2) h2] with p hp
      exact hp.2 p.1 hp.1
    filter_upwards [h3.eventuallyEq_nhds, prod_mem_nhds (Ioo_mem_nhds ht₂.1 ht₂.2)
      (Ioo_mem_nhds hyδ.1 hyδ.2)] with p hp hp'
    exact hp.self_of_nhds ▸ (hball p hp').1.congr_of_eventuallyEq hp.symm
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds htδ.1 htδ.2)] with t' ht'
  exact ⟨key t htδ t' ht', key t' ht' t htδ⟩

/-- The solutions of an equation with a parameter. -/
theorem exists_heights {q : ℝ × ℝ × ℝ → ℝ} {K B : ℝ≥0} (hq : LipschitzWith K q)
    (hB : ∀ p, ‖q p‖ ≤ B) : ∃ (h : ℝ → ℝ → ℝ → ℝ) (L : ℝ≥0),
      (∀ y ∈ Icc (-1 : ℝ) 1, ∀ l ∈ Icc (-1 : ℝ) 1, h 0 y l = l ∧ ∀ t ∈ Icc (-1 : ℝ) 2,
        HasDerivWithinAt (fun t => h t y l) (q (t, y, h t y l)) (Icc (-1) 2) t) ∧
      ∀ t ∈ Icc (-1 : ℝ) 2, LipschitzOnWith L (fun x : ℝ × ℝ => h t x.1 x.2)
        (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
  have hb : closedBall (0 : ℝ × ℝ) ((1 : ℝ≥0) : ℝ) = Icc (-1) 1 ×ˢ Icc (-1) 1 := by
    rw [← Prod.mk_zero_zero, ← closedBall_prod_same, Real.closedBall_eq_Icc]
    norm_num
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 2 := by norm_num
  have hf : IsPicardLindelof (fun t (x : ℝ × ℝ) => ((0 : ℝ), q (t, x.1, x.2)))
      (⟨0, h0⟩ : Icc (-1 : ℝ) 2) 0 (B * 2 + 1) 1 B K := by
    refine ⟨fun t _ => ?_, fun x _ => ?_, fun t _ x _ => ?_, ?_⟩
    · refine (LipschitzWith.of_dist_le_mul fun x y => ?_).lipschitzOnWith
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      refine (hq.dist_le_mul _ _).trans_eq ?_
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    · have := hq.continuous
      fun_prop
    · rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
      exact hB _
    · push_cast
      norm_num
  obtain ⟨α, hα, L, hL⟩ := hf.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  rw [hb] at hα
  have h1 : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ l ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 2,
      (α (y, l) t).1 = y := fun y hy l hl t ht => by
    have h2 := (hα (y, l) ⟨hy, hl⟩).2
    have h3 := (convex_Icc (-1 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => (α (y, l) t).1) (C := 0) (fun t ht => (h2 t ht).fst) (by simp) h0 ht
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h3
    rw [h3, (hα (y, l) ⟨hy, hl⟩).1]
  refine ⟨fun t y l => (α (y, l) t).2, L, fun y hy l hl => ⟨?_, fun t ht => ?_⟩, fun t ht => ?_⟩
  · beta_reduce
    rw [(hα (y, l) ⟨hy, hl⟩).1]
  · have h2 := ((hα (y, l) ⟨hy, hl⟩).2 t ht).snd
    beta_reduce at h2
    rwa [h1 y hy l hl t ht] at h2
  · rw [← hb]
    have := LipschitzWith.prod_snd.comp_lipschitzOnWith (hL t ht)
    rwa [one_mul] at this


/-- Two leaves that are graphs and have a point in common agree near this point. -/
theorem eventuallyEq_of_hasFDerivAt (hq : LipschitzWith K q) (hr : LipschitzWith K r) {p₀ : ℝ × ℝ}
    (hw : ∀ᶠ p in 𝓝 p₀, HasFDerivAt w (leafSlope q r p (w p)) p)
    (hg : ∀ᶠ p in 𝓝 p₀, HasFDerivAt g (leafSlope q r p (g p)) p) (h0 : w p₀ = g p₀) :
    w =ᶠ[𝓝 p₀] g := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hw.and hg)
  rw [← Prod.mk.eta (p := p₀), ← ball_prod_same, Real.ball_eq_Ioo, Real.ball_eq_Ioo] at hball
  have ht : p₀.1 ∈ Ioo (p₀.1 - δ) (p₀.1 + δ) := ⟨by linarith, by linarith⟩
  have hy : p₀.2 ∈ Ioo (p₀.2 - δ) (p₀.2 + δ) := ⟨by linarith, by linarith⟩
  have h1 := eventually_eq_of_hasDerivAt hq hr ht hy (fun t ht y hy => (hball (t, y) ⟨ht, hy⟩).1)
    (fun t ht y hy => hasDerivAt_leafSlope_fst (hball (t, y) ⟨ht, hy⟩).2)
    (eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun y hy =>
      hasDerivAt_leafSlope_snd (hball (p₀.1, y) ⟨ht, hy⟩).2) h0
  filter_upwards [prod_mem_nhds (Ioo_mem_nhds ht.1 ht.2) h1] with p hp
  exact hp.2 p.1 hp.1

/-- **Leaves that are graphs.**  Let an equation `ds = q dt + r dy` with Lipschitz coefficients have
solutions through all points near the first axis, which is a solution, and let the coefficients
vanish near the plane `t = 0`.  Then the strip `0 ≤ t ≤ 1` is filled near the axis by the graphs of
solutions, and these graphs depend on their height at `t = 0` in a bi-Lipschitz way. -/
theorem exists_leafHeights {B : ℝ≥0} (hq : LipschitzWith K q) (hr : LipschitzWith K r)
    (hB : ∀ p, ‖q p‖ ≤ B) {η : ℝ} (hη : 0 < η) (h0 : ∀ t ∈ Ioo (-1 : ℝ) 2, q (t, 0, 0) = 0)
    (hflat : ∀ t ∈ Ioo (-η) η, ∀ y ∈ Ioo (-η) η, ∀ s ∈ Ioo (-η) η,
      q (t, y, s) = 0 ∧ r (t, y, s) = 0)
    (hleaf : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ y ∈ Ioo (-η) η, ∀ s ∈ Ioo (-η) η, ∃ w : ℝ × ℝ → ℝ,
      w (t, y) = s ∧ ContDiffAt ℝ ∞ w (t, y) ∧
        ∀ᶠ p in 𝓝 (t, y), HasFDerivAt w (leafSlope q r p (w p)) p) :
    ∃ ρ > 0, ρ ≤ 1 ∧ ρ ≤ η ∧ ∃ (L : ℝ≥0) (h : ℝ → ℝ → ℝ → ℝ),
      (∀ t ∈ Ioo (-ρ) (1 + ρ), ∀ y ∈ Ioo (-ρ) ρ, ∀ l ∈ Ioo (-ρ) ρ, h t y l ∈ Ioo (-η) η ∧
        ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => h p.1 p.2 l) (t, y) ∧
        HasFDerivAt (fun p : ℝ × ℝ => h p.1 p.2 l) (leafSlope q r (t, y) (h t y l)) (t, y)) ∧
      (∀ t ∈ Ioo (-ρ) (1 + ρ), h t 0 0 = 0) ∧
      (∀ t ∈ Ioo (-ρ) ρ, ∀ y ∈ Ioo (-ρ) ρ, ∀ l ∈ Ioo (-ρ) ρ, h t y l = l) ∧
      LipschitzOnWith L (fun p : ℝ × ℝ × ℝ => h p.1 p.2.1 p.2.2)
        (Ioo (-ρ) (1 + ρ) ×ˢ Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ) ∧
      ∀ t ∈ Ioo (-ρ) (1 + ρ), ∀ y ∈ Ioo (-ρ) ρ, ∀ l ∈ Ioo (-ρ) ρ, ∀ l' ∈ Ioo (-ρ) ρ, l ≤ l' →
        l' - l ≤ L * (h t y l' - h t y l) := by
  obtain ⟨h, L, hh, hL⟩ := exists_heights hq hB
  have hL0 : (0 : ℝ) < L + 1 := by positivity
  set ρ := min (min η 1) (η / (L + 1))
  have hρ : 0 < ρ := lt_min (lt_min hη one_pos) (div_pos hη hL0)
  have hρη : ρ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hρ1 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hρL : L * ρ < η := by
    have h1 : ρ * (L + 1) ≤ η := (le_div_iff₀ hL0).1 (min_le_right _ _)
    linarith
  have hI : ∀ {y}, y ∈ Ioo (-ρ) ρ → y ∈ Icc (-1 : ℝ) 1 := fun {y} hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hη' : ∀ {y}, y ∈ Ioo (-ρ) ρ → y ∈ Ioo (-η) η := fun {y} hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hT : ∀ {t}, t ∈ Ioo (-ρ) (1 + ρ) → t ∈ Ioo (-1 : ℝ) 2 := fun {t} ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hd : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ l ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Ioo (-1 : ℝ) 2,
      HasDerivAt (fun t => h t y l) (q (t, y, h t y l)) t := fun y hy l hl t ht =>
    ((hh y hy l hl).2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hu : ∀ y l : ℝ, y ∈ Icc (-1 : ℝ) 1 → l ∈ Icc (-1 : ℝ) 1 → ∀ a b : ℝ, -1 ≤ a → b ≤ 2 →
      0 ∈ Ioo a b → (∀ t ∈ Ioo a b, q (t, y, l) = 0) → ∀ t ∈ Ioo a b, h t y l = l :=
    fun y l hy hl a b ha hb hab h1 =>
      ODE_solution_unique_of_mem_Ioo (v := fun t s => q (t, y, s)) (s := fun _ => univ) (K := K)
        (g := fun _ => l) (fun t _ => (lipschitzWith_mk hq t y).lipschitzOnWith) hab
        (fun t ht => ⟨hd y hy l hl t ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩, trivial⟩)
        (fun t ht => ⟨by
          rw [h1 t ht]
          exact hasDerivAt_const t l, trivial⟩) (hh y hy l hl).1
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have ha : ∀ t ∈ Ioo (-1 : ℝ) 2, h t 0 0 = 0 :=
    hu 0 0 hz hz (-1) 2 le_rfl le_rfl (by norm_num) h0
  have hm : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ y ∈ Ioo (-ρ) ρ, ∀ l ∈ Ioo (-ρ) ρ, h t y l ∈ Ioo (-η) η :=
    fun t ht y hy l hl => by
      have h1 := (hL t (Ioo_subset_Icc_self ht)).dist_le_mul (y, l) ⟨hI hy, hI hl⟩ (0, 0) ⟨hz, hz⟩
      rw [ha t ht, Prod.dist_eq, dist_zero_right, dist_zero_right, dist_zero_right,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at h1
      exact abs_lt.1 (h1.trans_lt ((mul_le_mul_of_nonneg_left
        (max_le (abs_lt.2 hy).le (abs_lt.2 hl).le) L.2).trans_lt hρL))
  have hs : ∀ t ∈ Ioo (-ρ) ρ, ∀ y ∈ Ioo (-ρ) ρ, ∀ l ∈ Ioo (-ρ) ρ, h t y l = l :=
    fun t ht y hy l hl => hu y l (hI hy) (hI hl) (-ρ) ρ (by linarith) (by linarith)
      ⟨by linarith, hρ⟩ (fun t ht => (hflat t (hη' ht) y (hη' hy) l (hη' hl)).1) t ht
  have hg : ∀ l ∈ Ioo (-ρ) ρ, ∀ y ∈ Ioo (-ρ) ρ, ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ᶠ p in 𝓝 (t, y),
      HasFDerivAt (fun p : ℝ × ℝ => h p.1 p.2 l) (leafSlope q r p (h p.1 p.2 l)) p :=
    fun l hl y hy t ht => by
      refine eventually_hasFDerivAt (g := fun p : ℝ × ℝ => h p.1 p.2 l) hq hr (a := -1) (b := 2)
        (t₀ := 0) (by norm_num) hy (fun t ht => ?_)
        (fun t ht y hy => hd y (hI hy) l (hI hl) t ht) ?_ ht
      · obtain ⟨w, hw, -, hwd⟩ := hleaf t ht y (hη' hy) (h t y l) (hm t ht y hy l hl)
        exact ⟨w, hw, hwd⟩
      · have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, y), p.1 ∈ Ioo (-ρ) ρ ∧ p.2 ∈ Ioo (-ρ) ρ :=
          prod_mem_nhds (Ioo_mem_nhds (by linarith) hρ) (Ioo_mem_nhds hy.1 hy.2)
        filter_upwards [h1.eventually_nhds] with p hp
        have h2 := hp.self_of_nhds
        have h3 : (fun p : ℝ × ℝ => h p.1 p.2 l) =ᶠ[𝓝 p] fun _ => l :=
          hp.mono fun p hp => hs p.1 hp.1 p.2 hp.2 l hl
        have h4 := hflat p.1 (hη' h2.1) p.2 (hη' h2.2) l (hη' hl)
        rw [hs p.1 h2.1 p.2 h2.2 l hl, leafSlope, h4.1, h4.2, zero_smul, zero_smul, add_zero]
        exact (hasFDerivAt_const l p).congr_of_eventuallyEq h3
  refine ⟨ρ, hρ, hρ1, hρη, max (L + B) (Real.toNNReal (Real.exp (2 * (K + 1)))), h,
    fun t ht y hy l hl => ⟨hm t (hT ht) y hy l hl, ?_, (hg l hl y hy t (hT ht)).self_of_nhds⟩,
    fun t ht => ha t (hT ht), hs, ?_, ?_⟩
  · obtain ⟨w, hw, hwc, hwd⟩ := hleaf t (hT ht) y (hη' hy) (h t y l) (hm t (hT ht) y hy l hl)
    exact hwc.congr_of_eventuallyEq (eventuallyEq_of_hasFDerivAt hq hr hwd
      (hg l hl y hy t (hT ht)) hw).symm
  · refine .weaken (LipschitzOnWith.of_dist_le_mul ?_) (le_max_left _ _)
    rintro ⟨t, y, l⟩ ⟨ht, hy, hl⟩ ⟨t', y', l'⟩ ⟨ht', hy', hl'⟩
    have h1 := (hL t (Ioo_subset_Icc_self (hT ht))).dist_le_mul (y, l) ⟨hI hy, hI hl⟩ (y', l')
      ⟨hI hy', hI hl'⟩
    have h2 := (convex_Icc (-1 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
      (hh y' (hI hy') l' (hI hl')).2 (fun _ _ => hB _) (Ioo_subset_Icc_self (hT ht'))
      (Ioo_subset_Icc_self (hT ht))
    rw [← dist_eq_norm, ← dist_eq_norm] at h2
    refine (dist_triangle _ (h t y' l') _).trans ((add_le_add h1 h2).trans ?_)
    rw [NNReal.coe_add, add_mul, Prod.dist_eq (x := (t, y, l))]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) L.2)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) B.2)
  · intro t ht y hy l hl l' hl' hll
    rcases hll.eq_or_lt with rfl | hlt
    · simp
    have h1 : Real.exp (-(2 * (K + 1))) * (l' - l) ≤ h t y l' - h t y l := by
      rcases lt_or_ge t ρ with htρ | htρ
      · rw [hs t ⟨ht.1, htρ⟩ y hy l' hl', hs t ⟨ht.1, htρ⟩ y hy l hl]
        refine mul_le_of_le_one_left (sub_nonneg.2 hll) (Real.exp_le_one_iff.2 ?_)
        have := K.coe_nonneg
        linarith
      · have h2 : ∀ x ∈ Icc 0 t, x ∈ Ioo (-1 : ℝ) 2 := fun x hx =>
          ⟨by linarith [hx.1], hx.2.trans_lt (hT ht).2⟩
        have h3 : ∀ l ∈ Ioo (-ρ) ρ, ContinuousOn (fun t => h t y l) (Icc 0 t) := fun l hl x hx =>
          (hd y (hI hy) l (hI hl) x (h2 x hx)).continuousAt.continuousWithinAt
        have h4 := image_le_of_deriv_right_lt_deriv_boundary' (a := 0) (b := t)
          (f := fun x => (l' - l) * Real.exp (-(K + 1) * x))
          (f' := fun x => (l' - l) * (Real.exp (-(K + 1) * x) * (-(K + 1) * 1)))
          (B := fun x => h x y l' - h x y l)
          (B' := fun x => q (x, y, h x y l') - q (x, y, h x y l)) (by fun_prop)
          (fun x _ => (((hasDerivAt_id x).const_mul _).exp.const_mul _).hasDerivWithinAt)
          (by simp [(hh y (hI hy) l (hI hl)).1, (hh y (hI hy) l' (hI hl')).1])
          ((h3 l' hl').sub (h3 l hl))
          (fun x hx => ((hd y (hI hy) l' (hI hl') x (h2 x (Ico_subset_Icc_self hx))).sub
            (hd y (hI hy) l (hI hl) x (h2 x (Ico_subset_Icc_self hx)))).hasDerivWithinAt)
          (fun x hx he => ?_) ⟨hρ.le.trans htρ, le_rfl⟩
        · refine le_trans ?_ h4
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sub_nonneg.2 hll)
          have := K.coe_nonneg
          nlinarith [(hT ht).2]
        · have h5 := (lipschitzWith_mk hq x y).dist_le_mul (h x y l') (h x y l)
          have h6 : 0 < (l' - l) * Real.exp (-(K + 1) * x) :=
            mul_pos (sub_pos.2 hlt) (Real.exp_pos _)
          beta_reduce at he h5 ⊢
          rw [Real.dist_eq, Real.dist_eq, ← he, abs_of_pos h6] at h5
          have h7 := (abs_le.1 h5).1
          nlinarith
    have h2 : Real.exp (2 * (K + 1)) ≤
        (max (L + B) (Real.toNNReal (Real.exp (2 * (K + 1)))) : ℝ≥0) := by
      rw [NNReal.coe_max, Real.coe_toNNReal _ (Real.exp_pos _).le]
      exact le_max_right _ _
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (le_of_mul_le_mul_left
      ((mul_zero _).trans_le ((sub_nonneg.2 hll).trans h1)) (Real.exp_pos _)))

end FurtherProofs.TautFoliation
