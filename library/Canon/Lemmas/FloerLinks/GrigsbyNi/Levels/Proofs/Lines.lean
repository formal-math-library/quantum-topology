/-
The whole levels of a level map along the lines parallel to the strands and to the axis.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.LevelFunction

/-!
# The levels of a level map along lines

Along a line parallel to a strand or to the axis a level map goes from `-∞` to `∞` without falling
and rises at whole values, so it takes every whole value exactly once, at a point that depends
continuously on the line.

## Main results

* `FloerLinks.GrigsbyNi.LiftedExterior.IsLevelMap.existsUnique_tube`
* `FloerLinks.GrigsbyNi.LiftedExterior.IsLevelMap.existsUnique_wall`
* `FloerLinks.GrigsbyNi.continuousOn_crossing`
-/

noncomputable section

open Set Metric Function Topology Filter Real
open scoped Manifold ContDiff

namespace FloerLinks

namespace GrigsbyNi

/-- A smooth function that does not fall and rises at the value `m` is below `m` before a crossing
and above it after. -/
theorem lt_of_crossing {f : ℝ → ℝ} {m a : ℝ} (hf : Differentiable ℝ f) (h0 : ∀ s, 0 ≤ deriv f s)
    (hpos : ∀ s, f s = m → 0 < deriv f s) (ha : f a = m) :
    (∀ s < a, f s < m) ∧ ∀ s, a < s → m < f s := by
  have hmono := monotone_of_deriv_nonneg hf h0
  have key : ∀ {x y}, x < y → f x = m → f y ≠ m := fun {x y} hxy hx hy => by
    -- the value would be constant between the two crossings
    have he : f =ᶠ[𝓝 ((x + y) / 2)] fun _ => m := by
      filter_upwards [Ioo_mem_nhds (show x < (x + y) / 2 by linarith)
        (show (x + y) / 2 < y by linarith)] with z hz
      exact le_antisymm ((hmono hz.2.le).trans hy.le) (hx.ge.trans (hmono hz.1.le))
    have h1 := hpos _ he.self_of_nhds
    rw [he.deriv_eq, deriv_const] at h1
    exact lt_irrefl _ h1
  exact ⟨fun s hs => lt_of_le_of_ne (ha ▸ hmono hs.le) fun e => key hs e ha,
    fun s hs => lt_of_le_of_ne (ha ▸ hmono hs.le) fun e => key hs ha e.symm⟩

/-- A smooth function within bounded distance of an increasing linear one that does not fall and
rises at the value `m` takes it exactly once. -/
theorem existsUnique_crossing {f : ℝ → ℝ} {m c B : ℝ} (hf : Differentiable ℝ f) (hc : 0 < c)
    (hB : ∀ s, |f s - c * s| ≤ B) (h0 : ∀ s, 0 ≤ deriv f s)
    (hpos : ∀ s, f s = m → 0 < deriv f s) : ∃! s, f s = m := by
  have hlo : f ((m - B) / c) ≤ m := by
    have h1 := (abs_le.1 (hB ((m - B) / c))).2
    rw [mul_div_cancel₀ _ hc.ne'] at h1
    linarith
  have hhi : m ≤ f ((m + B) / c) := by
    have h1 := (abs_le.1 (hB ((m + B) / c))).1
    rw [mul_div_cancel₀ _ hc.ne'] at h1
    linarith
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (hf.continuous.continuousOn (s := uIcc _ _))
    (Icc_subset_uIcc ⟨hlo, hhi⟩)
  refine ⟨s, hs, fun y hy => ?_⟩
  rcases lt_trichotomy y s with h | h | h
  · exact absurd hy ((lt_of_crossing hf h0 hpos hs).1 y h).ne
  · exact h
  · exact absurd hy ((lt_of_crossing hf h0 hpos hs).2 y h).ne'

/-- The crossing of a value depends continuously on the line. -/
theorem continuousOn_crossing {α : Type*} [TopologicalSpace α] {S : Set α} {f : α → ℝ → ℝ}
    {m : ℝ} (hf : ∀ t, ContinuousOn (fun v => f v t) S) {a : α → ℝ}
    (hsign : ∀ v ∈ S, (∀ t < a v, f v t < m) ∧ ∀ t, a v < t → m < f v t) :
    ContinuousOn a S := fun v hv => by
  refine Metric.tendsto_nhds.2 fun e he => ?_
  filter_upwards [(hf (a v - e / 2) v hv).eventually_lt_const
      ((hsign v hv).1 _ (show a v - e / 2 < a v by linarith)),
    (hf (a v + e / 2) v hv).eventually_const_lt
      ((hsign v hv).2 _ (show a v < a v + e / 2 by linarith)), self_mem_nhdsWithin] with u hlo hhi hu
  have h1 : a v - e / 2 ≤ a u := not_lt.1 fun h => ((hsign u hu).2 _ h).not_gt hlo
  have h2 : a u ≤ a v + e / 2 := not_lt.1 fun h => ((hsign u hu).1 _ h).not_gt hhi
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

namespace LiftedExterior

namespace IsLevelMap

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {n : ℕ}
  {X : LiftedExterior N n} {φ ψ : N → ℂ} {k : ℕ} {w : ℝ} {G : ℂ × ℝ → ℝ}
  (hG : X.IsLevelMap φ ψ k w G)
include hG

/-- Whole turns of the level map. -/
theorem add_int (p : ℂ × ℝ) (j : ℤ) : G (p.1, p.2 + j) = G p + 2 * k * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : G (p.1, p.2 + ((j : ℤ) : ℝ) + 1) = G (p.1, p.2 + ((j : ℤ) : ℝ)) + 2 * k :=
      hG.add_one (p.1, p.2 + ((j : ℤ) : ℝ))
    rw [show p.2 + (((j : ℤ) + 1 : ℤ) : ℝ) = p.2 + ((j : ℤ) : ℝ) + 1 by push_cast; ring, h1, ih]
    push_cast; ring
  | pred j ih =>
    have h1 := hG.add_one (p.1, p.2 + ((-(j : ℤ) - 1 : ℤ) : ℝ))
    dsimp only at h1
    rw [show p.2 + ((-(j : ℤ) - 1 : ℤ) : ℝ) + 1 = p.2 + ((-(j : ℤ) : ℤ) : ℝ) by push_cast; ring,
      ih] at h1
    push_cast at h1 ⊢
    linarith

/-- The level map along a line of a tube is smooth. -/
theorem contDiff_tube_line (i : Fin n) (v : ℂ) :
    ContDiff ℝ ∞ fun s => G (X.tube i (s, v)) :=
  hG.contDiff.comp ((X.contDiff_tube i).comp (contDiff_id.prodMk contDiff_const))

/-- The level map along a vertical line is smooth. -/
theorem contDiff_wall_line (z : ℂ) : ContDiff ℝ ∞ fun t => G (z, t) :=
  hG.contDiff.comp (contDiff_const.prodMk contDiff_id)

/-- In the tubes the level map stays near `2 k` times the parameter. -/
theorem exists_bound_tube : ∃ B : ℝ, ∀ i (s : ℝ) (v : ℂ), ‖v‖ ≤ 1 →
    |G (X.tube i (s, v)) - 2 * k * s| ≤ B := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  choose b hb using fun i => hK.exists_bound_of_continuousOn
    ((hG.contDiff.continuous.comp (X.contDiff_tube i).continuous).sub
      (continuous_const (y := (2 * k : ℝ)) |>.mul continuous_fst)).continuousOn
  refine ⟨∑ i, |b i|, fun i s v hv => ?_⟩
  have hj : G (X.tube i (s, v)) - 2 * k * s =
      G (X.tube ((X.next ^ ⌊s⌋) i) (Int.fract s, v)) - 2 * k * Int.fract s := by
    conv_lhs => arg 1; rw [← Int.fract_add_floor s, X.tube_add_int, hG.add_int]
    rw [Int.fract]; ring
  rw [hj]
  exact ((hb _ (Int.fract s, v) ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
    mem_closedBall_zero_iff.2 hv⟩).trans (le_abs_self _)).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (b j)) (Finset.mem_univ _))

/-- Over a bounded set of the plane the level map stays near `2 k` times the height. -/
theorem exists_bound_wall (R : ℝ) : ∃ B : ℝ, ∀ (z : ℂ) (t : ℝ), ‖z‖ ≤ R →
    |G (z, t) - 2 * k * t| ≤ B := by
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℂ) R).prod (isCompact_Icc (a := (0 : ℝ))
    (b := 1))).exists_bound_of_continuousOn (hG.contDiff.continuous.sub
      ((continuous_const (y := (2 * k : ℝ))).mul continuous_snd)).continuousOn
  refine ⟨B, fun z t hz => ?_⟩
  have hj : G (z, t) - 2 * k * t = G (z, Int.fract t) - 2 * k * Int.fract t := by
    have h1 := hG.add_int (z, Int.fract t) ⌊t⌋
    rw [Int.fract_add_floor] at h1
    rw [h1, Int.fract]; ring
  rw [hj]
  exact hB (z, Int.fract t) ⟨mem_closedBall_zero_iff.2 hz, Int.fract_nonneg t,
    (Int.fract_lt_one t).le⟩

/-- Each line of a tube meets each whole level exactly once. -/
theorem existsUnique_tube (hk : 0 < k) (i : Fin n) {v : ℂ} (hv : ‖v‖ ≤ 1) (m : ℤ) :
    ∃! s, G (X.tube i (s, v)) = m := by
  obtain ⟨B, hB⟩ := hG.exists_bound_tube
  exact existsUnique_crossing ((hG.contDiff_tube_line i v).differentiable (by simp))
    (show (0 : ℝ) < 2 * k by positivity) (fun s => hB i s v hv)
    (fun s => hG.tube_nonneg i s v hv) fun s hs => hG.tube_pos i s v m hv hs

/-- Before its crossing a line of a tube is below the level and after it above. -/
theorem tube_lt (i : Fin n) {v : ℂ} (hv : ‖v‖ ≤ 1) {m : ℤ} {a : ℝ}
    (ha : G (X.tube i (a, v)) = m) :
    (∀ s < a, G (X.tube i (s, v)) < m) ∧ ∀ s, a < s → (m : ℝ) < G (X.tube i (s, v)) :=
  lt_of_crossing ((hG.contDiff_tube_line i v).differentiable (by simp))
    (fun s => hG.tube_nonneg i s v hv) (fun s hs => hG.tube_pos i s v m hv hs) ha

/-- Each vertical line on or beyond the wall meets each whole level exactly once. -/
theorem existsUnique_wall (hk : 0 < k) {z : ℂ} (hz : X.radius ≤ ‖z‖) (m : ℤ) :
    ∃! t, G (z, t) = m := by
  obtain ⟨B, hB⟩ := hG.exists_bound_wall ‖z‖
  exact existsUnique_crossing ((hG.contDiff_wall_line z).differentiable (by simp))
    (show (0 : ℝ) < 2 * k by positivity) (fun t => hB z t le_rfl)
    (fun t => hG.wall_nonneg z t hz) fun t ht => hG.wall_pos z t m hz ht

/-- Before its crossing a vertical line is below the level and after it above. -/
theorem wall_lt {z : ℂ} (hz : X.radius ≤ ‖z‖) {m : ℤ} {a : ℝ} (ha : G (z, a) = m) :
    (∀ t < a, G (z, t) < m) ∧ ∀ t, a < t → (m : ℝ) < G (z, t) :=
  lt_of_crossing ((hG.contDiff_wall_line z).differentiable (by simp))
    (fun t => hG.wall_nonneg z t hz) (fun t ht => hG.wall_pos z t m hz ht) ha

/-- A whole level meets the lines of a tube over a set of points of the disc in the image of a
continuous map. -/
theorem exists_crossing_tube (hk : 0 < k) (i : Fin n) (m : ℤ) :
    ∃ a : ℂ → ℝ, ContinuousOn a (closedBall 0 1) ∧
      ∀ v ∈ closedBall (0 : ℂ) 1, ∀ s, G (X.tube i (s, v)) = m ↔ s = a v := by
  choose a ha using fun v : ℂ => show ∃ a, ‖v‖ ≤ 1 → G (X.tube i (a, v)) = m from
    if h : ‖v‖ ≤ 1 then (hG.existsUnique_tube hk i h m).exists.imp fun _ h' _ => h'
    else ⟨0, fun h' => absurd h' h⟩
  refine ⟨a, continuousOn_crossing (f := fun v s => G (X.tube i (s, v))) (fun s =>
    (hG.contDiff.continuous.comp ((X.contDiff_tube i).continuous.comp
      (continuous_const.prodMk continuous_id))).continuousOn)
    fun v hv => hG.tube_lt i (mem_closedBall_zero_iff.1 hv) (ha v (mem_closedBall_zero_iff.1 hv)),
    fun v hv s => ?_⟩
  rw [mem_closedBall_zero_iff] at hv
  exact ⟨fun h => (hG.existsUnique_tube hk i hv m).unique h (ha v hv), fun h => h ▸ ha v hv⟩

/-- A whole level meets the vertical lines on and beyond the wall in the image of a continuous
map. -/
theorem exists_crossing_wall (hk : 0 < k) (m : ℤ) :
    ∃ a : ℂ → ℝ, ContinuousOn a {z | X.radius ≤ ‖z‖} ∧
      ∀ z : ℂ, X.radius ≤ ‖z‖ → ∀ t, G (z, t) = m ↔ t = a z := by
  choose a ha using fun z : ℂ => show ∃ a, X.radius ≤ ‖z‖ → G (z, a) = m from
    if h : X.radius ≤ ‖z‖ then (hG.existsUnique_wall hk h m).exists.imp fun _ h' _ => h'
    else ⟨0, fun h' => absurd h' h⟩
  refine ⟨a, continuousOn_crossing (f := fun z t => G (z, t)) (fun t =>
    (hG.contDiff.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn)
    fun z hz => hG.wall_lt hz (ha z hz), fun z hz t => ?_⟩
  exact ⟨fun h => (hG.existsUnique_wall hk hz m).unique h (ha z hz), fun h => h ▸ ha z hz⟩

end IsLevelMap

end LiftedExterior

end GrigsbyNi

end FloerLinks

end
