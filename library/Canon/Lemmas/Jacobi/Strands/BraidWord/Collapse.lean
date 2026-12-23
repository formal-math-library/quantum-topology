/-
Motions beside a cluster of lines that is collapsed.
-/
import Canon.Lemmas.Jacobi.Strands.Collision.Limits
import Canon.Lemmas.Jacobi.Strands.Sweep.Triangle

/-!
# Beside a collapsed cluster

The first lines form a cluster at the origin that stands still while the others move.  Collapsing
the cluster commutes with the motion: the segment of the collapsed feet, then the opening of the
cluster, is the opening, then the segment.

## Main definitions

* `Jacobi.Strands.collapse`: feet with the first lines scaled.

## Main results

* `Jacobi.Strands.segment_mul_segment_collapse`

This file contains lemmas and auxiliary definitions only.
-/

open Filter Set Function
open scoped Topology

noncomputable section

namespace Jacobi.Strands

variable {n : ℕ} {m : ℕ}

/-- The feet with the first `m` lines scaled by `d`. -/
def collapse (m : ℕ) (d : ℝ) (V : Feet n) : Feet n :=
  fun x => if x.val < m then d • V x else V x

/-- No scaling. -/
@[simp] theorem collapse_one (V : Feet n) : collapse m 1 V = V := by
  funext x; simp [collapse]

/-- The scaled feet move affinely with the factor. -/
theorem collapse_eq_add (d : ℝ) (V : Feet n) :
    collapse m d V = collapse m 0 V + d • (V - collapse m 0 V) := by
  funext x
  by_cases h : x.val < m <;> simp [collapse, h]

/-- **The motion beside a cluster commutes with its collapse.** -/
theorem segment_mul_segment_collapse {V W : Feet n} (hVW : ∀ x, x.val < m → V x = W x)
    (hinj : ∀ d s : ℝ, 0 < d → d ≤ 1 → 0 ≤ s → s ≤ 1 →
      Injective (collapse m d ((1 - s) • V + s • W)))
    (hsep : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ x y, collapse m 0 ((1 - s) • V + s • W) x =
      collapse m 0 ((1 - s) • V + s • W) y → x = y ∨ (x.val < m ∧ y.val < m)) :
    segment (collapse m 0 V) V * segment V W =
      segment (collapse m 0 V) (collapse m 0 W) * segment (collapse m 0 W) W := by
  set r : Feet n := V - collapse m 0 V with hr
  have hv : ∀ x, x.val < m → (W - V) x = 0 := fun x hx => by simp [hVW x hx]
  have hK : ∀ d, collapse m d W - collapse m d V = W - V := fun d => by
    funext x
    by_cases h : x.val < m <;> simp [collapse, h, hVW x]
  have e1 : collapse m 0 W - collapse m 0 V = W - V := hK 0
  have key : ∀ c ∈ Ioo (0 : ℝ) 1, segment (collapse m 0 V) V * segment V W =
      holonomy (collapse m 0 V) r 0 c * holonomy (collapse m 0 V + c • r) (W - V) 0 1 *
        holonomy (collapse m 0 W) (W - collapse m 0 W) c 1 := by
    intro c hc
    have h1 : segment (collapse m 0 V) (collapse m c V) = holonomy (collapse m 0 V) r 0 c := by
      have e := segment_part (collapse m 0 V) r hc.1
      rwa [zero_smul, add_zero, ← collapse_eq_add] at e
    have h2 : segment (collapse m c W) W =
        holonomy (collapse m 0 W) (W - collapse m 0 W) c 1 := by
      have e := segment_part (collapse m 0 W) (W - collapse m 0 W) hc.2
      rwa [← collapse_eq_add, ← collapse_eq_add, collapse_one] at e
    have h3 : segment (collapse m c V) (collapse m c W) =
        holonomy (collapse m 0 V + c • r) (W - V) 0 1 := by
      rw [segment, hK, collapse_eq_add]
    have ha : segment (collapse m 0 V) V =
        segment (collapse m 0 V) (collapse m c V) * segment (collapse m c V) V := by
      rw [collapse_eq_add c V, segment_mul_segment _ _ hc.1 hc.2]
    have t1 : segment (collapse m c V) V * segment V W = segment (collapse m c V) W := by
      refine segment_mul_segment_of_triangle fun a b hA hB hab => ?_
      have e : collapse m c V + a • (V - collapse m c V) + b • (W - collapse m c V) =
          collapse m (c * (1 - a - b) + a + b) ((1 - b) • V + b • W) := by
        funext x j
        by_cases h : x.val < m
        · simp [collapse, h, hVW x h]; ring
        · simp [collapse, h]; ring
      rw [e]
      exact hinj _ b (by nlinarith [hc.1, hc.2]) (by nlinarith [hc.1, hc.2]) hB (by linarith)
    have t2 : segment (collapse m c V) (collapse m c W) * segment (collapse m c W) W =
        segment (collapse m c V) W := by
      refine segment_mul_segment_of_triangle fun a b hA hB hab => ?_
      have e : collapse m c V + a • (collapse m c W - collapse m c V) +
          b • (W - collapse m c V) =
          collapse m (c * (1 - b) + b) ((1 - (a + b)) • V + (a + b) • W) := by
        funext x j
        by_cases h : x.val < m
        · simp [collapse, h, hVW x h]; ring
        · simp [collapse, h]; ring
      rw [e]
      exact hinj _ (a + b) (by nlinarith [hc.1, hc.2]) (by nlinarith [hc.1, hc.2]) (by linarith) hab
    rw [ha, mul_assoc, t1, ← t2, h1, h2, h3, mul_assoc]
  have hsep' : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → Separated (collapse m 0 V) (W - V) s := by
    intro s hs hs' x y h
    have e : ∀ z, collapse m 0 V z + s • (W - V) z = collapse m 0 ((1 - s) • V + s • W) z := by
      intro z
      funext j
      by_cases hz : z.val < m
      · simp [collapse, hz, hVW z hz]
      · simp [collapse, hz]; ring
    rw [e, e] at h
    rcases hsep s hs hs' x y h with rfl | ⟨hx, hy⟩
    · rfl
    · rw [hv x hx, hv y hy]
  have htight := termTendsto_tight (collapse m 0 V) r (W - V) (A := fun _ => (0 : ℝ))
    (B := fun _ => (1 : ℝ)) zero_lt_one (fun s hs => hsep' s hs.1.le hs.2.le) tendsto_const_nhds
    tendsto_const_nhds (Or.inl (hsep' 0 le_rfl zero_le_one))
    (Or.inl (hsep' 1 zero_le_one le_rfl))
  have hid : Tendsto (fun c : ℝ => c) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim := (((termTendsto_holonomy_ends (collapse m 0 V) r (A := fun _ => (0 : ℝ))
    tendsto_const_nhds hid).mul htight).mul
      (termTendsto_holonomy_ends (collapse m 0 W) (W - collapse m 0 W) (B := fun _ => (1 : ℝ))
        hid tendsto_const_nhds)).congr'
    (eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun c hc => (key c hc).symm)
  rw [holonomy_self, one_mul, ← e1] at hlim
  exact (termTendsto_const _).unique hlim

end Jacobi.Strands

end
