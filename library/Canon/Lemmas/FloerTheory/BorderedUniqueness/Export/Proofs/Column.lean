/-
Columns over a plane domain stretched over a higher part.
-/
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Stretched columns

Over a plane domain stand columns of height one, and over an open part `P` of it columns of
height two.  Stretching each column near its top by an amount that tends to nothing towards the
complement of `P` carries the columns of height one onto these.

## Main definitions

* `FloerTheory.BorderedUniqueness.columnSlack`, `FloerTheory.BorderedUniqueness.stretch`: the map.

## Main results

* `FloerTheory.BorderedUniqueness.continuousOn_stretch`, `strictMono_stretch`,
  `exists_stretch_eq`, `stretch_lt`: its properties.
-/

open Set Metric

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {X : Type*} [MetricSpace X] {P : Set X}

/-- The depth below the top to which the column over `x` is stretched. -/
def columnSlack (P : Set X) (x : X) : ℝ :=
  min (infDist x Pᶜ) (1 / 2)

theorem continuous_columnSlack : Continuous (columnSlack P) :=
  (continuous_infDist_pt _).min continuous_const

theorem columnSlack_nonneg (x : X) : 0 ≤ columnSlack P x :=
  le_min infDist_nonneg (by norm_num)

theorem columnSlack_le (x : X) : columnSlack P x ≤ 1 / 2 :=
  min_le_right _ _

/-- The slack is positive on the part and only there. -/
theorem columnSlack_pos_iff (hP : IsOpen P) (hne : Pᶜ.Nonempty) {x : X} :
    0 < columnSlack P x ↔ x ∈ P := by
  rw [columnSlack, lt_min_iff, and_iff_left (by norm_num : (0 : ℝ) < 1 / 2)]
  constructor
  · intro h
    by_contra hx
    rw [infDist_zero_of_mem (show x ∈ Pᶜ from hx)] at h
    exact lt_irrefl _ h
  · intro hx
    exact (hP.isClosed_compl.notMem_iff_infDist_pos hne).1 fun h => h hx

/-- The new height of the point at height `μ` over `x`. -/
def stretch (P : Set X) (x : X) (μ : ℝ) : ℝ :=
  μ + max 0 (μ - (1 - columnSlack P x)) / columnSlack P x

/-- The stretch is continuous below the top. -/
theorem continuousOn_stretch :
    ContinuousOn (fun q : X × ℝ => stretch P q.1 q.2) (univ ×ˢ Iio 1) := by
  have hd : Continuous fun q : X × ℝ => columnSlack P q.1 :=
    continuous_columnSlack.comp continuous_fst
  intro q hq
  rcases (columnSlack_nonneg (P := P) q.1).lt_or_eq with h | h
  · refine ContinuousAt.continuousWithinAt ?_
    exact continuousAt_snd.add (((continuous_const.max
      (continuous_snd.sub (continuous_const.sub hd))).continuousAt).div hd.continuousAt h.ne')
  · refine ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_snd ?_ ?_
    · have hev : ∀ᶠ r in nhds q, r.2 < 1 - columnSlack P r.1 := by
        refine continuous_snd.continuousAt.eventually_lt (continuous_const.sub hd).continuousAt ?_
        show q.2 < 1 - columnSlack P q.1
        rw [← h, sub_zero]
        exact hq.2
      refine (hev.filter_mono nhdsWithin_le_nhds).mono fun r hr => ?_
      show stretch P r.1 r.2 = r.2
      rw [stretch, max_eq_left (by linarith : r.2 - (1 - columnSlack P r.1) ≤ 0), zero_div,
        add_zero]
    · show stretch P q.1 q.2 = q.2
      rw [stretch, ← h, div_zero, add_zero]

/-- The stretch keeps the order of a column. -/
theorem strictMono_stretch (x : X) : StrictMono (stretch P x) := fun a b hab => by
  have h : max 0 (a - (1 - columnSlack P x)) ≤ max 0 (b - (1 - columnSlack P x)) :=
    max_le_max le_rfl (by linarith)
  have := div_le_div_of_nonneg_right h (columnSlack_nonneg (P := P) x)
  show a + _ < b + _
  linarith

/-- The stretch starts as the identity. -/
theorem le_stretch (x : X) (μ : ℝ) : μ ≤ stretch P x μ :=
  le_add_of_nonneg_right (div_nonneg (le_max_left _ _) (columnSlack_nonneg x))

/-- Below the top the column stays below twice its height, and below one off the part. -/
theorem stretch_lt (hP : IsOpen P) (hne : Pᶜ.Nonempty) {x : X} {μ : ℝ} (hμ : μ < 1) :
    stretch P x μ < 2 ∧ (x ∉ P → stretch P x μ < 1) := by
  rcases (columnSlack_nonneg (P := P) x).lt_or_eq with h | h
  · refine ⟨?_, fun hx => absurd ((columnSlack_pos_iff hP hne).1 h) hx⟩
    have : max 0 (μ - (1 - columnSlack P x)) < columnSlack P x :=
      max_lt h (by linarith)
    have := (div_lt_one h).2 this
    unfold stretch
    linarith
  · rw [stretch, ← h, div_zero, add_zero]
    exact ⟨by linarith, fun _ => hμ⟩

/-- Every height of the target is taken. -/
theorem exists_stretch_eq (hP : IsOpen P) (hne : Pᶜ.Nonempty) {x : X} {ν : ℝ} (h0 : 0 < ν)
    (h2 : ν < 2) (h1 : x ∉ P → ν < 1) : ∃ μ ∈ Ioo (0 : ℝ) 1, stretch P x μ = ν := by
  by_cases hx : x ∈ P
  · have hd := (columnSlack_pos_iff hP hne).2 hx
    have hc : Continuous (stretch P x) :=
      continuous_id.add ((continuous_const.max (continuous_id.sub continuous_const)).div_const _)
    have e0 : stretch P x 0 = 0 := by
      rw [stretch, max_eq_left (by linarith [columnSlack_le (P := P) x]), zero_div, add_zero]
    have e1 : stretch P x 1 = 2 := by
      rw [stretch, sub_sub_cancel, max_eq_right hd.le, div_self hd.ne']
      norm_num
    obtain ⟨μ, hμ, e⟩ := intermediate_value_Ioo zero_le_one hc.continuousOn
      (show ν ∈ Ioo (stretch P x 0) (stretch P x 1) by rw [e0, e1]; exact ⟨h0, h2⟩)
    exact ⟨μ, hμ, e⟩
  · have h : columnSlack P x = 0 :=
      le_antisymm (not_lt.1 fun h => hx ((columnSlack_pos_iff hP hne).1 h)) (columnSlack_nonneg x)
    exact ⟨ν, ⟨h0, h1 hx⟩, by rw [stretch, h, div_zero, add_zero]⟩

end FloerTheory.BorderedUniqueness

end
