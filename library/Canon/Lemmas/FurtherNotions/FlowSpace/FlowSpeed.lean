/-
The speed of a cocompact flow with two ends.
-/
import Canon.Lemmas.FurtherNotions.Anosov.CodedFlow
import Canon.Lemmas.FurtherNotions.FlowSpace.Boundary
import Canon.Lemmas.FurtherNotions.FlowSpace.UniformLines

/-!
# The speed of a flow

A hyperbolic group acts cocompactly on a space with a flow.  The elements whose translates of a
compact set are met by an orbit at integral times form a sequence.  If each of these sequences has
two ends, they are quasi-geodesics with uniform constants: the time that an orbit takes from one
translate to another one and the distance of the two elements bound each other linearly.

## Main definitions

* `FurtherNotions.FlowSpace.codings F`: the sequences of elements that follow the orbits.

## Main results

* `FurtherNotions.FlowSpace.isLineFamily_codings`
* `FurtherNotions.FlowSpace.exists_dist_le_time`
* `FurtherNotions.FlowSpace.exists_time_le_dist`
-/

open Filter Metric.FourPoint FurtherNotions.Anosov Topology

namespace FurtherNotions.FlowSpace

variable {G X : Type*} [Group G] [TopologicalSpace X] (F : CocompactFlow G X)

/-- The sequences of elements whose translates of the core an orbit meets at integral times. -/
def codings : Set (ℤ → G) :=
  {c | ∃ x, ∀ k : ℤ, F.flow k x ∈ F.tile (c k)}

variable {F}

theorem exists_mem_codings (x : X) : ∃ c ∈ codings F, ∀ k : ℤ, F.flow k x ∈ F.tile (c k) := by
  choose c hc using fun k : ℤ => F.exists_mem_tile (F.flow k x)
  exact ⟨c, ⟨x, hc⟩, hc⟩

theorem mul_mem_codings {c : ℤ → G} (hc : c ∈ codings F) (g : G) :
    (fun k => g * c k) ∈ codings F := by
  obtain ⟨x, hx⟩ := hc
  exact ⟨F.hol g x, fun k => by rw [F.flow_hol, F.hol_mem_tile]; exact hx k⟩

variable [PseudoMetricSpace G] {δ : ℝ}

/-- The distance of two elements is bounded in the time between them. -/
theorem exists_dist_le (hG : IsHyperbolicMetric G δ) (T : ℝ) : ∃ L, 0 ≤ L ∧ ∀ x s t, s ≤ t →
    t ≤ s + T → ∀ g h, F.flow s x ∈ F.tile g → F.flow t x ∈ F.tile h → dist g h ≤ L := by
  obtain ⟨L, hL⟩ := ((F.finite_setOf_flow_mem T).image fun g => dist 1 g).bddAbove
  refine ⟨max L 0, le_max_right _ _, fun x s t hst hts g h hg hh => le_max_of_le_left ?_⟩
  have h1 : dist g h = dist 1 (g⁻¹ * h) := by rw [← hG.dist_mul g⁻¹, inv_mul_cancel]
  rw [h1]
  refine hL ⟨_, ⟨(F.hol g).symm (F.flow s x), hg, t - s, ⟨by linarith, by linarith⟩, ?_⟩, rfl⟩
  rw [← F.symm_flow, F.symm_mem_tile, ← F.flow.map_add, sub_add_cancel]
  exact hh

/-- **The distance of two elements is bounded in the time between them.** -/
theorem exists_dist_le_time (hG : IsHyperbolicMetric G δ) : ∃ a, 0 ≤ a ∧ ∀ x t, 0 ≤ t →
    ∀ g h, x ∈ F.tile g → F.flow t x ∈ F.tile h → dist g h ≤ a * (t + 1) := by
  obtain ⟨L, hL0, hL⟩ := exists_dist_le (F := F) hG 1
  refine ⟨L, hL0, fun x t ht g h hg hh => ?_⟩
  have key : ∀ (n : ℕ) (x : X) (t : ℝ), 0 ≤ t → t ≤ n + 1 → ∀ g, x ∈ F.tile g →
      F.flow t x ∈ F.tile h → dist g h ≤ L * (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro x t ht htn g hg hh
      rw [Nat.cast_zero, zero_add] at htn ⊢
      rw [mul_one]
      exact hL x 0 t ht (by linarith) g h (by simpa using hg) hh
    | succ n ih =>
      intro x t ht htn g hg hh
      rcases le_total t 1 with h1 | h1
      · refine (hL x 0 t ht (by linarith) g h (by simpa using hg) hh).trans ?_
        refine le_mul_of_one_le_right hL0 ?_
        push_cast
        linarith [n.cast_nonneg (α := ℝ)]
      · obtain ⟨k, hk⟩ := F.exists_mem_tile (F.flow 1 x)
        have h2 := hL x 0 1 zero_le_one (by simp) g k (by simpa using hg) hk
        have h3 := ih (F.flow 1 x) (t - 1) (by linarith) (by push_cast at htn; linarith) k hk
          (by rwa [← F.flow.map_add, sub_add_cancel])
        push_cast
        linarith [dist_triangle g k h]
  refine (key ⌊t⌋₊ x t ht (Nat.lt_floor_add_one t).le g hg hh).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith [Nat.floor_le ht]) hL0

/-- **The codings of a flow are a family of lines** if each of them has two ends. -/
theorem isLineFamily_codings [T2Space X] (hG : IsHyperbolicMetric G δ)
    (hM : ∀ c ∈ codings F, ∃ M, ∀ i k, i ≤ 0 → 0 ≤ k → product (c 0) (c i) (c k) ≤ M)
    (hR : ∀ c ∈ codings F, ∀ R, ∃ T, ∀ k : ℤ, T ≤ |k| → R ≤ dist (c 0) (c k)) :
    ∃ L, IsLineFamily (codings F) L := by
  obtain ⟨L, hL0, hL⟩ := exists_dist_le (F := F) hG 1
  have hstep : ∀ c ∈ codings F, ∀ k, dist (c k) (c (k + 1)) ≤ L := fun c ⟨x, hx⟩ k =>
    hL x k (k + 1 : ℤ) (by simp) (by simp) _ _ (hx k) (hx (k + 1))
  refine ⟨L, ⟨?_, hstep, ?_, hM, hR⟩⟩
  · rintro c ⟨x, hx⟩ j
    refine ⟨F.flow j x, fun k => ?_⟩
    rw [← F.flow.map_add, add_comm, ← Int.cast_add]
    exact hx (j + k)
  · intro c hc
    -- move the starts to `1`
    let c₁ (n : ℕ) (k : ℤ) : G := (c n 0)⁻¹ * c n k
    have hc₁ : ∀ n, c₁ n ∈ codings F := fun n => mul_mem_codings (hc n) _
    choose x hx using hc₁
    have h1 : ∀ n, c₁ n 0 = 1 := fun n => inv_mul_cancel _
    -- take limits along an ultrafilter
    let U := hyperfilter ℕ
    have h2 : ∀ k, ∃ g, ∀ᶠ n in U, c₁ n k = g := fun k => by
      obtain ⟨D, -, hD⟩ := exists_dist_le (F := F) hG |(k : ℝ)|
      have h3 : ∀ n, c₁ n k ∈ {g : G | dist 1 g ≤ D} := fun n => by
        show dist 1 (c₁ n k) ≤ D
        rw [← h1 n]
        rcases le_total 0 k with hk | hk
        · exact hD (x n) (0 : ℤ) k (by exact_mod_cast hk) (by simpa using le_abs_self _) _ _
            (hx n 0) (hx n k)
        · rw [dist_comm]
          refine hD (x n) k (0 : ℤ) (by exact_mod_cast hk) ?_ _ _ (hx n k) (hx n 0)
          have := neg_le_abs (k : ℝ)
          push_cast
          linarith
      obtain ⟨g, -, hg⟩ := (Ultrafilter.finite_biUnion_mem_iff (f := U)
        (s := fun g => {n | c₁ n k = g}) (hG.finite D)).1 (by
          refine univ_mem' fun n => Set.mem_biUnion (h3 n) rfl)
      exact ⟨g, hg⟩
    choose c' hc' using h2
    have h3 : ∀ n, x n ∈ F.core := fun n => by
      have h4 := hx n 0
      rwa [h1, F.mem_tile_one, Int.cast_zero, F.flow.map_zero_apply] at h4
    obtain ⟨y, -, hy⟩ := F.isCompact_core.ultrafilter_le_nhds (U.map x)
      (le_principal_iff.2 (Ultrafilter.mem_map.2 (univ_mem' h3)))
    refine ⟨c', ⟨y, fun k => ?_⟩, fun N => ?_⟩
    · have h4 : IsClosed (F.tile (c' k)) :=
        F.isCompact_core.isClosed.preimage (F.hol _).symm.continuous
      refine h4.mem_of_tendsto (((F.flow.continuous_toFun k).tendsto y).comp hy) ?_
      filter_upwards [hc' k] with n hn
      rw [← hn]
      exact hx n k
    · have h4 : ∀ᶠ n in (U : Filter ℕ), ∀ i ∈ Set.Icc (-N) N, c₁ n i = c' i :=
        (Set.finite_Icc _ _).eventually_all.2 fun i _ => hc' i
      refine (h4.frequently.filter_mono Nat.hyperfilter_le_atTop).mono fun n hn i j hi hj => ?_
      rw [← hn i (abs_le.1 hi), ← hn j (abs_le.1 hj), hG.dist_mul]

/-- **The time between two elements is bounded in their distance**, if the orbits have two ends. -/
theorem exists_time_le_dist [T2Space X] (hG : IsHyperbolicMetric G δ)
    (hM : ∀ c ∈ codings F, ∃ M, ∀ i k, i ≤ 0 → 0 ≤ k → product (c 0) (c i) (c k) ≤ M)
    (hR : ∀ c ∈ codings F, ∀ R, ∃ T, ∀ k : ℤ, T ≤ |k| → R ≤ dist (c 0) (c k)) :
    ∃ a, 0 ≤ a ∧ ∀ x t, 0 ≤ t → ∀ g h, x ∈ F.tile g → F.flow t x ∈ F.tile h →
      t ≤ a * (dist g h + 1) := by
  obtain ⟨L, hL⟩ := isLineFamily_codings hG hM hR
  obtain ⟨a, ha0, ha⟩ := hL.exists_abs_sub_le hG.fourPoint
  obtain ⟨D, hD0, hD⟩ := exists_dist_le (F := F) hG 1
  refine ⟨a * (2 * D + 1) + 1, by positivity, fun x t ht g h hg hh => ?_⟩
  obtain ⟨c, hc, hcx⟩ := exists_mem_codings (F := F) x
  have h1 := ha c hc (⌊t⌋₊ : ℤ) 0
  have h2 := hD x ⌊t⌋₊ t (Nat.floor_le ht) (Nat.lt_floor_add_one t).le _ _ (hcx ⌊t⌋₊) hh
  have h3 := hD x 0 0 le_rfl (by simp) _ _ (by simpa using hcx 0) (by simpa using hg)
  have h4 := Nat.lt_floor_add_one t
  have h5 : dist (c ⌊t⌋₊) (c 0) ≤ dist g h + 2 * D := by
    have h6 := dist_triangle4 (c ⌊t⌋₊) h g (c 0)
    rw [dist_comm h g, dist_comm g (c 0)] at h6
    linarith
  push_cast at h1
  rw [sub_zero, Nat.abs_cast] at h1
  have h7 : 0 ≤ dist g h := dist_nonneg
  nlinarith [mul_le_mul_of_nonneg_left h5 ha0, mul_nonneg ha0 hD0,
    mul_nonneg (mul_nonneg ha0 hD0) h7]

end FurtherNotions.FlowSpace
