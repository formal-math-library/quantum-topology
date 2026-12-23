/-
Heights below the rank along short loops.
-/
import Canon.Lemmas.Geometry.CATZero.ShortLoopLine
import Canon.Lemmas.Geometry.OrthoschemeCone.Slice

/-!
# Heights along short loops

On the slice the height of the rank vanishes. So a height that is concave along local geodesics,
at most the rank, and equal to it at the top is non-positive there, and vanishes just where all
weighted elements reach the rank. Along a short loop two such zeros less than `π` apart have
zeros between them, as the line through both is a local geodesic; two zeros half a period apart
make all the loop zeros.

## Main results

* `Geometry.OrthoschemeCone.eq_rank_of_height_eq`: the zero set on the slice.
* `Geometry.OrthoschemeCone.forall_height_eq_zero`: two zeros half a period apart spread over
  the loop.
-/

open Set Function Real

namespace Geometry.OrthoschemeCone

variable {P : Type*} [PartialOrder P] [Fintype P] {N : ℕ} {r : P → ℕ} {a b : P} {c : P → ℝ}

/-- The height of the rank is the sum of the coordinates. -/
theorem height_rank_eq_sum_vec (hN : ∀ z, r z ≤ N) (hra : r a = 0)
    (p : OrthoschemeCone N r a b) : height (fun z => (r z : ℝ)) p = ∑ i, vec p i := by
  simp only [height, vec, hra, zero_le, if_true, tail]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fin.card_filter_val_lt,
    min_eq_right (hN z), mul_comm]

section Slice

variable (hN : ∀ z, r z ≤ N) (hra : r a = 0) (hle : ∀ z, a < z → z < b → c z ≤ r z)
  (hb : c b = r b)
include hN hra hle hb

omit [Fintype P] hN hra in
/-- The height is a sum of non-positive terms. -/
theorem weight_mul_nonpos (p : OrthoschemeCone N r a b) (z : P) :
    p.weight z * (c z - r z) ≤ 0 := by
  rcases eq_or_ne z b with rfl | hz
  · simp [hb]
  by_cases hw : p.weight z = 0
  · simp [hw]
  exact mul_nonpos_of_nonneg_of_nonpos (p.nonneg z hz)
    (sub_nonpos.2 (hle z (p.mem z hw).1 (lt_of_le_of_ne (p.mem z hw).2 hz)))

omit hle hb in
/-- On the slice the height differs from that of the rank by nothing. -/
theorem height_eq_sum_of_mem_slice (p : Slice N r a b) :
    height c p.1 = ∑ z, p.1.weight z * (c z - r z) := by
  have h := height_rank_eq_sum_vec hN hra p.1
  rw [p.2, height] at h
  simp only [height, mul_sub, Finset.sum_sub_distrib, h, sub_zero]

/-- On the slice the height is non-positive. -/
theorem height_nonpos (p : Slice N r a b) : height c p.1 ≤ 0 := by
  rw [height_eq_sum_of_mem_slice hN hra]
  exact Finset.sum_nonpos fun z _ => weight_mul_nonpos hle hb p.1 z

/-- **The zero set.** The height vanishes just where the weighted elements reach the rank. -/
theorem eq_rank_of_height_eq (p : Slice N r a b) :
    height c p.1 = 0 ↔ ∀ z, p.1.weight z ≠ 0 → c z = r z := by
  rw [height_eq_sum_of_mem_slice hN hra,
    Finset.sum_eq_zero_iff_of_nonpos fun z _ => weight_mul_nonpos hle hb p.1 z]
  refine forall_congr' fun z => ?_
  simp [mul_eq_zero, sub_eq_zero, or_iff_not_imp_left]

variable {hr : StrictMono r} {θ : ℝ} {ζ : ℝ → Slice N r a b}
  (hζ : (sliceRadial hr hN).IsShortLoop θ ζ) (hG : Metric.HasGeodesics (Slice N r a b))
  (hconc : ∀ (γ : ℝ → OrthoschemeCone N r a b) (v : ℝ),
    Metric.IsLocalGeodesicOn γ v univ → ConcaveOn ℝ univ fun s => height c (γ s))
include hζ hG hconc

/-- Between two zeros less than `π` apart the height vanishes. -/
theorem height_eq_zero_of_mem_Icc {u w t : ℝ} (hπ : w - u < π) (hu : height c (ζ u).1 = 0)
    (hw : height c (ζ w).1 = 0) (ht : t ∈ Icc u w) : height c (ζ t).1 = 0 := by
  set m := (u + w) / 2 with hm
  set D := (w - u) / 2 with hD
  have huw := ht.1.trans ht.2
  have hmem : ∀ x ∈ Icc (-D) D, x ∈ Ioo (-(π / 2)) (π / 2) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  set F := fun s => height c ((sliceRadial hr hN).scale √(1 + (0 + 1 * s) ^ 2)
    (ζ (m + arctan (0 + 1 * s)))).1
  have hF : ∀ x ∈ Icc (-D) D, F (tan x) = √(1 + tan x ^ 2) * height c (ζ (m + x)).1 :=
    fun x hx => by
      simp only [F, zero_add, one_mul, arctan_tan (hmem x hx).1 (hmem x hx).2]
      simp [sliceRadial, scaleWeight, height, Finset.mul_sum, mul_assoc]
  have hzero : ∀ x ∈ ({-D, D} : Set ℝ), F (tan x) = 0 := by
    rintro x (rfl | rfl)
    · rw [hF _ ⟨le_rfl, by linarith⟩, show m + -D = u by rw [hm, hD]; ring, hu, mul_zero]
    · rw [hF _ ⟨by linarith, le_rfl⟩, show m + D = w by rw [hm, hD]; ring, hw, mul_zero]
  have hx : t - m ∈ Icc (-D) D := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmono := strictMonoOn_tan.monotoneOn
  have hseg : tan (t - m) ∈ segment ℝ (tan (-D)) (tan D) := by
    rw [segment_eq_Icc (hmono (hmem _ ⟨le_rfl, by linarith⟩) (hmem _ ⟨by linarith, le_rfl⟩)
      (by linarith))]
    exact ⟨hmono (hmem _ ⟨le_rfl, by linarith⟩) (hmem _ hx) hx.1,
      hmono (hmem _ hx) (hmem _ ⟨by linarith, le_rfl⟩) hx.2⟩
  have hge := (hconc _ |1| (hζ.isLocalGeodesicOn_line hG m 0 1 univ)).ge_on_segment
    (mem_univ _) (mem_univ _) hseg
  change min (F (tan (-D))) (F (tan D)) ≤ F (tan (t - m)) at hge
  rw [hzero _ (.inl rfl), hzero _ (.inr rfl), min_self, hF _ hx, add_sub_cancel] at hge
  refine le_antisymm (height_nonpos hN hra hle hb _) ?_
  exact nonneg_of_mul_nonneg_right hge (by positivity)

/-- **Two zeros half a period apart spread over the loop.** -/
theorem forall_height_eq_zero {u : ℝ} (hu : height c (ζ u).1 = 0)
    (hu' : height c (ζ (u + θ)).1 = 0) (t : ℝ) : height c (ζ t).1 = 0 := by
  have hper : Periodic (fun t => height c (ζ t).1) (2 * θ) := fun t => by
    simp only [hζ.periodic]
  obtain ⟨y, hy, e⟩ := hper.exists_mem_Ico (by linarith [hζ.pos]) t u
  simp only at e
  rw [e]
  rcases le_total y (u + θ) with h | h
  · exact height_eq_zero_of_mem_Icc hN hra hle hb hζ hG hconc (by linarith [hζ.lt_pi]) hu hu'
      ⟨hy.1, h⟩
  · exact height_eq_zero_of_mem_Icc hN hra hle hb hζ hG hconc
      (w := u + 2 * θ) (by linarith [hζ.lt_pi]) hu' (by rwa [hζ.periodic]) ⟨h, hy.2.le⟩

end Slice

end Geometry.OrthoschemeCone
