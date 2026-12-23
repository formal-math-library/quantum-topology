/-
The link in the tube that runs in front of the last standing 1-handle.
-/
import Canon.Lemmas.FurtherNotions.KirbySlideOff.Aside
import Canon.Lemmas.FurtherNotions.KirbySlideOff.FrontTube
import Canon.Lemmas.FurtherNotions.KirbySlideOff.TubeLegs

/-!
# The link in the tube in front of the last 1-handle

After the slide the strands on the right foot of the last standing 1-handle but one run in front of
the last 1-handle.  They are the part of the link in a tube.

## Main results

* `FurtherNotions.KirbySlideOff.point_mem_front_iff`: the link in the tube.
* `FurtherNotions.KirbySlideOff.notMem_of_point_eq_front`: the tube misses the rest of the link.
-/

open Set Function Manifold Metric Skein TangleB
open scoped Manifold ContDiff
open FurtherNotions.RelativeHandlebody

noncomputable section

namespace FurtherNotions.KirbySlideOff

variable {s t M n m v : ℕ} {h ε w : ℝ} {f : ℝ → ℝ}

/-- Where the way in front of the last standing 1-handle leads. -/
theorem frontPoint_mem (hf : IsSqueeze v n m f w) {q : (ℝ × ℝ) × ℝ} (hx : q.1 ∈ crossSection w) :
    2 * v - 1 < frontPoint f v q 0 ∧ (frontPoint f v q 0 < 2 * v ∨ 5 / 2 < q.2 ∧
      (frontPoint f v q 1 < -1 / 3 ∨ 4 * v + 2 - f (2 * v + 1 / 2 + w) < frontPoint f v q 0)) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hx.1
  have hw := hf.width_lt
  have h3 := hf.isIncrDiffeo.strictMono
    (show 2 * (v : ℝ) + 1 / 2 - q.1.1 < 2 * v + 1 / 2 + w by linarith)
  have h4 := hf.apply_lt
  have e0 : frontPoint f v q 0 = 2 * v - 1 / 2 + q.1.1 + Curve.smoothStep (q.2 - 1 / 2 - 2) *
    (4 * v + 2 - f (2 * v + 1 / 2 - q.1.1) - (2 * v - 1 / 2 + q.1.1)) := rfl
  have e1 : frontPoint f v q 1 = q.1.2 + -(2 / 3) *
    (Curve.smoothStep (q.2 - 1 / 2 - 1) - Curve.smoothStep (q.2 - 1 / 2 - 3)) := rfl
  constructor
  · have h5 := mul_nonneg (Curve.smoothStep_nonneg (q.2 - 1 / 2 - 2)) (show 0 ≤
      4 * v + 2 - f (2 * v + 1 / 2 - q.1.1) - (2 * v - 1 / 2 + q.1.1) by linarith)
    linarith
  · rcases le_or_gt (q.2 - 1 / 2) (7 / 3) with h5 | h5
    · rw [e0, Curve.smoothStep_of_le (by linarith), zero_mul]
      exact Or.inl (by linarith)
    refine Or.inr ⟨by linarith, ?_⟩
    rcases le_or_gt (8 / 3) (q.2 - 1 / 2) with h6 | h6
    · rw [e0, Curve.smoothStep_of_ge (by linarith), one_mul, add_sub_cancel]
      exact Or.inr (by linarith)
    · rw [e1, Curve.smoothStep_of_ge (by linarith), Curve.smoothStep_of_le (by linarith)]
      exact Or.inl (by linarith [(abs_lt.1 hx.2).2])

/-- The beginning of the way in front of the last standing 1-handle. -/
theorem frontPoint_of_le (f : ℝ → ℝ) (v : ℕ) {q : (ℝ × ℝ) × ℝ} (hq : q.2 ≤ 1 / 2) :
    frontPoint f v q = !₂[2 * v - 1 / 2 + q.1.1, q.1.2, q.2 + 1 / 2] := by
  rw [frontPoint, frontStrand, Curve.smoothStep_of_le (by linarith),
    Curve.smoothStep_of_le (by linarith), Curve.smoothStep_of_le (by linarith), zero_mul, sub_zero,
    mul_zero, add_zero, add_zero]

/-- The points of the way in front of the last standing 1-handle have only one place in space. -/
theorem frontPoint_eq_of_point_eq (hv : v = s + M + 1) (hh : 2 < h) (h8 : 8 ≤ h)
    (hf : IsSqueeze v n m f w) {x₀ : (slidBase s M t hh).region.Front} {p : Space}
    (hp : p ∈ (slidBase s M t hh).region.outside) {q : (ℝ × ℝ) × ℝ}
    (hq : q ∈ crossSection w ×ˢ Ioo (-3 / 8 : ℝ) (13 / 2))
    (e : Region.point _ x₀ (frontPoint f v q) = Region.point _ x₀ p) : frontPoint f v q = p := by
  obtain ⟨h1, h2⟩ := frontPoint_mem hf hq.1
  have h3 : frontPoint f v q 2 = q.2 + 1 / 2 := rfl
  subst hv
  obtain ⟨h4, h5⟩ := free_of_erase_of_lt (t := t) hh h8 _ h1 (by linarith [hq.2.1])
    (by linarith [hq.2.2]) (h2.imp_right fun h => by linarith [h.1])
  exact ((point_eq_point_iff_of_free hp h4 h5).1 e.symm).symm

/-- **The link in the tube in front of the last standing 1-handle.** -/
theorem point_mem_front_iff (hv : v = s + M + 1) (hh : 2 < h) (h8 : 8 ≤ h)
    (hf : IsSqueeze v n m f w) (hε : ε ≤ 1 / 4) {x₀ : (slidBase s M t hh).region.Front}
    {p : Space} (hp : p ∈ (slidBase s M t hh).region.outside) :
    Region.point _ x₀ p ∈ (fun q => Region.point _ x₀ (frontPoint f v q)) '' tubeLegs n ε (13 / 2) ↔
      p ∈ footLegs v n ε ∪ frontStrips v n m ε := by
  constructor
  · rintro ⟨q, hq, e1⟩
    have hq' := tubeLegs_subset hf.lt_width hε hq
    obtain ⟨h1, h2, j, hj, h3⟩ := hq
    have e2 : frontPoint f v q 2 = q.2 + 1 / 2 := rfl
    obtain rfl := frontPoint_eq_of_point_eq hv hh h8 hf hp hq' e1
    rcases le_or_gt q.2 (1 / 2) with h5 | h5
    · rw [frontPoint_of_le f v h5]
      refine Or.inl ⟨?_, ?_, ?_, j, hj, ?_⟩
      · show 1 / 2 < q.2 + 1 / 2
        linarith [h1.1]
      · show q.2 + 1 / 2 ≤ 1
        linarith
      · show |q.1.2| ≤ ε * spread (q.2 + 1 / 2 - 1 / 2)
        rwa [add_sub_cancel_right]
      · show 2 * (v : ℝ) - 1 / 2 + q.1.1 =
          2 * v - 1 / 2 + offset n j * spread (q.2 + 1 / 2 - 1 / 2)
        rw [add_sub_cancel_right, h3]
    · rw [spread_of_ge (by linarith), mul_one] at h2 h3
      have h6 : frontPoint f v q 2 - 1 = q.2 - 1 / 2 := by
        rw [e2]
        ring
      refine Or.inr ⟨⟨by linarith, by linarith [h1.2]⟩, j, hj, ?_, ?_⟩
      · rw [h6, ← hf.sub_apply_sub_offset hj, ← h3]
        rfl
      · rw [h6, ← hf.sub_apply_sub_offset hj, ← h3]
        refine (congrArg abs ?_).trans_le h2
        exact add_sub_cancel_right _ _
  · rintro (⟨h1, h2, h3, j, hj, h4⟩ | ⟨h1, j, hj, h2, h3⟩)
    · refine ⟨((p 0 - (2 * v - 1 / 2), p 1), p 2 - 1 / 2),
        ⟨⟨by linarith, by linarith⟩, h3, j, hj, by rw [h4]; ring⟩, ?_⟩
      simp only
      rw [frontPoint_of_le f v (by simp only; linarith)]
      congr 1
      ext i
      fin_cases i <;> simp
    · have h6 : spread (p 2 - 1 / 2) = 1 := spread_of_ge (by linarith [h1.1])
      refine ⟨((offset n j, p 1 - (frontStrand (2 * v - 1 / 2 + offset n j)
        (2 * v + 3 / 2 + offset (n + m) (m + j)) (p 2 - 1)).2), p 2 - 1 / 2),
        ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by rwa [h6, mul_one], j, hj, by
          rw [h6, mul_one]⟩, ?_⟩
      simp only
      congr 1
      have h7 : p 2 - 1 / 2 - 1 / 2 = p 2 - 1 := by ring
      ext i
      fin_cases i
      · show (frontStrand (2 * v - 1 / 2 + offset n j) (4 * v + 2 - f (2 * v + 1 / 2 - offset n j))
          (p 2 - 1 / 2 - 1 / 2)).1 = p 0
        rw [hf.sub_apply_sub_offset hj, h7, h2]
      · show p 1 - (frontStrand (2 * v - 1 / 2 + offset n j)
          (2 * v + 3 / 2 + offset (n + m) (m + j)) (p 2 - 1)).2 +
            (frontStrand (2 * v - 1 / 2 + offset n j) (4 * v + 2 - f (2 * v + 1 / 2 - offset n j))
              (p 2 - 1 / 2 - 1 / 2)).2 = p 1
        rw [hf.sub_apply_sub_offset hj, h7, sub_add_cancel]
      · exact sub_add_cancel _ _

/-- The tube in front of the last standing 1-handle misses the rest of the link. -/
theorem notMem_of_point_eq_front (hv : v = s + M + 1) (hh : 2 < h) (h8 : 8 ≤ h)
    (hf : IsSqueeze v n m f w) (hε : ε ≤ 1 / 4) {x₀ : (slidBase s M t hh).region.Front}
    {p : Space} (hp : p ∈ (slidBase s M t hh).region.outside)
    (h1 : Region.point _ x₀ p ∈ (fun q => Region.point _ x₀ (frontPoint f v q)) ''
      (crossSection w ×ˢ Ioo (-3 / 8) (13 / 2))) :
    2 * v - 1 < p 0 ∧ p 2 < 7 ∧ p ∉ strips v ε fun _ => asidePlaces n m := by
  obtain ⟨q, hq, e1⟩ := h1
  have hm := frontPoint_mem hf hq.1
  have e2 : frontPoint f v q 2 = q.2 + 1 / 2 := rfl
  obtain rfl := frontPoint_eq_of_point_eq hv hh h8 hf hp hq e1
  refine ⟨hm.1, by linarith [hq.2.2], ?_⟩
  rintro ⟨b, x, z, hz, h3, ⟨j, hj, h5⟩, h6⟩
  simp only at h5
  have h7 : |x.1| < 1 / 4 := by
    rw [h5]
    exact (abs_offset_lt (by omega)).trans (by norm_num)
  have h8 := legPoint_apply_zero_mem (v := v) (b := b) h7 hz.1
  have e3 : z = q.2 := by
    have := congrArg (fun p : Space => p 2) h6
    simp only [legPoint_apply_two] at this
    linarith
  rw [← h6] at hm
  obtain ⟨h9, h10⟩ := hm.2.resolve_left (by linarith [h8.1])
  rw [legPoint_apply_one, legPoint_apply_zero, spread_of_ge (by linarith), mul_one, mul_one, h5]
    at h10
  have h11 := h10.resolve_left (by linarith [(abs_le.1 h3).1])
  have h12 := hf.apply_lt_offset j hj
  have h13 := hf.apply_lt
  rw [h5, abs_lt] at h7
  cases b <;> simp at h11 <;> linarith

end FurtherNotions.KirbySlideOff
