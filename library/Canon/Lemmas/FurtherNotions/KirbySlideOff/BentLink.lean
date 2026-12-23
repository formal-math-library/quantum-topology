/-
The link in the tube that runs through the last standing 1-handle.
-/
import Canon.Lemmas.FurtherNotions.KirbySlideOff.Aside
import Canon.Lemmas.FurtherNotions.KirbySlideOff.BentTube
import Canon.Lemmas.FurtherNotions.KirbySlideOff.TubeLegs

/-!
# The link in the tube through the last 1-handle

Before the slide the strands on the right foot of the last standing 1-handle but one run over the
maxima and through the last 1-handle.  They are the part of the link in a tube.

## Main results

* `FurtherNotions.KirbySlideOff.point_mem_bent_iff`: the link in the tube.
* `FurtherNotions.KirbySlideOff.notMem_of_point_eq_bent`: the tube misses the rest of the link.
-/

open Set Function Manifold Metric Skein TangleB
open scoped Manifold ContDiff
open FurtherNotions.RelativeHandlebody

noncomputable section

namespace FurtherNotions.KirbySlideOff

variable {s t M n m v : ℕ} {h ε w : ℝ} {f : ℝ → ℝ}

/-- Where the way over the maxima leads. -/
theorem bentPoint_mem (hf : IsSqueeze v n m f w) {q : (ℝ × ℝ) × ℝ} (hx : |q.1.1| < w)
    (hq : q.2 ∈ Ioo (-3 / 8 : ℝ) (3 / 2)) :
    bentPoint f v q 0 ∈ Ioo (2 * v - 1 : ℝ) (f (2 * v + 1 / 2 + w)) ∧
      bentPoint f v q 2 ∈ Ioo (1 / 8 : ℝ) 7 ∧
      (bentPoint f v q 0 < 2 * v ∨ 1 < bentPoint f v q 2) := by
  have hw := hf.width_lt
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  obtain ⟨h3, h4⟩ := bentPoint_two_mem (v := v) f (hx.trans hw) hq
  refine ⟨⟨(bentPoint_zero_mem hf.isIncrDiffeo hf.eq_self hw hf.apply_lt hx).1, ?_⟩,
    ⟨h3, by linarith⟩, ?_⟩
  · have h5 := (bend_abscissa_mem (C := 2 * (v : ℝ)) (p := (2 * v - 1 / 2 + q.1.1, q.2 - 1 / 2))
      (by simp only; linarith)).2
    exact (hf.isIncrDiffeo.strictMono.monotone h5).trans_lt
      (hf.isIncrDiffeo.strictMono (by simp only; linarith))
  · refine (lt_or_ge (bentPoint f v q 2) (5 / 2 - q.2)).imp
      (bentPoint_zero_lt hf.isIncrDiffeo hf.eq_self (by linarith)) fun h => ?_
    linarith [hq.2]

/-- The places of the strips that lie in the tube through the last standing 1-handle. -/
def tubePlaces (n m : ℕ) (b : Bool) : Set (ℝ × ℝ) :=
  {y | ∃ j < n, y.1 = offset (n + m) j ∧ (b = true ∨ y.2 ≤ 1 / 2)}

/-- The beginning of the way over the maxima. -/
theorem bentPoint_of_le (hfv : ∀ x ≤ 2 * (v : ℝ), f x = x) {q : (ℝ × ℝ) × ℝ} (hx : q.1.1 ≤ 1 / 2)
    (hq : q.2 ≤ 5 / 6) : bentPoint f v q = !₂[2 * v - 1 / 2 + q.1.1, q.1.2, 1 / 2 + q.2] := by
  rw [bentPoint, bendMap_of_le f _ (show (2 * (v : ℝ) - 1 / 2 + q.1.1, q.2 - 1 / 2).2 ≤ 1 / 3 by
    simp only; linarith), hfv _ (show (2 * (v : ℝ) - 1 / 2 + q.1.1, q.2 - 1 / 2).1 ≤ 2 * v by
    simp only; linarith)]
  congr 4
  simp only
  ring

/-- The points of the way over the maxima have only one place in space. -/
theorem bentPoint_eq_of_point_eq (hv : v = s + M + 1) (hh : 2 < h) (h8 : 8 ≤ h)
    (hf : IsSqueeze v n m f w) {x₀ : (slidBase s M t hh).region.Front} {p : Space}
    (hp : p ∈ (slidBase s M t hh).region.outside) {q : (ℝ × ℝ) × ℝ} (hx : |q.1.1| < w)
    (hq : q.2 ∈ Ioo (-3 / 8 : ℝ) (3 / 2))
    (e : Region.point _ x₀ (bentPoint f v q) = Region.point _ x₀ p) : bentPoint f v q = p := by
  obtain ⟨h1, h2, h3⟩ := bentPoint_mem hf hx hq
  subst hv
  obtain ⟨h4, h5⟩ := free_of_erase_of_lt (t := t) hh h8 _ h1.1 h2.1 h2.2
    (h3.imp_right fun h => by linarith)
  exact ((point_eq_point_iff_of_free hp h4 h5).1 e.symm).symm

/-- **The link in the tube over the maxima.** -/
theorem point_mem_bent_iff (hv : v = s + M + 1) (hh : 2 < h) (h8 : 8 ≤ h)
    (hf : IsSqueeze v n m f w) (hε : ε ≤ 1 / 4) {x₀ : (slidBase s M t hh).region.Front}
    {e : (ℝ × ℝ) × ℝ → (slidBase s M t hh).region.Front}
    (he : ∀ q ∈ crossSection w ×ˢ Ioo (-3 / 8 : ℝ) (3 / 2),
      e q = Region.point _ x₀ (bentPoint f v q))
    (he' : ∀ q ∈ crossSection w ×ˢ Ioo (7 / 6 : ℝ) 10, e q =
      Region.cableChart x₀ (fun b q => standardFoot v (1 / 2) b (cableRay 1 q))
        ((f (2 * v + 1 / 2 - q.1.1) - (2 * v + 1 / 2), q.1.2), 11 / 4 - q.2))
    {p : Space} (hp : p ∈ (slidBase s M t hh).region.outside) :
    Region.point _ x₀ p ∈ e '' tubeLegs n ε 10 ↔
      p ∈ footLegs v n ε ∪ bentStrips f v n ε ∪ strips v ε (tubePlaces n m) := by
  constructor
  · rintro ⟨q, hq, e1⟩
    have hq' := tubeLegs_subset hf.lt_width hε hq
    obtain ⟨h1, h2, j, hj, h3⟩ := hq
    have h0 : q.1.1 ≤ 1 / 2 := by linarith [(abs_lt.1 hq'.1.1).2, hf.width_lt]
    rcases lt_or_ge q.2 (3 / 2) with h4 | h4
    · rw [he q ⟨hq'.1, hq'.2.1, h4⟩] at e1
      obtain rfl := bentPoint_eq_of_point_eq hv hh h8 hf hp hq'.1.1 ⟨hq'.2.1, h4⟩ e1
      rcases le_or_gt q.2 (1 / 2) with h5 | h5
      · have h6 : (1 / 2 + q.2 - 1 / 2 : ℝ) = q.2 := by ring
        rw [bentPoint_of_le hf.eq_self h0 (by linarith)]
        refine Or.inl (Or.inl ⟨?_, ?_, ?_, j, hj, ?_⟩)
        · show 1 / 2 < 1 / 2 + q.2
          linarith [h1.1]
        · show 1 / 2 + q.2 ≤ 1
          linarith
        · show |q.1.2| ≤ ε * spread (1 / 2 + q.2 - 1 / 2)
          rwa [h6]
        · show 2 * (v : ℝ) - 1 / 2 + q.1.1 =
            2 * v - 1 / 2 + offset n j * spread (1 / 2 + q.2 - 1 / 2)
          rw [h6, h3]
      · rw [spread_of_ge (by linarith), mul_one] at h2 h3
        refine Or.inl (Or.inr ⟨h2, j, hj, q.2 - 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩)
        rw [← h3]
        exact Prod.ext rfl (add_sub_cancel_left _ _)
    · rw [spread_of_ge (by linarith), mul_one] at h2 h3
      have h5 := he' q ⟨hq'.1, by linarith, h1.2⟩
      rw [e1] at h5
      obtain ⟨b, z, hz, h6, h7⟩ := (exists_cableChart_iff hv hh h8 hp
        (hf.abs_apply_sub_lt hq'.1.1)).1 ⟨_, ⟨by linarith [h1.2], by linarith⟩, h5⟩
      refine Or.inr ⟨b, (f (2 * v + 1 / 2 - q.1.1) - (2 * v + 1 / 2), q.1.2), z, hz, h2,
        ⟨n - 1 - j, by omega, ?_, h6⟩, h7⟩
      simp only
      rw [h3, hf.apply_sub_offset hj, add_sub_cancel_left]
  · have key : p ∈ strips v ε (tubePlaces n m) → Region.point _ x₀ p ∈ e '' tubeLegs n ε 10 := by
      rintro ⟨b, x, z, hz, h2, ⟨j, hj, h3, h4⟩, h5⟩
      simp only at h3
      obtain ⟨t, ht, h6⟩ := (exists_cableChart_iff (x₀ := x₀) hv hh h8 hp (x := x) (by
        rw [h3]
        exact (abs_offset_lt (by omega)).trans (by norm_num))).2 ⟨b, z, hz, h4, h5⟩
      have h7 : spread (11 / 4 - t) = 1 := spread_of_ge (by linarith [ht.2])
      have hq : ((offset n (n - 1 - j), x.2), 11 / 4 - t) ∈ tubeLegs n ε 10 :=
        ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, by rwa [h7, mul_one], n - 1 - j, by omega, by
          rw [h7, mul_one]⟩
      refine ⟨_, hq, ?_⟩
      rw [he' _ ⟨(tubeLegs_subset hf.lt_width hε hq).1, by simp only; linarith [ht.2], hq.1.2⟩, h6]
      simp only
      rw [hf.apply_sub_offset_rev hj, add_sub_cancel_left, sub_sub_cancel, ← h3]
    rintro ((⟨h1, h2, h3, j, hj, h4⟩ | ⟨h1, j, hj, t, ht, h2⟩) | h1)
    · have hq : ((p 0 - (2 * v - 1 / 2), p 1), p 2 - 1 / 2) ∈ tubeLegs n ε 10 :=
        ⟨⟨by linarith, by linarith⟩, h3, j, hj, by rw [h4]; ring⟩
      have hq' := tubeLegs_subset hf.lt_width hε hq
      refine ⟨_, hq, ?_⟩
      rw [he _ ⟨hq'.1, hq'.2.1, by simp only; linarith⟩, bentPoint_of_le hf.eq_self
        (by linarith [(abs_lt.1 hq'.1.1).2, hf.width_lt]) (by simp only; linarith)]
      congr 1
      ext i
      fin_cases i <;> simp
    · obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
      simp only at h3 h4
      rcases ht.2.lt_or_eq with h5 | rfl
      · have h6 : spread (t + 1 / 2) = 1 := spread_of_ge (by linarith [ht.1])
        have hq : ((offset n j, p 1), t + 1 / 2) ∈ tubeLegs n ε 10 :=
          ⟨⟨by linarith [ht.1], by linarith⟩, by rwa [h6, mul_one], j, hj, by rw [h6, mul_one]⟩
        have hq' := tubeLegs_subset hf.lt_width hε hq
        refine ⟨_, hq, ?_⟩
        rw [he _ ⟨hq'.1, hq'.2.1, by simp only; linarith⟩]
        congr 1
        ext i
        fin_cases i
        · show (bendMap f (2 * v) (2 * v - 1 / 2 + offset n j, t + 1 / 2 - 1 / 2)).1 = p 0
          rw [add_sub_cancel_right, h3]
        · rfl
        · show 1 + (bendMap f (2 * v) (2 * v - 1 / 2 + offset n j, t + 1 / 2 - 1 / 2)).2 = p 2
          rw [add_sub_cancel_right, ← h4, add_sub_cancel]
      · refine key ⟨false, (offset (n + m) (n - 1 - j), p 1), 1 / 2, by norm_num, h1,
          ⟨n - 1 - j, by omega, rfl, Or.inr le_rfl⟩, ?_⟩
        rw [bendMap_of_ge f _ (by norm_num)] at h3 h4
        simp only at h3 h4
        have h5 : spread (1 / 2) = 1 := spread_of_ge (by norm_num)
        ext i
        fin_cases i
        · refine legPoint_apply_zero.trans (Eq.trans ?_ h3.symm)
          rw [h5, show 2 * (2 * (v : ℝ)) - (2 * v - 1 / 2 + offset n j) =
            2 * v + 1 / 2 - offset n j by ring, hf.apply_sub_offset hj]
          simp
        · refine legPoint_apply_one.trans ?_
          rw [h5, mul_one]
          rfl
        · refine legPoint_apply_two.trans (Eq.trans ?_ (sub_left_injective h4).symm)
          norm_num
    · exact key h1

/-- The tube over the maxima misses the rest of the link. -/
theorem notMem_of_point_eq_bent (hv : v = s + M + 1) (hh : 2 < h) (h8 : 8 ≤ h)
    (hf : IsSqueeze v n m f w) {x₀ : (slidBase s M t hh).region.Front}
    {e : (ℝ × ℝ) × ℝ → (slidBase s M t hh).region.Front}
    (he : ∀ q ∈ crossSection w ×ˢ Ioo (-3 / 8 : ℝ) (3 / 2),
      e q = Region.point _ x₀ (bentPoint f v q))
    (he' : ∀ q ∈ crossSection w ×ˢ Ioo (7 / 6 : ℝ) 10, e q =
      Region.cableChart x₀ (fun b q => standardFoot v (1 / 2) b (cableRay 1 q))
        ((f (2 * v + 1 / 2 - q.1.1) - (2 * v + 1 / 2), q.1.2), 11 / 4 - q.2))
    {p : Space} (hp : p ∈ (slidBase s M t hh).region.outside)
    (h1 : Region.point _ x₀ p ∈ e '' (crossSection w ×ˢ Ioo (-3 / 8) 10)) :
    2 * v - 1 < p 0 ∧ p 2 < 7 ∧ p ∉ strips v ε fun _ => asidePlaces n m := by
  obtain ⟨q, hq, e1⟩ := h1
  rcases lt_or_ge q.2 (3 / 2) with h4 | h4
  · have hm := bentPoint_mem hf hq.1.1 ⟨hq.2.1, h4⟩
    rw [he q ⟨hq.1, hq.2.1, h4⟩] at e1
    obtain rfl := bentPoint_eq_of_point_eq hv hh h8 hf hp hq.1.1 ⟨hq.2.1, h4⟩ e1
    refine ⟨hm.1.1, hm.2.1.2, ?_⟩
    rintro ⟨b, x, z, hz, -, ⟨j, hj, h5⟩, h6⟩
    simp only at h5
    rw [← h6] at hm
    have h7 : |x.1| < 1 / 4 := by
      rw [h5]
      exact (abs_offset_lt (by omega)).trans (by norm_num)
    have h8 := legPoint_apply_zero_mem (v := v) (b := b) h7 hz.1
    have h9 := hm.2.2.resolve_left (by linarith [h8.1])
    rw [legPoint_apply_two] at h9
    have h10 := hm.1.2
    rw [legPoint_apply_zero, spread_of_ge (by linarith), mul_one, h5] at h10
    have h11 := hf.apply_lt_offset j hj
    have h12 := hf.apply_lt
    rw [h5, abs_lt] at h7
    cases b <;> simp at h10 <;> linarith
  · have h5 := he' q ⟨hq.1, by linarith, hq.2.2⟩
    rw [e1] at h5
    obtain ⟨b, z, hz, h6, rfl⟩ := (exists_cableChart_iff hv hh h8 hp (hf.abs_apply_sub_lt hq.1.1)).1
      ⟨_, ⟨by linarith [hq.2.2], by linarith⟩, h5⟩
    have h7 := legPoint_apply_zero_mem (v := v) (b := b)
      (x := (f (2 * v + 1 / 2 - q.1.1) - (2 * v + 1 / 2), q.1.2)) (hf.abs_apply_sub_lt hq.1.1) hz.1
    refine ⟨by linarith [h7.1], ?_, ?_⟩
    · rw [legPoint_apply_two]
      linarith [hz.2]
    rintro ⟨b', x', z', hz', -, ⟨j, hj, h8⟩, h9⟩
    simp only at h8
    obtain ⟨-, rfl, -⟩ := eq_of_legPoint_eq (by
      rw [h8]
      exact (abs_offset_lt (by omega)).trans (by norm_num)) (hf.abs_apply_sub_lt hq.1.1) hz'.1 h9
    simp only at h8
    have h10 := hf.isIncrDiffeo.strictMono
      (show 2 * (v : ℝ) + 1 / 2 - q.1.1 < 2 * v + 1 / 2 + w by linarith [(abs_lt.1 hq.1.1).1])
    linarith [hf.apply_lt_offset j hj]

/-- Before the slide some strips over the last standing 1-handle lie in the tube, and the other ones
lie aside. -/
theorem strips_joinedPlaces : strips v ε (joinedPlaces n m) =
    (strips v ε fun _ => asidePlaces n m) ∪ strips v ε (tubePlaces n m) := by
  ext q
  constructor
  · rintro ⟨b, x, z, hz, h1, ⟨j, hj, h2, h3⟩, h4⟩
    rcases lt_or_ge j n with h5 | h5
    · exact Or.inr ⟨b, x, z, hz, h1, ⟨j, h5, h2, by
        obtain h3 | h3 | h3 := h3
        exacts [Or.inr h3, Or.inl h3, (h5.not_ge h3).elim]⟩, h4⟩
    · exact Or.inl ⟨b, x, z, hz, h1, ⟨j - n, by omega, by rwa [Nat.add_sub_cancel' h5]⟩, h4⟩
  · rintro (⟨b, x, z, hz, h1, ⟨j, hj, h2⟩, h4⟩ | ⟨b, x, z, hz, h1, ⟨j, hj, h2, h3⟩, h4⟩)
    · exact ⟨b, x, z, hz, h1, ⟨n + j, by omega, h2, Or.inr (Or.inr (by omega))⟩, h4⟩
    · exact ⟨b, x, z, hz, h1, ⟨j, by omega, h2, by tauto⟩, h4⟩

end FurtherNotions.KirbySlideOff
