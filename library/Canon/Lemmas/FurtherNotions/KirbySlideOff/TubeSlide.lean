/-
A foot slides from one tube into another one.
-/
import Canon.Lemmas.FurtherNotions.KirbySlide.Tubes
import Canon.Lemmas.FurtherNotions.KirbySlideOff.BentLink
import Canon.Lemmas.FurtherNotions.KirbySlideOff.FrontLink

/-!
# The foot slides off the last 1-handle

The right foot of the last standing 1-handle but one slides through the last 1-handle, along a tube.
Above this 1-handle it leaves the tube and comes back in another one, in front of the 1-handle.

## Main results

* `FurtherNotions.KirbySlideOff.twoEquivalent_of_strips`: the relative 2-handlebodies are 2-equivalent.
-/

open Set Function Manifold Metric Skein TangleB
open scoped Manifold ContDiff
open FurtherNotions.RelativeHandlebody

noncomputable section

namespace FurtherNotions.KirbySlideOff

variable {s t M n m v : ℕ} {h ε w : ℝ} {f : ℝ → ℝ}

/-- Far up, the two tubes agree. -/
theorem cableChart_eq_point_frontPoint (hv : v = s + M + 1) (hh : 2 < h) (h8 : 8 ≤ h)
    (hf : IsSqueeze v n m f w) (x₀ : (slidBase s M t hh).region.Front) {q : (ℝ × ℝ) × ℝ}
    (hq : q ∈ crossSection w ×ˢ Ioo (8 : ℝ) 10) :
    Region.cableChart x₀ (fun b q => standardFoot v (1 / 2) b (cableRay 1 q))
        ((f (2 * v + 1 / 2 - q.1.1) - (2 * v + 1 / 2), q.1.2), 11 / 4 - q.2) =
      Region.point _ x₀ (frontPoint f v (q.1, q.2 + -7 / 2)) := by
  obtain ⟨hx, hz1, hz2⟩ := hq
  have h1 := (isCable_last (t := t) hv hh h8).cableChart_cableTurn x₀ true
    (q := ((f (2 * v + 1 / 2 - q.1.1) - (2 * v + 1 / 2), q.1.2), q.2 - 11 / 4))
    ⟨hf.abs_apply_sub_lt hx.1, by simp only; linarith, by simp only; linarith⟩
  have h2 : Region.cableTurn true ((f (2 * v + 1 / 2 - q.1.1) - (2 * v + 1 / 2), q.1.2),
      q.2 - 11 / 4) = ((f (2 * v + 1 / 2 - q.1.1) - (2 * v + 1 / 2), q.1.2), 11 / 4 - q.2) :=
    Prod.ext rfl (neg_sub _ _)
  rw [h2] at h1
  rw [h1, standardFoot_cableRay, cableHeight_of_ge (by simp only; linarith)]
  congr 1
  have h3 : spread (q.2 - 11 / 4 - 3 / 4) = 1 := spread_of_ge (by linarith)
  ext i
  fin_cases i
  · refine legPoint_apply_zero.trans ?_
    show _ = 2 * v - 1 / 2 + q.1.1 + Curve.smoothStep (q.2 + -7 / 2 - 1 / 2 - 2) *
      (4 * v + 2 - f (2 * v + 1 / 2 - q.1.1) - (2 * v - 1 / 2 + q.1.1))
    rw [h3, Curve.smoothStep_of_ge (by linarith)]
    simp
    ring
  · refine legPoint_apply_one.trans ?_
    show _ = q.1.2 + -(2 / 3) * (Curve.smoothStep (q.2 + -7 / 2 - 1 / 2 - 1) -
      Curve.smoothStep (q.2 + -7 / 2 - 1 / 2 - 3))
    rw [h3, Curve.smoothStep_of_ge (by linarith), Curve.smoothStep_of_ge (by linarith)]
    simp
  · refine legPoint_apply_two.trans ?_
    show _ = q.2 + -7 / 2 + 1 / 2
    ring

/-- A link in two parts, seen without the last standing 1-handle but one. -/
theorem mem_trace_iff_point_mem (hh : 2 < h) {x₀ : (slidBase s M t hh).region.Front}
    {L : Set (standingBase s (M + 2) t hh).region.Front} {A B : Set Space}
    {C : Set (slidBase s M t hh).region.Front}
    (hL : ∀ p ∈ (standingBase s (M + 2) t hh).region.outside,
      p ∈ (standingBase s (M + 2) t hh).region.trace L ↔ p ∈ A ∨ p ∈ B)
    (hB : ∀ p ∈ (slidBase s M t hh).region.outside, Region.point _ x₀ p ∈ C ↔ p ∈ B) {p : Space}
    (hp : p ∈ (standingBase s (M + 2) t hh).region.outside) :
    p ∈ (standingBase s (M + 2) t hh).region.trace L ↔ Region.point _ x₀ p ∈
      Region.point _ x₀ '' (A ∩ (standingBase s (M + 2) t hh).region.outside) ∪ C := by
  constructor
  · intro h3
    exact ((hL p hp).1 h3).imp (fun h => ⟨p, ⟨h, hp⟩, rfl⟩) (hB p (mem_slidBase_outside hh hp)).2
  · rintro (⟨p', ⟨h3, h4⟩, h5⟩ | h3)
    · exact Region.mem_trace_of_rel_of_subset (R₀ := (slidBase s M t hh).region)
        (R := (standingBase s (M + 2) t hh).region) rfl (slidBase_feet_subset hh)
        ((hL p' h4).2 (Or.inl h3)) (mem_slidBase_outside hh hp) ((Region.point_eq_point_iff
          (mem_slidBase_outside hh h4) (mem_slidBase_outside hh hp)).1 h5)
    · exact (hL p hp).2 (Or.inr ((hB p (mem_slidBase_outside hh hp)).1 h3))

/-- **The last standing 1-handle but one slides off the last one.** -/
theorem twoEquivalent_of_strips (hv : v = s + M + 1) (hh : 2 < h) (h8 : 8 ≤ h)
    (hf : IsSqueeze v n m f w) (hε : ε ≤ 1 / 4) {Z : Set Space}
    (hZ : ∀ q ∈ Z, q 0 < 2 * v - 1 ∨ 7 ≤ q 2)
    {L L' : FramedLink (𝓡 3) (standingBase s (M + 2) t hh).region.Front}
    (hL : ∀ q ∈ (standingBase s (M + 2) t hh).region.outside,
      q ∈ (standingBase s (M + 2) t hh).region.trace L ↔ q ∈ Z ∪ (footLegs v n ε ∪
        bentStrips f v n ε ∪ strips v ε (joinedPlaces n m)))
    (hL' : ∀ q ∈ (standingBase s (M + 2) t hh).region.outside,
      q ∈ (standingBase s (M + 2) t hh).region.trace L' ↔ q ∈ Z ∪ (footLegs v n ε ∪
        frontStrips v n m ε ∪ strips v ε fun _ => crossedPlaces n m)) :
    Handlebody.TwoEquivalent ⟨standingBase s (M + 2) t hh, L⟩
      ⟨standingBase s (M + 2) t hh, L'⟩ := by
  obtain ⟨L₁, hLL₁, hL₁⟩ := exists_aside hv hh h8 hZ hL'
  refine Relation.EqvGen.trans _ (⟨standingBase s (M + 2) t hh, L₁⟩ : Handlebody s t) _ ?_
    (.symm _ _ (.rel _ _ (Or.inl (Or.inr ⟨L₁, hLL₁, rfl⟩))))
  have hφ : standardFoot (s + M) (1 / 2) ∈ standingFeet s (M + 2) := ⟨M, by omega, rfl⟩
  have hout : ∀ b, ∀ u ∈ closedBall (0 : Space) 2, standardFoot (s + M) (1 / 2) b u ∈
      (slidBase s M t hh).region.outside := fun b u hu =>
    OneHandlebody.apply_mem_outside_of_subset (V := slidBase s M t hh)
      (V₁ := standingBase s (M + 2) t hh) rfl sdiff_subset ⟨hφ, fun h => h.2 rfl⟩ b hu
  -- the two tubes
  have x₀ : (slidBase s M t hh).region.Front :=
    Region.toFront _ ⟨_, hout true 0 (mem_closedBall_self zero_le_two)⟩
  obtain ⟨e, he1, he2, he3, he4⟩ := exists_bentTube (standardFoot_mem_feet_erase (t := t) hv hh)
    (hv ▸ free_of_erase hh h8) hf.isIncrDiffeo hf.eq_self hf.width_lt hf.lt_apply hf.apply_lt x₀
  obtain ⟨he1', he2'⟩ := isTube_front (hv ▸ free_of_erase_of_lt (t := t) hh h8)
    hf.isIncrDiffeo hf.width_lt hf.apply_lt x₀
  have hrd : (10 + -7 / 2 : ℝ) = 13 / 2 := by norm_num
  have hA : ∀ p ∈ (slidBase s M t hh).region.outside, Region.point _ x₀ p ∈
      e '' (crossSection w ×ˢ Ioo (-3 / 8) 10) ∪ (fun q => Region.point _ x₀ (frontPoint f v q)) ''
        (crossSection w ×ˢ Ioo (-3 / 8) (10 + -7 / 2)) →
      2 * v - 1 < p 0 ∧ p 2 < 7 ∧ p ∉ strips v ε fun _ => asidePlaces n m := by
    rintro p hp (h1 | h1)
    · exact notMem_of_point_eq_bent hv hh h8 hf he3 he4 hp h1
    · exact notMem_of_point_eq_front hv hh h8 hf hε hp (by rwa [hrd] at h1)
  have hKO : (Icc (-1 / 4) (1 / 4) ×ˢ Icc (-1 / 4) (1 / 4) : Set (ℝ × ℝ)) ⊆ crossSection w := by
    rintro x ⟨h1, h2⟩
    exact ⟨(abs_le.2 ⟨by linarith [h1.1], h1.2⟩).trans_lt hf.lt_width,
      (abs_le.2 ⟨by linarith [h2.1], h2.2⟩).trans_lt (by norm_num)⟩
  refine Handlebody.twoEquivalent_of_tubes_add (V := slidBase s M t hh) hφ hφ rfl rfl
    (O := crossSection w) (l := -3 / 8) (a := -1 / 4) (b := 1 / 2) (t₁ := 8) (r := 10)
    (d := -7 / 2) ((isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)) (isCompact_Icc.prod isCompact_Icc) hKO
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) he1
    (e' := fun q => Region.point _ x₀ (frontPoint f v q)) (by rwa [hrd]) he2 (by rwa [hrd])
    (fun q hq => ?_) (x₀ := x₀) (κ := fun u => ((-u 0 / 8, u 1 / 8), u 2 / 8)) (fun u hu => ?_)
    (fun u hu => ⟨rfl, fun h1 => ?_⟩) (F := tubeLegs n ε (1 / 2)) ?_ (S := legSection n ε) ?_
    (E := Region.point _ x₀ '' ((Z ∪ strips v ε fun _ => asidePlaces n m) ∩
      (standingBase s (M + 2) t hh).region.outside)) ?_ (fun p hp => ?_) (fun p hp => ?_)
  · rw [he4 q ⟨hq.1, by linarith [hq.2.1], hq.2.2⟩]
    exact cableChart_eq_point_frontPoint hv hh h8 hf x₀ hq
  · have h0 := abs_le.1 (abs_apply_le hu 0)
    have h1 := abs_le.1 (abs_apply_le hu 1)
    have h2 := abs_le.1 (abs_apply_le hu 2)
    have h3 : standardFoot (s + M) (1 / 2) true u =
        !₂[2 * v - 1 / 2 + -u 0 / 8, u 1 / 8, 1 / 2 + u 2 / 8] := by
      subst hv
      ext i
      fin_cases i <;> simp [standardFoot]
      ring
    have h4 : ((-u 0 / 8, u 1 / 8) : ℝ × ℝ) ∈ Icc (-1 / 4) (1 / 4) ×ˢ Icc (-1 / 4) (1 / 4) :=
      ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith,
        by simp only; linarith⟩
    refine ⟨⟨h4, by simp only; linarith, by simp only; linarith⟩, ?_, ?_⟩
    · rw [he3 ((-u 0 / 8, u 1 / 8), u 2 / 8) ⟨hKO h4, by simp only; linarith,
        by simp only; linarith⟩, bentPoint_of_le hf.eq_self (by simp only; linarith)
          (by simp only; linarith), h3]
    · simp only
      rw [frontPoint_of_le f v (by simp only; linarith), h3, add_comm (u 2 / 8)]
  · have h2 := (hA _ (hout false u hu) h1).1
    rw [standardFoot_apply_zero, hv] at h2
    have h3 := abs_le.1 (abs_apply_le hu 0)
    push_cast at h2
    simp at h2
    linarith
  · rintro q ⟨h1, h2, j, hj, h3⟩
    have h4 := abs_lt.1 (abs_foot_mul_lt false (abs_offset_lt hj) h1.1)
    simp only [Bool.false_eq_true, if_false, one_mul, ← h3] at h4
    have h5 := spread_pos h1.1
    have h6 := spread_le_one q.2
    have h7 := abs_le.1 (h2.trans (show ε * spread q.2 ≤ 1 / 4 by nlinarith))
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith [h1.1], h1.2⟩
  · rintro x ⟨h1, j, hj, h2⟩
    have h4 := abs_lt.1 (abs_offset_lt hj)
    rw [← h2] at h4
    have h7 := abs_le.1 (h1.trans hε)
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩ h3
    obtain ⟨h4, h5, h6⟩ := hA p (mem_slidBase_outside hh h2) h3
    exact h1.elim (fun h1 => (hZ p h1).elim h4.not_gt h5.not_ge) h6
  · rw [tubeLegs_eq (by norm_num)]
    refine mem_trace_iff_point_mem hh (fun p hp => (hL p hp).trans ?_)
      (fun p hp => point_mem_bent_iff hv hh h8 hf hε he3 he4 hp) hp
    rw [strips_joinedPlaces]
    simp only [mem_union]
    tauto
  · rw [tubeLegs_eq (by norm_num), hrd]
    refine mem_trace_iff_point_mem hh (fun p hp => (hL₁ p hp).trans ?_)
      (fun p hp => point_mem_front_iff hv hh h8 hf hε hp) hp
    simp only [mem_union]
    tauto

end FurtherNotions.KirbySlideOff
