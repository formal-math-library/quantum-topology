/-
The region around the last standing 1-handle.
-/
import Canon.Lemmas.FurtherNotions.KirbySlideOff.Strips
import Canon.Lemmas.FurtherNotions.KirbySteps.Respaced
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.FaceTransport

/-!
# The last standing 1-handle

The last standing 1-handle but one is taken away.  Then there is room to the left of the last one
and above it.

## Main definitions

* `FurtherNotions.KirbySlideOff.slidBase`: the standing 1-handles without the last one but one.

## Main results

* `FurtherNotions.KirbySlideOff.free_of_erase`: the room.
* `FurtherNotions.KirbySlideOff.exists_cableChart_iff`: the points over the feet of the last 1-handle,
  in the coordinates of the cable through this 1-handle.
-/

open Set Function Manifold Metric Skein TangleB
open scoped Manifold ContDiff
open FurtherNotions.RelativeHandlebody

noncomputable section

namespace FurtherNotions.KirbySlideOff

variable {s t M v : ℕ} {h : ℝ}

/-- The standing 1-handles without the last one but one. -/
abbrev slidBase (s M t : ℕ) (hh : 2 < h) : OneHandlebody s t :=
  (standingBase s (M + 2) t hh).erase {standardFoot (s + M) (1 / 2)}

/-- The feet that are left when a 1-handle is taken away are feet of the whole region. -/
theorem slidBase_feet_subset (hh : 2 < h) :
    (slidBase s M t hh).region.feet ⊆ (standingBase s (M + 2) t hh).region.feet :=
  union_subset_union_left _ (union_subset_union_right _ sdiff_subset)

/-- A point outside all the standing 1-handles is outside those that are left. -/
theorem mem_slidBase_outside (hh : 2 < h) {p : Space}
    (hp : p ∈ (standingBase s (M + 2) t hh).region.outside) :
    p ∈ (slidBase s M t hh).region.outside :=
  ⟨hp.1, fun h => hp.2 (biUnion_subset_biUnion_left (slidBase_feet_subset hh) h)⟩

/-- A point of the front boundary off the collars of the feet is given by one point of space. -/
theorem point_eq_point_iff_of_free {R : Region} {x₀ : R.Front} {p q : Space} (hp : p ∈ R.outside)
    (hq : q ∈ R.carrier) (h : ∀ ψ ∈ R.feet, ∀ b, ∀ u ∈ closedBall (0 : Space) 2, ψ b u ≠ q) :
    R.point x₀ p = R.point x₀ q ↔ p = q := by
  have hq' : q ∈ R.outside := by
    refine ⟨hq, fun h' => ?_⟩
    obtain ⟨ψ, hψ, b, u, hu, e⟩ := by simpa only [mem_iUnion, exists_prop] using h'
    exact h ψ hψ b u (closedBall_subset_closedBall (by norm_num) hu) e
  rw [Region.point_eq_point_iff hp hq']
  refine ⟨?_, Or.inl⟩
  rintro (e | ⟨ψ, hψ, b, u, hu, -, e⟩)
  · exact e
  · exact (h ψ hψ (!b) _ (mem_closedBall_of_mem_shell (invert_mem_shell hu)) e.symm).elim

/-- The points of space that give a point of a cable. -/
theorem point_eq_cableChart_iff {R : Region} {x₀ : R.Front} {O : Set (ℝ × ℝ)} {l h : ℝ}
    {ℓ : Bool → (ℝ × ℝ) × ℝ → Space} (hℓ : R.IsCable O l h ℓ) {p : Space} (hp : p ∈ R.outside)
    {q : (ℝ × ℝ) × ℝ} (hq : q ∈ O ×ˢ Ioo (-h) h) : R.point x₀ p = R.cableChart x₀ ℓ q ↔
      ∃ b, Region.cableTurn b q ∈ O ×ˢ Ioo (-l) h ∧ p = ℓ b (Region.cableTurn b q) := by
  constructor
  · intro e
    obtain ⟨b, hb⟩ := hℓ.exists_eq_cableTurn hq
    rw [← Region.cableTurn_cableTurn b q, hℓ.cableChart_cableTurn x₀ b hb, eq_comm,
      Region.point_eq_point_iff (hℓ.mem_outside b _ hb) hp, hℓ.rel_iff b _ hb] at e
    obtain e | ⟨h1, e⟩ := e
    · exact ⟨b, hb, e⟩
    · refine ⟨!b, ?_⟩
      have h2 : Region.cableTurn (!b) q =
          ((Region.cableTurn b q).1, -(Region.cableTurn b q).2) := by
        cases b
        · rfl
        · exact Prod.ext rfl (neg_neg q.2).symm
      rw [h2]
      exact ⟨hℓ.neg_mem hb h1, e⟩
  · rintro ⟨b, hb, rfl⟩
    rw [← hℓ.cableChart_cableTurn x₀ b hb, Region.cableTurn_cableTurn]

/-- On the right there are only the feet of the last standing 1-handle. -/
theorem free_of_erase (hh : 2 < h) (h8 : 8 ≤ h) (p : Space)
    (h0 : 2 * ((s + M + 1 : ℕ) : ℝ) - 1 < p 0) (h1 : 1 / 8 < p 2) (h2 : p 2 < 7) :
    p ∈ (slidBase s M t hh).region.carrier ∧ ∀ ψ ∈ (slidBase s M t hh).region.feet, ∀ b,
      ∀ u ∈ closedBall (0 : Space) 2, ψ b u = p → ψ = standardFoot (s + M + 1) (1 / 2) := by
  refine ⟨⟨show 0 < p 2 by linarith, show p 2 < h by linarith⟩, ?_⟩
  have key : ∀ (i : ℕ) (z : ℝ) (b : Bool), ∀ u ∈ closedBall (0 : Space) 2,
      standardFoot i z b u = p → s + M ≤ i := by
    rintro i z b u hu rfl
    have h3 : |(if b then -1 else 1) * u 0| ≤ 2 := by
      cases b <;> simpa using abs_apply_le hu 0
    rw [standardFoot_apply_zero] at h0
    by_contra hi
    have h4 : ((2 * i + b.toNat : ℕ) : ℝ) + 3 ≤ 2 * (s + M + 1 : ℕ) := by
      have : 2 * i + b.toNat + 3 ≤ 2 * (s + M + 1) := by cases b <;> simp <;> omega
      exact_mod_cast this
    linarith [(abs_le.1 h3).2]
  rintro ψ ((⟨i, hi, rfl⟩ | ⟨⟨i, hi, rfl⟩, hne⟩) | ⟨i, hi, rfl⟩) b u hu e
  · have := key i 0 b u hu e
    omega
  · have h3 := key _ _ b u hu e
    obtain rfl | rfl : i = M ∨ i = M + 1 := by omega
    · exact (hne rfl).elim
    · rfl
  · rw [← e, standardFoot_apply_two] at h2
    have h3 : h + u 2 / 8 < 7 := h2
    linarith [(abs_le.1 (abs_apply_le hu 2)).1]

/-- To the left of these feet and above them there are no feet. -/
theorem free_of_erase_of_lt (hh : 2 < h) (h8 : 8 ≤ h) (p : Space)
    (h0 : 2 * ((s + M + 1 : ℕ) : ℝ) - 1 < p 0) (h1 : 1 / 8 < p 2) (h2 : p 2 < 7)
    (h3 : p 0 < 2 * (s + M + 1 : ℕ) ∨ 3 / 4 < p 2) :
    p ∈ (slidBase s M t hh).region.carrier ∧ ∀ ψ ∈ (slidBase s M t hh).region.feet, ∀ b,
      ∀ u ∈ closedBall (0 : Space) 2, ψ b u ≠ p := by
  obtain ⟨h4, h5⟩ := free_of_erase hh h8 p h0 h1 h2
  refine ⟨h4, fun ψ hψ b u hu e => ?_⟩
  obtain rfl := h5 ψ hψ b u hu e
  obtain h3 | h3 := h3
  · have h6 : |(if b then -1 else 1) * u 0| ≤ 2 := by
      cases b <;> simpa using abs_apply_le hu 0
    rw [← e, standardFoot_apply_zero] at h3
    have h7 : (2 * (s + M + 1 : ℕ) : ℝ) ≤ (2 * (s + M + 1) + b.toNat : ℕ) := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) b.toNat]
    linarith [(abs_le.1 h6).1]
  · rw [← e, standardFoot_apply_two] at h3
    linarith [(abs_le.1 (abs_apply_le hu 2)).2]

/-- The room above the last standing 1-handle. -/
theorem isFreeAbove_last (hv : v = s + M + 1) (hh : 2 < h) (h8 : 8 ≤ h) :
    (standingBase s (M + 2) t hh).region.IsFreeAbove v (1 / 2) 2 := by
  subst hv
  intro b p h0 h1 h2
  refine ⟨⟨show 0 < p 2 by linarith, show p 2 < h by linarith⟩, fun ψ hψ c u hu e => ?_⟩
  have h3 : p 2 ≤ 3 / 4 := by
    have h4 := abs_le.1 (abs_apply_le hu 2)
    obtain (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩ := hψ <;>
      rw [← e, standardFoot_apply_two] at h2 ⊢
    · linarith
    · linarith
    · have h3 : h + u 2 / 8 - 1 / 2 < 2 := h2
      linarith
  exact (column_free hh (.inr (.inl (Fin.last (M + 1))) : Stand s (M + 2) t) b h0
    (by simpa [Stand.side, Stand.level] using h1) (by
      simp only [Stand.side, Stand.level]
      linarith)).2 ψ hψ c u hu e

/-- The attaching map of the last standing 1-handle is one of the feet of the region. -/
theorem standardFoot_mem_feet (hv : v = s + M + 1) (hh : 2 < h) :
    standardFoot v (1 / 2) ∈ (standingBase s (M + 2) t hh).region.feet := by
  subst hv
  exact mem_feet_iff.2 ⟨.inr (.inl (Fin.last (M + 1))), rfl⟩

/-- The attaching map of the last standing 1-handle is still there when the last one but one is
taken away. -/
theorem standardFoot_mem_feet_erase (hv : v = s + M + 1) (hh : 2 < h) :
    standardFoot v (1 / 2) ∈ (slidBase s M t hh).region.feet := by
  subst hv
  refine Or.inl (Or.inr ⟨⟨M + 1, by omega, rfl⟩, fun h' => ?_⟩)
  have h1 := congrArg (fun f : AttachingMap => f false 0 0) h'
  simp only [standardFoot_apply_zero] at h1
  norm_num at h1

/-- The cable through the last standing 1-handle. -/
theorem isCable_last (hv : v = s + M + 1) (hh : 2 < h) (h8 : 8 ≤ h) :
    (slidBase s M t hh).region.IsCable {x | |x.1| < 1 / 4} 1 (29 / 4)
      fun b q => standardFoot v (1 / 2) b (cableRay 1 q) := by
  subst hv
  refine isCable_standardFoot (one_pow 2) (by norm_num) (standardFoot_mem_feet_erase rfl hh)
    fun b p h0 h1 h2 => ?_
  have h3 := standardFoot_apply_zero (s + M + 1) (1 / 2) b 0
  simp only [PiLp.zero_apply, mul_zero, zero_div, add_zero] at h3
  rw [h3, abs_lt] at h0
  have h4 : (2 * (s + M + 1 : ℕ) : ℝ) ≤ (2 * (s + M + 1) + b.toNat : ℕ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) b.toNat]
  obtain ⟨h5, h6⟩ := free_of_erase (t := t) hh h8 p (by linarith) (by linarith) (by linarith)
  refine ⟨h5, fun ψ hψ c u hu e => ?_⟩
  obtain rfl := h6 ψ hψ c u hu e
  refine ⟨rfl, (eq_of_abs_sub_lt (n := s + M + 1) (n' := s + M + 1) ?_).2⟩
  have h7 : |(if c then -1 else 1) * u 0| ≤ 2 := by
    cases c <;> simpa using abs_apply_le hu 0
  rw [← e, standardFoot_apply_zero] at h0
  rw [abs_lt]
  constructor <;> linarith [(abs_le.1 h7).1, (abs_le.1 h7).2]

/-- The points over the feet of the last standing 1-handle, in the coordinates of the cable. -/
theorem exists_cableChart_iff (hv : v = s + M + 1) (hh : 2 < h) (h8 : 8 ≤ h)
    {x₀ : (slidBase s M t hh).region.Front} {p : Space}
    (hp : p ∈ (slidBase s M t hh).region.outside) {x : ℝ × ℝ} (hx : |x.1| < 1 / 4) :
    (∃ t ∈ Ioc (-29 / 4 : ℝ) (5 / 4), Region.point _ x₀ p =
      Region.cableChart x₀ (fun b q => standardFoot v (1 / 2) b (cableRay 1 q)) (x, t)) ↔
      ∃ b, ∃ z ∈ Ioo (0 : ℝ) (13 / 2), (b = true ∨ z ≤ 1 / 2) ∧ legPoint v (1 / 2) b x z = p := by
  have hcab := isCable_last (t := t) hv hh h8
  constructor
  · rintro ⟨t, ht, e⟩
    obtain ⟨b, hb, rfl⟩ := (point_eq_cableChart_iff hcab hp (q := (x, t))
      ⟨hx, by linarith [ht.1], by linarith [ht.2]⟩).1 e
    cases b
    · have h1 : cableHeight (x, t) ≤ 1 / 2 := not_lt.1 fun h' =>
        ht.2.not_gt (by linarith [(lt_cableHeight_iff (by norm_num)).1 h'])
      exact ⟨false, _, ⟨cableHeight_pos hb.2.1, lt_of_le_of_lt h1 (by norm_num)⟩, Or.inr h1,
        (standardFoot_cableRay v (1 / 2) false (x, t)).symm⟩
    · exact ⟨true, _, ⟨cableHeight_pos hb.2.1, (cableHeight_lt_iff (by norm_num)).2
        (by linarith [ht.1])⟩, Or.inl rfl, (standardFoot_cableRay v (1 / 2) true (x, -t)).symm⟩
  · rintro ⟨b, z, hz, h1, rfl⟩
    obtain ⟨t, rfl⟩ := exists_cableHeight_eq x hz.1
    have h2 : -1 < t := neg_one_lt_of_legPoint_mem_outside (q := (x, t))
      (standardFoot_mem_feet_erase hv hh) hp
    have h3 : t < 29 / 4 := by linarith [(cableHeight_lt_iff (by norm_num)).1 hz.2]
    have h4 := hcab.cableChart_cableTurn x₀ b (q := (x, t)) ⟨hx, h2, h3⟩
    rw [standardFoot_cableRay] at h4
    cases b
    · refine ⟨t, ⟨by linarith, not_lt.1 fun h' => ?_⟩, h4.symm⟩
      have h5 := h1.resolve_left Bool.false_ne_true
      linarith [(lt_cableHeight_iff (x := x) (t := t) (a := 1 / 2) (by norm_num)).2 (by linarith)]
    · exact ⟨-t, ⟨by linarith, by linarith⟩, h4.symm⟩

end FurtherNotions.KirbySlideOff
