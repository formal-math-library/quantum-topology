/-
The components of the closure of a tangle go around the annulus at most as often as it has strands.
-/
import Canon.Lemmas.FurtherTheorems.BraidDetection.ClosedArcs

/-!
# How often the components of a closure turn

A component of the closure of a tangle that goes `w` times around the annulus passes through the
glued end discs at least `|w|` times, each time at an end point of the tangle.  An arc of the tangle
with both ends in one disc leads to two such passages at the same height, of which only one is
needed, so that then the numbers `|w|` add up to less than the number of strands.

## Main results

* `FurtherTheorems.BraidDetection.exists_levels`: the passages of a function through whole numbers.
* `FurtherTheorems.BraidDetection.sum_natAbs_lt`: the bound for a tangle with a returning arc.
-/

open Set Filter Topology Function Knot FurtherTheory.TangleClosure FloerLinks.GrigsbyNi.Seam
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherTheorems.BraidDetection

/-- A function that grows by a natural number takes as many whole values. -/
theorem exists_levels_of_eq_add {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    {w : ℕ} (h : f b = f a + w) : ∃ τ : Fin w → ℝ,
      (∀ r, τ r ∈ Ico a b ∧ ∃ k : ℤ, f (τ r) = k) ∧ Injective fun r => f (τ r) := by
  have hex : ∀ r : Fin w, ∃ t ∈ Ico a b, f t = (⌈f a⌉ + (r : ℕ) : ℤ) := fun r => by
    have hr : ((r : ℕ) : ℝ) + 1 ≤ w := by exact_mod_cast r.2
    refine intermediate_value_Ico hab hf ⟨?_, ?_⟩
    · push_cast
      linarith [Int.le_ceil (f a), (Nat.cast_nonneg (r : ℕ) : (0 : ℝ) ≤ (r : ℕ))]
    · push_cast
      linarith [Int.ceil_lt_add_one (f a)]
  choose τ hτ hfτ using hex
  refine ⟨τ, fun r => ⟨hτ r, _, hfτ r⟩, fun r r' hr => Fin.ext ?_⟩
  have h1 : f (τ r) = f (τ r') := hr
  rw [hfτ, hfτ] at h1
  have h2 : ⌈f a⌉ + ((r : ℕ) : ℤ) = ⌈f a⌉ + ((r' : ℕ) : ℤ) := by exact_mod_cast h1
  exact_mod_cast add_left_cancel h2

/-- **A function that changes by a whole number takes as many whole values.** -/
theorem exists_levels {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) {w : ℤ}
    (h : f b = f a + w) : ∃ τ : Fin w.natAbs → ℝ,
      (∀ r, τ r ∈ Ico a b ∧ ∃ k : ℤ, f (τ r) = k) ∧ Injective fun r => f (τ r) := by
  rcases le_total 0 w with hw | hw
  · refine exists_levels_of_eq_add hab hf ?_
    rw [h, ← Int.cast_natCast, Int.natAbs_of_nonneg hw]
  · obtain ⟨τ, hτ, hinj⟩ := exists_levels_of_eq_add (w := w.natAbs) hab hf.neg (by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hw]
      simp only [Pi.neg_apply, h]
      push_cast
      ring)
    refine ⟨τ, fun r => ⟨(hτ r).1, ?_⟩, fun r r' hr => hinj (congrArg Neg.neg hr)⟩
    obtain ⟨k, hk⟩ := (hτ r).2
    exact ⟨-k, by push_cast; linarith [show -f (τ r) = k from hk]⟩

variable {n c m : ℕ} {T : BalancedTangle n c} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {e : Fin m → ℝ → ℂ × ℝ}

/-- Where a component of the closure is at a whole height it passes through an end point of the
tangle at the bottom. -/
theorem mem_carrier_of_height_eq (h : L.carrier = closureMap '' T.carrier) (he : IsTubeLift L e)
    {j : Fin m} {t : ℝ} {k : ℤ} (hk : (e j t).2 = k) : ((e j t).1, (0 : ℝ)) ∈ T.carrier := by
  obtain ⟨y, hy, hye⟩ : L j t ∈ closureMap '' T.carrier := h ▸ L.apply_mem_carrier j t
  rw [he.apply_eq] at hye
  obtain ⟨h1, l, hl⟩ := (closureMap_eq_iff (norm_lt_of_mem_carrier hy) (he.norm_lt j t)).1 hye
  have h2 := (carrier_spec T hy).2.1
  obtain ⟨y1, y2⟩ := y
  obtain rfl : y1 = (e j t).1 := h1
  have hl' : y2 = ((k + l : ℤ) : ℝ) := by rw [show y2 = (e j t).2 + l from hl, hk]; push_cast; ring
  obtain ⟨h3, h4⟩ : y2 ∈ Icc (0 : ℝ) 1 := h2
  rw [hl'] at h3 h4 hy
  have h5 : 0 ≤ k + l := by exact_mod_cast h3
  have h6 : k + l ≤ 1 := by exact_mod_cast h4
  obtain h7 | h7 : k + l = 0 ∨ k + l = 1 := by omega
  · simpa [h7] using hy
  · exact (hasMatchedEnds_of_carrier_eq h _).2 (by simpa [h7] using hy)

/-- There are as many end points at the bottom as there are strands. -/
theorem card_bottom (T : BalancedTangle n c) :
    Nat.card {p : Fin n × Bool // (endPoint T p).2 = 0} = n :=
  (Nat.card_coe_set_eq _).trans T.balanced

/-- **A returning arc lowers the number of turns.**  If an arc of a tangle has both ends at the same
height, then the numbers of times that the components of its closure go around the annulus, counted
without sign, add up to less than the number of strands. -/
theorem sum_natAbs_lt (h : L.carrier = closureMap '' T.carrier) (he : IsTubeLift L e)
    {w : Fin m → ℤ} (hw : ∀ j t, (e j (t + 2 * π)).2 = (e j t).2 + w j) {i : Fin n}
    (hi : (T.arc i 0).2 = (T.arc i 1).2) : ∑ j, (w j).natAbs < n := by
  have hπ := Real.two_pi_pos
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨j₀, s, hs, hsL⟩ := exists_arc_parameter h.ge i
  -- the arc does not come back to its beginning in the closure
  have huniq : ∀ u ∈ Icc (0 : ℝ) 1, L j₀ (s u) = L j₀ (s 0) → u = 0 := fun u hu hL => by
    rw [← hsL u hu, ← hsL 0 h0] at hL
    obtain ⟨hL1, k, hk⟩ := (closureMap_eq_iff (T.norm_arc_lt i hu) (T.norm_arc_lt i h0)).1 hL
    by_contra hu0
    rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · exact zero_ne_one ((T.arc_injective i i 1 hu 0 h0 (Prod.ext hL1 hi.symm)).2).symm
    have hh := (T.arc_mem_openCylinder i u ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), hu1⟩).2
    rw [hk] at hh
    obtain ⟨hh0, hh1⟩ := hh
    rcases (T.arc_zero_mem i).2 with hz | hz
    · rw [show (T.arc i 0).2 = 0 from hz, zero_add] at hh0 hh1
      exact absurd (show (0 : ℤ) < k by exact_mod_cast hh0)
        (by have : k < 1 := by exact_mod_cast hh1
            omega)
    · rw [show (T.arc i 0).2 = 1 from hz] at hh0 hh1
      have h2 : (-1 : ℝ) < k := by linarith
      have h3 : (k : ℝ) < 0 := by linarith
      exact absurd (show (-1 : ℤ) < k by exact_mod_cast h2)
        (by have : k < 0 := by exact_mod_cast h3
            omega)
  have hne : s 0 ≠ s 1 := fun h2 => zero_ne_one (huniq 1 h1 (by rw [h2])).symm
  have hlt : |s 1 - s 0| < 2 * π := by
    by_contra hge
    obtain ⟨x, hx, hLx⟩ : ∃ x ∈ uIcc (s 0) (s 1), L j₀ x = L j₀ (s 0) ∧ x ≠ s 0 := by
      rcases le_abs.1 (not_lt.1 hge) with h2 | h2
      · exact ⟨s 0 + 2 * π, mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩), L.periodic j₀ _,
          by linarith [hπ.ne']⟩
      · refine ⟨s 0 - 2 * π, mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩), ?_, by linarith⟩
        rw [← L.periodic j₀ (s 0 - 2 * π), sub_add_cancel]
    obtain ⟨u, hu, rfl⟩ := intermediate_value_uIcc hs.continuousOn hx
    rw [uIcc_of_le zero_le_one] at hu
    exact hLx.2 (by rw [huniq u hu hLx.1])
  -- the two ends are whole heights of the same period
  set a := min (s 0) (s 1) with ha
  have hs01 : s 0 ∈ Ico a (a + 2 * π) ∧ s 1 ∈ Ico a (a + 2 * π) := by
    obtain ⟨h2, h3⟩ := abs_lt.1 hlt
    rcases min_cases (s 0) (s 1) with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rw [ha, h4] <;>
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hheight : (e j₀ (s 0)).2 = (e j₀ (s 1)).2 := by
    linarith [height_sub_eq he hs hsL h0 h1]
  obtain ⟨K, hK⟩ : ∃ K : ℤ, (e j₀ (s 0)).2 = K := by
    have h2 := hsL 0 h0
    rw [he.apply_eq] at h2
    obtain ⟨-, k, hk⟩ := (closureMap_eq_iff (he.norm_lt j₀ _) (T.norm_arc_lt i h0)).1 h2.symm
    rcases (T.arc_zero_mem i).2 with hz | hz
    · exact ⟨k, by rw [hk, show (T.arc i 0).2 = 0 from hz, zero_add]⟩
    · exact ⟨1 + k, by rw [hk, show (T.arc i 0).2 = 1 from hz]; push_cast; ring⟩
  have hkey : ∀ {j j' : Fin m} {t t' : ℝ}, t ∈ Ico a (a + 2 * π) → t' ∈ Ico a (a + 2 * π) →
      (∃ k : ℤ, (e j t).2 = k) → (∃ k : ℤ, (e j' t').2 = k) → (e j t).1 = (e j' t').1 →
      j = j' ∧ t = t' := by
    rintro j j' t t' ht ht' ⟨k, hk⟩ ⟨k', hk'⟩ hz
    obtain ⟨hj, l, hl⟩ := L.injective (i := j) (j := j') (s := t) (t := t') (by
      rw [he.apply_eq, he.apply_eq]
      exact (closureMap_eq_iff (he.norm_lt _ _) (he.norm_lt _ _)).2
        ⟨hz, k - k', by rw [hk, hk']; push_cast; ring⟩)
    obtain rfl : l = 0 := by
      have h2 : |(l : ℝ) * (2 * π)| < 2 * π := by
        rw [← hl, abs_lt]
        exact ⟨by linarith [ht.1, ht'.2], by linarith [ht.2, ht'.1]⟩
      rw [abs_mul, abs_of_pos hπ, mul_lt_iff_lt_one_left hπ] at h2
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    exact ⟨hj, by simpa [sub_eq_zero] using hl⟩
  choose τ hτ hτinj using fun j => exists_levels (f := fun t => (e j t).2) (a := a)
    (b := a + 2 * π) (by linarith) (continuous_snd.comp (he.contDiff j).continuous).continuousOn
    (hw j a)
  have hend : ∀ {j : Fin m} {t : ℝ}, (∃ k : ℤ, (e j t).2 = k) →
      ∃ p : {p : Fin n × Bool // (endPoint T p).2 = 0}, (endPoint T p).1 = (e j t).1 := by
    rintro j t ⟨k, hk⟩
    obtain ⟨p, hp⟩ := (mem_carrier_iff_endPoint T (Or.inl rfl)).1 (mem_carrier_of_height_eq h he hk)
    exact ⟨⟨p, by rw [hp]⟩, by rw [hp]⟩
  choose P hP using fun q : Σ j, Fin (w j).natAbs => hend (hτ q.1 q.2).2
  have hPinj : Injective P := by
    rintro ⟨j, r⟩ ⟨j', r'⟩ hq
    have h2 : (e j (τ j r)).1 = (e j' (τ j' r')).1 := by rw [← hP ⟨j, r⟩, ← hP ⟨j', r'⟩, hq]
    obtain ⟨rfl, h3⟩ := hkey (hτ j r).1 (hτ j' r').1 (hτ j r).2 (hτ j' r').2 h2
    obtain rfl := hτinj j (congrArg (fun t => (e j t).2) h3)
    rfl
  have hPsurj : ¬ Surjective P := fun hsurj => by
    have hex : ∀ u, s u ∈ Ico a (a + 2 * π) → (e j₀ (s u)).2 = K →
        ∃ r, τ j₀ r = s u := fun u hu hKu => by
      obtain ⟨p, hp⟩ := hend ⟨K, hKu⟩
      obtain ⟨⟨j, r⟩, rfl⟩ := hsurj p
      obtain ⟨rfl, h3⟩ := hkey (hτ j r).1 hu (hτ j r).2 ⟨K, hKu⟩ ((hP ⟨j, r⟩).symm.trans hp)
      exact ⟨r, h3⟩
    obtain ⟨r, hr⟩ := hex 0 hs01.1 hK
    obtain ⟨r', hr'⟩ := hex 1 hs01.2 (hheight.symm.trans hK)
    obtain rfl : r = r' := hτinj j₀ (show (e j₀ (τ j₀ r)).2 = (e j₀ (τ j₀ r')).2 by
      rw [hr, hr', hheight])
    exact hne (hr.symm.trans hr')
  calc ∑ j, (w j).natAbs = Fintype.card (Σ j, Fin (w j).natAbs) := by simp
    _ < Fintype.card {p : Fin n × Bool // (endPoint T p).2 = 0} :=
      Fintype.card_lt_of_injective_not_surjective P hPinj hPsurj
    _ = n := by rw [← Nat.card_eq_fintype_card, card_bottom]

end FurtherTheorems.BraidDetection

end
