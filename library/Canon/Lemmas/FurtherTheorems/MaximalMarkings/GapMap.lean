/-
Round circles with given ends in the gaps of a row of holes.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawnCut

/-!
# The gaps of a row of holes

A row of `p` holes has `p + 1` gaps on the real axis, also to the left and to the right of all
holes.  An increasing map puts the numbers from `i` to `i + 1` into the gap with `i` holes to its
left.  So circles with given positions may be chosen disjoint.

## Main results

* `FurtherTheorems.MaximalMarkings.IsRowDisc.exists_gapMap`
* `FurtherTheorems.MaximalMarkings.IsRowDisc.exists_isRoundCut`: every position occurs.
-/

open Set Metric Surface.Planar

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-- The gaps of a row of intervals of length one. -/
theorem exists_gapMap_of_row {L U : ℝ} (hLU : L < U) (t : Finset ℝ)
    (ht : ∀ y ∈ t, L < y - 1 / 2 ∧ y + 1 / 2 < U) (hd : ∀ y ∈ t, ∀ z ∈ t, y < z → y + 1 < z) :
    ∃ g : ℝ → ℝ, StrictMonoOn g (Ico 0 (t.card + 1)) ∧ ∀ u ∈ Ico (0 : ℝ) (t.card + 1),
      g u ∈ Ioo L U ∧ (∀ y ∈ t, y + 1 / 2 < g u ∨ g u < y - 1 / 2) ∧
        (t.filter (· < g u)).card = ⌊u⌋₊ := by
  have hlin : ∀ {A B : ℝ}, A < B → ∀ u ∈ Ico (0 : ℝ) 1, A + (1 + u) / 3 * (B - A) ∈ Ioo A B :=
    fun {A B} hAB u hu => by
      constructor <;> nlinarith [hu.1, hu.2, mul_nonneg hu.1 (sub_nonneg.2 hAB.le)]
  induction t using Finset.induction_on_max generalizing U with
  | empty =>
    refine ⟨fun u => L + (1 + u) / 3 * (U - L), fun u _ v _ huv => ?_, fun u hu => ?_⟩
    · have := mul_pos (sub_pos.2 huv) (sub_pos.2 hLU)
      simp only
      linarith
    · have hu' : u ∈ Ico (0 : ℝ) 1 := by simpa using hu
      refine ⟨hlin hLU u hu', by simp, ?_⟩
      simp [Nat.floor_eq_zero.2 hu'.2]
  | insert y s hs ih =>
    have hy := ht y (Finset.mem_insert_self y s)
    have hys : y ∉ s := fun h => (hs y h).false
    obtain ⟨g, hg, hgs⟩ := ih hy.1
      (fun z hz => ⟨(ht z (Finset.mem_insert_of_mem hz)).1, by
        linarith [hd z (Finset.mem_insert_of_mem hz) y (Finset.mem_insert_self y s) (hs z hz)]⟩)
      fun z hz w hw => hd z (Finset.mem_insert_of_mem hz) w (Finset.mem_insert_of_mem hw)
    rw [Finset.card_insert_of_notMem hys]
    push_cast
    set k : ℝ := (s.card : ℝ)
    have hout : ∀ u ∈ Ico (0 : ℝ) (k + 1 + 1), k + 1 ≤ u →
        y + 1 / 2 + (1 + (u - (k + 1))) / 3 * (U - (y + 1 / 2)) ∈ Ioo (y + 1 / 2) U :=
      fun u hu hku => hlin hy.2 _ ⟨by linarith, by linarith [hu.2]⟩
    refine ⟨fun u => if u < k + 1 then g u else
      y + 1 / 2 + (1 + (u - (k + 1))) / 3 * (U - (y + 1 / 2)), fun u hu v hv huv => ?_,
      fun u hu => ?_⟩
    · by_cases hvk : v < k + 1
      · simpa only [if_pos hvk, if_pos (huv.trans hvk)] using
          hg ⟨hu.1, huv.trans hvk⟩ ⟨hv.1, hvk⟩ huv
      · have h1 := hout v hv (not_lt.1 hvk)
        by_cases huk : u < k + 1
        · simp only [if_neg hvk, if_pos huk]
          linarith [(hgs u ⟨hu.1, huk⟩).1.2, h1.1]
        · simp only [if_neg hvk, if_neg huk]
          have := mul_pos (sub_pos.2 huv) (sub_pos.2 hy.2)
          linarith
    · by_cases huk : u < k + 1
      · obtain ⟨h1, h2, h3⟩ := hgs u ⟨hu.1, huk⟩
        simp only [if_pos huk]
        refine ⟨⟨h1.1, by linarith [h1.2]⟩, ?_, ?_⟩
        · simp only [Finset.forall_mem_insert]
          exact ⟨.inr h1.2, h2⟩
        · rw [Finset.filter_insert, if_neg (by linarith [h1.2]), h3]
      · have h1 := hout u hu (not_lt.1 huk)
        simp only [if_neg huk]
        refine ⟨⟨by linarith [h1.1, hy.1], h1.2⟩, ?_, ?_⟩
        · simp only [Finset.forall_mem_insert]
          exact ⟨.inl h1.1, fun z hz => .inl (by linarith [hs z hz, h1.1])⟩
        · rw [Finset.filter_true_of_mem, Finset.card_insert_of_notMem hys]
          · refine ((Nat.floor_eq_iff hu.1).2 ?_).symm
            push_cast
            exact ⟨not_lt.1 huk, hu.2⟩
          · simp only [Finset.forall_mem_insert]
            exact ⟨by linarith [h1.1], fun z hz => by linarith [hs z hz, h1.1]⟩

variable {R : ℝ} {a : Finset ℂ}

/-- **The gaps of a row of holes.**  There are points `g k s`, where `k` is the number of a gap and
`0 ≤ s < 1`, in increasing order on the real axis.  The circles whose diameters end in given gaps
have the expected holes to the left and inside. -/
theorem IsRowDisc.exists_gapMap (h : IsRowDisc R a) :
    ∃ g : ℕ → ℝ → ℝ, ∀ k l : ℕ, ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, k + s < l + t →
      l ≤ a.card → g k s < g l t ∧ IsRoundCut R a ((g k s + g l t) / 2) ((g l t - g k s) / 2) ∧
        (leftHoles a ((g k s + g l t) / 2) ((g l t - g k s) / 2)).card = k ∧
        (innerHoles a ((g k s + g l t) / 2) ((g l t - g k s) / 2)).card = l - k := by
  have hre : ∀ z ∈ a, ((z.re : ℝ) : ℂ) = z := fun z hz =>
    Complex.ext rfl (by simp [(h.mem z hz).1])
  have hcard : (a.image Complex.re).card = a.card :=
    Finset.card_image_of_injOn fun z hz w hw e => by rw [← hre z hz, ← hre w hw, e]
  have hmem : ∀ {y : ℝ}, y ∈ a.image Complex.re → (y : ℂ) ∈ a := fun {y} hy => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    rwa [hre z hz]
  obtain ⟨g, hg, hgs⟩ := exists_gapMap_of_row (show -R < R by linarith [h.half_lt])
    (a.image Complex.re)
    (fun y hy => by
      have := (h.mem _ (hmem hy)).2
      rw [Complex.norm_real, Real.norm_eq_abs] at this
      constructor <;> linarith [neg_abs_le y, le_abs_self y])
    fun y hy z hz hyz => by
      have : 1 < dist (y : ℂ) z :=
        h.pairwise (hmem hy) (hmem hz) fun e => hyz.ne (Complex.ofReal_injective e)
      rw [dist_ofReal, abs_sub_comm, abs_of_pos (sub_pos.2 hyz)] at this
      linarith
  rw [hcard] at hg hgs
  refine ⟨fun k s => g (k + s), fun k l s hs t ht hst hl => ?_⟩
  have hfl : ∀ (k : ℕ) (s : ℝ), s ∈ Ico (0 : ℝ) 1 → ⌊(k : ℝ) + s⌋₊ = k := fun k s hs =>
    (Nat.floor_eq_iff (add_nonneg k.cast_nonneg hs.1)).2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hl' : (l : ℝ) ≤ a.card := by exact_mod_cast hl
  have hu : (k + s : ℝ) ∈ Ico (0 : ℝ) (a.card + 1) :=
    ⟨add_nonneg k.cast_nonneg hs.1, by linarith [ht.2]⟩
  have hv : (l + t : ℝ) ∈ Ico (0 : ℝ) (a.card + 1) :=
    ⟨add_nonneg l.cast_nonneg ht.1, by linarith [ht.2]⟩
  obtain ⟨hu1, hu2, hu3⟩ := hgs _ hu
  obtain ⟨hv1, hv2, hv3⟩ := hgs _ hv
  have hlt := hg hu hv hst
  rw [hfl k s hs] at hu3
  rw [hfl l t ht] at hv3
  beta_reduce
  generalize g (k + s) = x at *
  generalize g (l + t) = x' at *
  have hin : ∀ y ∈ a.image Complex.re,
      |y - (x + x') / 2| < (x' - x) / 2 ↔ x ≤ y ∧ y < x' := fun y hy => by
    rw [abs_lt]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      rcases hu2 y hy with h3 | h3
      · linarith
      · constructor <;> linarith
  refine ⟨hlt, ⟨h.mem, h.pairwise, by linarith, fun z hz => ?_⟩, ?_, ?_⟩
  · rw [mem_sphere] at hz
    simp only [openHoledDisc, mem_sdiff, mem_ball, mem_iUnion, mem_closedBall, exists_prop,
      not_exists, not_and, not_le]
    constructor
    · have := dist_triangle z (((x + x') / 2 : ℝ) : ℂ) 0
      rw [hz, dist_zero_right (((x + x') / 2 : ℝ) : ℂ), Complex.norm_real, Real.norm_eq_abs]
        at this
      rcases abs_cases ((x + x') / 2) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at this <;>
        linarith [hu1.1, hv1.2]
    · intro w hw
      have hw' := Finset.mem_image_of_mem Complex.re hw
      have h1 := dist_triangle w z (((x + x') / 2 : ℝ) : ℂ)
      have h2 := dist_triangle z w (((x + x') / 2 : ℝ) : ℂ)
      rw [← hre w hw, dist_ofReal, hz, dist_comm] at h1
      rw [← hre w hw, dist_ofReal, hz] at h2
      rw [← hre w hw]
      rcases abs_cases (w.re - (x + x') / 2) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h1 h2 <;>
        rcases hu2 _ hw' with h3 | h3 <;> rcases hv2 _ hw' with h4 | h4 <;> linarith
  · rw [← hu3]
    congr 1
    refine Finset.filter_congr fun y hy => ?_
    constructor
    · rintro ⟨h1, h2⟩
      rw [abs_of_neg (by linarith)] at h2
      linarith
    · intro h1
      refine ⟨by linarith, ?_⟩
      rw [abs_of_neg (by linarith)]
      linarith
  · rw [← hu3, ← hv3, ← Finset.card_sdiff_of_subset
      (Finset.monotone_filter_right _ fun y _ hy => hy.trans hlt)]
    congr 1
    ext y
    simp only [innerHoles, Finset.mem_filter, Finset.mem_sdiff, not_and, not_lt]
    constructor
    · rintro ⟨hy, h1⟩
      rw [hin y hy] at h1
      exact ⟨⟨hy, h1.2⟩, fun _ => h1.1⟩
    · rintro ⟨⟨hy, h1⟩, h2⟩
      exact ⟨hy, (hin y hy).2 ⟨h2 hy, h1⟩⟩

/-- **Every position occurs:** some round circle has given numbers of holes to its left and
inside. -/
theorem IsRowDisc.exists_isRoundCut (h : IsRowDisc R a) {i j : ℕ} (hij : i + j ≤ a.card) :
    ∃ b r, IsRoundCut R a b r ∧ (leftHoles a b r).card = i ∧
      (innerHoles a b r).card = j := by
  obtain ⟨g, hg⟩ := h.exists_gapMap
  obtain ⟨-, hc, hl, hi⟩ := hg i (i + j) 0 (by simp) (1 / 2) (by norm_num)
    (by push_cast; linarith [j.cast_nonneg (α := ℝ)]) hij
  exact ⟨_, _, hc, hl, by omega⟩

end FurtherTheorems.MaximalMarkings
