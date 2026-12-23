/-
Conservation and abelianisation for the Wirtinger–KZ system of a string picture.
-/
import Canon.Lemmas.Kontsevich.Milnor.StringPictureEdges
import Canon.Lemmas.Kontsevich.Milnor.WordTransport
import Mathlib.Data.Finset.Sym

/-!
# Conservation and abelianisation for the Wirtinger–KZ system

Let `Θ` be a solution of the Wirtinger–KZ system (`StringPicture.IsWirtingerKZ`) of the picture
of a Morse string link.  Two facts hold for every such solution.

*Conservation.*  The sum, over the edges at a height `t`, of the sign of the edge times its
series does not depend on `t`.  Indeed the right-hand side of the system is antisymmetric in the
two edges, so that the sum has the derivative zero at the regular heights; at a critical level
the terms of the two edges of the critical point cancel, because these edges have opposite
signs and the same series there.  At the top of the box the sum is minus the sum of the
variables, so the sum of the series at the bottom ends of the strings is the sum of the
variables.

*Abelianisation.*  Along each edge the series is the variable of the string of the edge plus
commutators: the sum of the coefficients over the words with a given content, a multiset of
letters, is that of the variable.  Indeed this sum kills commutators, so it is constant along
the edges, and it is continuous along the strings.  In particular the linear term of `Θ` is the
variable, and the sum of the coefficients over all words of a length `d` is `1` for `d = 1` and
`0` otherwise.

## Main results

* `Kontsevich.Milnor.sum_lists_wordBracket`: the sum of the coefficients of a commutator over the
  words with a given content vanishes.
* `StringPicture.IsWirtingerKZ.sum_dir_mul`: conservation at every height.
* `StringPicture.IsWirtingerKZ.sum_not_isTip`: the sum of the series at the bottom ends of the
  strings is the sum of the variables.
* `StringPicture.IsWirtingerKZ.sum_lists`, `StringPicture.IsWirtingerKZ.sum_ofFn`,
  `StringPicture.IsWirtingerKZ.apply_singleton`: abelianisation.
-/

open Set

namespace Kontsevich

namespace Milnor

open Invariance

variable {m : ℕ}

/-! ### Commutators in coefficients -/

/-- The commutator of two series is antisymmetric. -/
theorem wordBracket_swap (x y : List (Fin m) → ℂ) (w : List (Fin m)) :
    wordBracket y x w = -wordBracket x y w := by
  simp only [wordBracket, neg_sub]

/-- The sum of the coefficients of a product of two series over the words with a given content
does not depend on the order of the factors. -/
theorem sum_lists_wordMul_comm (x y : List (Fin m) → ℂ) (μ : Multiset (Fin m)) :
    ∑ w ∈ μ.lists.toFinset, wordMul x y w = ∑ w ∈ μ.lists.toFinset, wordMul y x w := by
  have hlen : ∀ w ∈ μ.lists.toFinset, w.length = Multiset.card μ := fun w hw => by
    rw [Multiset.mem_toFinset, Multiset.mem_lists_iff] at hw
    rw [hw]
    rfl
  have hmem : ∀ (w : List (Fin m)) (i : ℕ), w ∈ μ.lists.toFinset →
      w.drop i ++ w.take i ∈ μ.lists.toFinset := fun w i hw => by
    rw [Multiset.mem_toFinset, Multiset.mem_lists_iff] at hw ⊢
    rw [hw]
    refine Quotient.sound ?_
    have h : (w.take i ++ w.drop i).Perm (w.drop i ++ w.take i) := List.perm_append_comm
    rwa [List.take_append_drop] at h
  have hrot : ∀ i ∈ Finset.range (Multiset.card μ + 1),
      ∑ w ∈ μ.lists.toFinset, x (w.take i) * y (w.drop i) =
        ∑ w ∈ μ.lists.toFinset,
          y (w.take (Multiset.card μ - i)) * x (w.drop (Multiset.card μ - i)) := by
    intro i hi
    have hi' : i ≤ Multiset.card μ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine Finset.sum_nbij' (fun w => w.drop i ++ w.take i)
      (fun w => w.drop (Multiset.card μ - i) ++ w.take (Multiset.card μ - i))
      (fun w hw => hmem w i hw) (fun w hw => hmem w _ hw) ?_ ?_ ?_
    · intro w hw
      have h1 : (w.drop i).length = Multiset.card μ - i := by rw [List.length_drop, hlen w hw]
      simp only [List.drop_left' h1, List.take_left' h1, List.take_append_drop]
    · intro w hw
      have h1 : (w.drop (Multiset.card μ - i)).length = i := by
        rw [List.length_drop, hlen w hw]
        omega
      simp only [List.drop_left' h1, List.take_left' h1, List.take_append_drop]
    · intro w hw
      have h1 : (w.drop i).length = Multiset.card μ - i := by rw [List.length_drop, hlen w hw]
      simp only [List.drop_left' h1, List.take_left' h1]
      exact mul_comm _ _
  calc ∑ w ∈ μ.lists.toFinset, wordMul x y w
      = ∑ w ∈ μ.lists.toFinset,
          ∑ i ∈ Finset.range (Multiset.card μ + 1), x (w.take i) * y (w.drop i) :=
        Finset.sum_congr rfl fun w hw => by rw [wordMul, hlen w hw]
    _ = ∑ i ∈ Finset.range (Multiset.card μ + 1),
          ∑ w ∈ μ.lists.toFinset, x (w.take i) * y (w.drop i) := Finset.sum_comm
    _ = ∑ i ∈ Finset.range (Multiset.card μ + 1), ∑ w ∈ μ.lists.toFinset,
          y (w.take (Multiset.card μ - i)) * x (w.drop (Multiset.card μ - i)) :=
        Finset.sum_congr rfl hrot
    _ = ∑ i ∈ Finset.range (Multiset.card μ + 1),
          ∑ w ∈ μ.lists.toFinset, y (w.take i) * x (w.drop i) :=
        Finset.sum_range_reflect
          (fun i => ∑ w ∈ μ.lists.toFinset, y (w.take i) * x (w.drop i)) (Multiset.card μ + 1)
    _ = ∑ w ∈ μ.lists.toFinset,
          ∑ i ∈ Finset.range (Multiset.card μ + 1), y (w.take i) * x (w.drop i) :=
        Finset.sum_comm
    _ = ∑ w ∈ μ.lists.toFinset, wordMul y x w :=
        Finset.sum_congr rfl fun w hw => by rw [wordMul, hlen w hw]

/-- The sum of the coefficients of a commutator over the words with a given content vanishes:
commutators die when the variables are made to commute. -/
theorem sum_lists_wordBracket (x y : List (Fin m) → ℂ) (μ : Multiset (Fin m)) :
    ∑ w ∈ μ.lists.toFinset, wordBracket x y w = 0 := by
  simp only [wordBracket, Finset.sum_sub_distrib, sum_lists_wordMul_comm x y μ, sub_self]

/-- A sum over the words of a given length, sorted by content: the words of length `d` are the
words whose content is a multiset with `d` elements. -/
theorem sum_ofFn_eq_sum_sym (f : List (Fin m) → ℂ) (d : ℕ) :
    ∑ u : Fin d → Fin m, f (List.ofFn u) =
      ∑ s : Sym (Fin m) d, ∑ w ∈ (s : Multiset (Fin m)).lists.toFinset, f w := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ
    (fun u : Fin d → Fin m =>
      (Sym.mk (List.ofFn u : Multiset (Fin m)) (by simp) : Sym (Fin m) d))]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Finset.sum_nbij (fun u => List.ofFn u) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u hu
    rw [Finset.mem_filter] at hu
    rw [Multiset.mem_toFinset, Multiset.mem_lists_iff, ← hu.2]
    rfl
  · intro u _ u' _ h
    exact List.ofFn_injective h
  · intro w hw
    rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_lists_iff] at hw
    have hlen : w.length = d := by
      have h1 : Multiset.card (s : Multiset (Fin m)) = d := s.2
      rw [hw] at h1
      exact h1
    subst hlen
    refine ⟨w.get, ?_, List.ofFn_get w⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
    refine Subtype.ext ?_
    simp only [List.ofFn_get]
    exact hw.symm

/-- The sum of the coefficients of the variable `A_i` over the words of a given length: `1` in
the length `1`, and `0` otherwise. -/
theorem sum_ofFn_wordGen (i : Fin m) (d : ℕ) :
    ∑ u : Fin d → Fin m, wordGen i (List.ofFn u) = if d = 1 then 1 else 0 := by
  by_cases hd : d = 1
  · subst hd
    rw [if_pos rfl, Finset.sum_eq_single fun _ => i]
    · simp [wordGen]
    · intro u _ hu
      rw [wordGen, if_neg]
      intro h
      refine hu (funext fun j => ?_)
      have h0 : u 0 = i := by simpa using h
      rw [Subsingleton.elim j 0, h0]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hd]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [wordGen, if_neg]
    intro h
    have hl := congrArg List.length h
    simp only [List.length_ofFn, List.length_singleton] at hl
    exact hd hl

namespace StringPicture

variable {M : StringPicture m} {h : ℝ} {p : Fin m → ℂ} {Θ : Fin M.c → ℝ → List (Fin m) → ℂ}

/-! ### Conservation -/

open Classical in
/-- The antisymmetry of the Wirtinger–KZ system: the sum, over the edges that live at a height,
of the sign of the edge times the right-hand side of the system vanishes. -/
theorem sum_dir_mul_kzRate (M : StringPicture m) (Θ : Fin M.c → ℝ → List (Fin m) → ℂ) (t : ℝ)
    (w : List (Fin m)) :
    ∑ e, (if M.Alive e t then M.dir e * M.kzRate Θ e t w else 0) = 0 := by
  set G : Fin M.c → Fin M.c → ℂ := fun e f =>
    if M.Alive e t ∧ f ≠ e ∧ M.Alive f t then
      M.dir e * M.dir f * M.form (e, f) t * wordBracket (Θ e t) (Θ f t) w else 0 with hG
  have h1 : ∀ e, (if M.Alive e t then M.dir e * M.kzRate Θ e t w else 0) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∑ f, G e f := by
    intro e
    by_cases he : M.Alive e t
    · rw [if_pos he, kzRate, mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun f _ => ?_
      simp only [hG, he, true_and]
      split_ifs <;> ring
    · simp [hG, he]
  have h2 : ∀ e f, G f e = -G e f := by
    intro e f
    simp only [hG]
    by_cases h : M.Alive e t ∧ f ≠ e ∧ M.Alive f t
    · rw [if_pos h, if_pos ⟨h.2.2, h.2.1.symm, h.1⟩, form_swap, wordBracket_swap]
      ring
    · rw [if_neg h, if_neg fun h' => h ⟨h'.2.2, h'.2.1.symm, h'.1⟩, neg_zero]
  have h3 : ∑ e, ∑ f, G e f = 0 := by
    have : ∑ e, ∑ f, G e f = -∑ e, ∑ f, G e f := by
      rw [← Finset.sum_neg_distrib]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun f _ => h2 e f
    exact self_eq_neg.mp this
  rw [Finset.sum_congr rfl fun e _ => h1 e, ← Finset.mul_sum, h3, mul_zero]

open Classical in
/-- **Conservation for the Wirtinger–KZ system.**  For a solution `Θ` of the Wirtinger–KZ system
of the picture of a Morse string link, the sum over the edges at a height `t` of the sign of the
edge times its series does not depend on `t`: it is minus the sum of the variables. -/
theorem IsWirtingerKZ.sum_dir_mul (hΘ : M.IsWirtingerKZ Θ) (hM : M.IsMorseLike h p) {t : ℝ}
    (ht : t ∈ Icc 0 h) (w : List (Fin m)) :
    ∑ e, (if M.lo e ≤ t ∧ t ≤ M.hi e then M.dir e * Θ e t w else 0) = -∑ i, wordGen i w := by
  set S : ℝ → ℂ := fun t =>
    ∑ e, (if M.lo e ≤ t ∧ t ≤ M.hi e then M.dir e * Θ e t w else 0) with hS
  -- the value at the top of the box
  have hSh : S h = -∑ i, wordGen i w := by
    rw [← hM.sum_isFirst, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : M.IsFirst e
    · obtain ⟨hu, hh⟩ := hM.first e he
      rw [if_pos he, if_pos ⟨(hM.lo_lt_hi e).le.trans hh.le, hh.ge⟩, ← hh, hΘ.first e he]
      simp [dir, hu]
    · rw [if_neg he, if_neg fun hc => (hM.hi_lt_of_not_isFirst he).not_ge hc.2, neg_zero]
  -- continuity: the terms of the two edges of a critical point cancel at its level
  have hcont : ContinuousOn S (Icc 0 h) := by
    have hg : ∀ e, ∃ g : ℝ → ℂ, Continuous g ∧
        ∀ t ∈ Icc (M.lo e) (M.hi e), g t = M.dir e * Θ e t w := by
      intro e
      refine ⟨fun t => M.dir e * Θ e (projIcc (M.lo e) (M.hi e) (hM.lo_lt_hi e).le t) w, ?_, ?_⟩
      · exact continuous_const.mul ((hΘ.continuousOn e w).comp_continuous
          (continuous_subtype_val.comp continuous_projIcc) fun t => (projIcc _ _ _ t).2)
      · intro t ht
        simp only [projIcc_of_mem _ ht]
    choose g hgc hge using hg
    have htip : ∀ e, M.IsTip e → g e (M.tipLevel e) + g (M.next e) (M.tipLevel e) = 0 := by
      intro e he
      rw [hge e _ (hM.tipLevel_mem_Icc e), hge _ _ (hM.tipLevel_mem_Icc_next he), hΘ.tip e he,
        hM.dir_next he]
      ring
    set S' : ℝ → ℂ := fun t =>
      ∑ e, (if M.IsTip e ∧ M.up e = false then
          (if M.lo e ≤ t then g e t + g (M.next e) t else 0) else 0) +
        ∑ e, (if M.IsTip e then 0 else g e t) -
        ∑ e, (if M.IsTip e ∧ M.up e = true then
          (if t ≤ M.hi e then 0 else g e t + g (M.next e) t) else 0) with hS'
    have hS'c : Continuous S' := by
      refine ((continuous_finsetSum _ fun e _ => ?_).add
        (continuous_finsetSum _ fun e _ => ?_)).sub (continuous_finsetSum _ fun e _ => ?_)
      · by_cases he : M.IsTip e ∧ M.up e = false
        · simp only [if_pos he]
          refine Continuous.if_le ((hgc e).add (hgc _)) continuous_const continuous_const
            continuous_id ?_
          intro x hx
          rw [← hx, ← tipLevel_eq_lo M he.2]
          exact htip e he.1
        · simp only [if_neg he]
          exact continuous_const
      · by_cases he : M.IsTip e
        · simp only [if_pos he]
          exact continuous_const
        · simp only [if_neg he]
          exact hgc e
      · by_cases he : M.IsTip e ∧ M.up e = true
        · simp only [if_pos he]
          refine Continuous.if_le continuous_const ((hgc e).add (hgc _)) continuous_id
            continuous_const ?_
          intro x hx
          rw [hx, ← tipLevel_eq_hi M he.2]
          exact (htip e he.1).symm
        · simp only [if_neg he]
          exact continuous_const
    refine hS'c.continuousOn.congr fun t ht => ?_
    set a : Fin M.c → ℂ := fun e => if M.lo e ≤ t then g e t else 0 with ha
    set b : Fin M.c → ℂ := fun e => if M.hi e < t then g e t else 0 with hb
    have hab : S t = ∑ e, a e - ∑ e, b e := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [ha, hb]
      by_cases h1 : M.lo e ≤ t
      · by_cases h2 : t ≤ M.hi e
        · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_neg (not_lt.mpr h2), sub_zero, hge e t ⟨h1, h2⟩]
        · rw [if_neg fun hc => h2 hc.2, if_pos h1, if_pos (not_le.mp h2), sub_self]
      · rw [if_neg fun hc => h1 hc.1, if_neg h1,
          if_neg fun hc => h1 ((hM.lo_lt_hi e).le.trans hc.le), sub_zero]
    have e1 : ∀ e, (if M.IsTip e ∧ M.up e = false then a e + a (M.next e) else 0) =
        (if M.IsTip e ∧ M.up e = false then
          (if M.lo e ≤ t then g e t + g (M.next e) t else 0) else 0) := by
      intro e
      by_cases he : M.IsTip e ∧ M.up e = false
      · rw [if_pos he, if_pos he]
        simp only [ha, hM.lo_next e he.1 he.2]
        split_ifs <;> simp
      · rw [if_neg he, if_neg he]
    have e2 : ∀ e, (if M.IsTip e then 0 else a e) = (if M.IsTip e then 0 else g e t) := by
      intro e
      by_cases he : M.IsTip e
      · rw [if_pos he, if_pos he]
      · rw [if_neg he, if_neg he]
        simp only [ha]
        rw [if_pos]
        rw [(hM.last e he).2]
        exact ht.1
    have e3 : ∀ e, (if M.IsTip e ∧ M.up e = true then b e + b (M.next e) else 0) =
        (if M.IsTip e ∧ M.up e = true then
          (if t ≤ M.hi e then 0 else g e t + g (M.next e) t) else 0) := by
      intro e
      by_cases he : M.IsTip e ∧ M.up e = true
      · rw [if_pos he, if_pos he]
        simp only [hb, hM.hi_next e he.1 he.2]
        by_cases h2 : t ≤ M.hi e
        · simp only [if_pos h2, if_neg (not_lt.mpr h2), add_zero]
        · simp only [if_neg h2, if_pos (not_le.mp h2)]
      · rw [if_neg he, if_neg he]
    have e4 : ∀ e, (if M.IsFirst e then b e else 0) = 0 := by
      intro e
      by_cases he : M.IsFirst e
      · rw [if_pos he]
        simp only [hb]
        rw [if_neg]
        rw [(hM.first e he).2]
        exact not_lt.mpr ht.2
      · rw [if_neg he]
    rw [hab, hM.sum_eq_sum_isTip_down a, hM.sum_eq_sum_isTip_up b]
    simp only [hS', e1, e2, e3, e4, Finset.sum_const_zero, add_zero]
  -- the derivative vanishes at the regular heights
  have hderiv : ∀ x ∈ Ioo 0 h \ (range M.lo ∪ range M.hi), HasDerivAt S 0 x := by
    intro x hx
    have hreg : ∀ f, x ≠ M.lo f ∧ x ≠ M.hi f := fun f =>
      ⟨fun hf => hx.2 (Or.inl ⟨f, hf.symm⟩), fun hf => hx.2 (Or.inr ⟨f, hf.symm⟩)⟩
    have hd : ∀ e, HasDerivAt
        (fun t => if M.lo e ≤ t ∧ t ≤ M.hi e then M.dir e * Θ e t w else 0)
        (if M.Alive e x then M.dir e * M.kzRate Θ e x w else 0) x := by
      intro e
      by_cases he : M.Alive e x
      · rw [if_pos he]
        have h1 : HasDerivAt (fun t => M.dir e * Θ e t w) (M.dir e * M.kzRate Θ e x w) x :=
          (hΘ.hasDerivAt e x he hreg w).const_mul _
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds he.1 he.2] with t ht
        rw [if_pos ⟨ht.1.le, ht.2.le⟩]
      · rw [if_neg he]
        have h1 : HasDerivAt (fun _ : ℝ => (0 : ℂ)) 0 x := hasDerivAt_const x 0
        refine h1.congr_of_eventuallyEq ?_
        rcases lt_or_gt_of_ne (hreg e).1 with hlt | hgt
        · filter_upwards [Iio_mem_nhds hlt] with t ht
          rw [if_neg fun hc => (not_le.mpr ht) hc.1]
        · have hhi : M.hi e < x := by
            rcases lt_or_gt_of_ne (hreg e).2 with h' | h'
            · exact absurd ⟨hgt, h'⟩ he
            · exact h'
          filter_upwards [Ioi_mem_nhds hhi] with t ht
          rw [if_neg fun hc => (not_le.mpr ht) hc.2]
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun e _ => hd e
    rwa [sum_dir_mul_kzRate] at hsum
  have hconst := eq_left_of_hasDerivAt_zero_off_countable
    ((finite_range _).union (finite_range _)).countable
    (hcont.mono (Icc_subset_Icc ht.1 le_rfl))
    (fun x hx => hderiv x ⟨⟨ht.1.trans_lt hx.1.1, hx.1.2⟩, hx.2⟩) (right_mem_Icc.mpr ht.2)
  rw [← hSh, hconst]

open Classical in
/-- For a solution `Θ` of the Wirtinger–KZ system of the picture of a Morse string link, the sum
of the series at the bottom ends of the strings is the sum of the variables. -/
theorem IsWirtingerKZ.sum_not_isTip (hΘ : M.IsWirtingerKZ Θ) (hM : M.IsMorseLike h p)
    (w : List (Fin m)) :
    ∑ e, (if M.IsTip e then 0 else Θ e (M.lo e) w) = ∑ i, wordGen i w := by
  rcases isEmpty_or_nonempty (Fin M.c) with hc | ⟨⟨e⟩⟩
  · have : IsEmpty (Fin m) := ⟨fun i => hc.elim (hM.strand_surj i).choose⟩
    simp
  have h0h : (0 : ℝ) ≤ h := (hM.lo_nonneg_and_hi_le e).1.trans
    ((hM.lo_lt_hi e).le.trans (hM.lo_nonneg_and_hi_le e).2)
  have hs := hΘ.sum_dir_mul hM (left_mem_Icc.mpr h0h) w
  rw [← neg_eq_iff_eq_neg, ← Finset.sum_neg_distrib] at hs
  rw [← hs]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : M.IsTip e
  · rw [if_pos he, if_neg fun hc => (hM.lo_pos_of_isTip he).not_ge hc.1, neg_zero]
  · obtain ⟨hu, hl⟩ := hM.last e he
    rw [if_neg he, if_pos ⟨hl.le, hl ▸ (hM.lo_lt_hi e).le⟩, hl]
    simp [dir, hu]

/-! ### Abelianisation -/

/-- Along an edge, the sum of the coefficients of a solution of the Wirtinger–KZ system over the
words with a given content is constant. -/
theorem IsWirtingerKZ.sum_lists_eq_of_mem_Icc (hΘ : M.IsWirtingerKZ Θ) (e : Fin M.c)
    (μ : Multiset (Fin m)) {s t : ℝ} (hs : s ∈ Icc (M.lo e) (M.hi e))
    (ht : t ∈ Icc (M.lo e) (M.hi e)) :
    ∑ w ∈ μ.lists.toFinset, Θ e s w = ∑ w ∈ μ.lists.toFinset, Θ e t w := by
  classical
  have hcont : ContinuousOn (fun t => ∑ w ∈ μ.lists.toFinset, Θ e t w)
      (Icc (M.lo e) (M.hi e)) :=
    continuousOn_finsetSum _ fun w _ => hΘ.continuousOn e w
  have hderiv : ∀ x ∈ Ioo (M.lo e) (M.hi e) \ (range M.lo ∪ range M.hi),
      HasDerivAt (fun t => ∑ w ∈ μ.lists.toFinset, Θ e t w) 0 x := by
    intro x hx
    have hreg : ∀ f, x ≠ M.lo f ∧ x ≠ M.hi f := fun f =>
      ⟨fun hf => hx.2 (Or.inl ⟨f, hf.symm⟩), fun hf => hx.2 (Or.inr ⟨f, hf.symm⟩)⟩
    have hsum := HasDerivAt.fun_sum (u := μ.lists.toFinset)
      fun w _ => hΘ.hasDerivAt e x hx.1 hreg w
    have h0 : ∑ w ∈ μ.lists.toFinset, M.kzRate Θ e x w = 0 := by
      simp only [kzRate]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have : ∀ f : Fin M.c, (∑ w ∈ μ.lists.toFinset, if f ≠ e ∧ M.Alive f x then
          M.dir f * M.form (e, f) x * wordBracket (Θ e x) (Θ f x) w else 0) = 0 := by
        intro f
        split_ifs
        · rw [← Finset.mul_sum, sum_lists_wordBracket, mul_zero]
        · exact Finset.sum_const_zero
      rw [Finset.sum_congr rfl fun f _ => this f, Finset.sum_const_zero, mul_zero]
    rwa [h0] at hsum
  have key : ∀ {s t : ℝ}, s ∈ Icc (M.lo e) (M.hi e) → t ∈ Icc (M.lo e) (M.hi e) → s ≤ t →
      ∑ w ∈ μ.lists.toFinset, Θ e s w = ∑ w ∈ μ.lists.toFinset, Θ e t w := by
    intro s t hs ht hst
    exact (eq_left_of_hasDerivAt_zero_off_countable
      ((finite_range _).union (finite_range _)).countable
      (hcont.mono (Icc_subset_Icc hs.1 ht.2))
      (fun x hx => hderiv x ⟨⟨hs.1.trans_lt hx.1.1, hx.1.2.trans_le ht.2⟩, hx.2⟩)
      (right_mem_Icc.mpr hst)).symm
  rcases le_total s t with hst | hst
  · exact key hs ht hst
  · exact (key ht hs hst).symm

/-- **Abelianisation of the Wirtinger–KZ system.**  A solution `Θ` of the Wirtinger–KZ system of
the picture of a Morse string link is, along each edge, the variable of the string of the edge
plus commutators: the sum of its coefficients over the words with a given content is that of the
variable. -/
theorem IsWirtingerKZ.sum_lists (hΘ : M.IsWirtingerKZ Θ) (hM : M.IsMorseLike h p) (e : Fin M.c)
    {t : ℝ} (ht : t ∈ Icc (M.lo e) (M.hi e)) (μ : Multiset (Fin m)) :
    ∑ w ∈ μ.lists.toFinset, Θ e t w = ∑ w ∈ μ.lists.toFinset, wordGen (M.strand e) w := by
  induction hn : (e : ℕ) using Nat.strong_induction_on generalizing e t with
  | _ n ih =>
    by_cases he : M.IsFirst e
    · rw [hΘ.sum_lists_eq_of_mem_Icc e μ ht (right_mem_Icc.mpr (hM.lo_lt_hi e).le),
        hΘ.first e he]
    · obtain ⟨f, hf, rfl⟩ := exists_isTip_of_not_isFirst he
      rw [hΘ.sum_lists_eq_of_mem_Icc _ μ ht (hM.tipLevel_mem_Icc_next hf), hΘ.tip f hf,
        hf.strand_next]
      exact ih f (by rw [← hn, hf.val_next]; omega) f (hM.tipLevel_mem_Icc f) rfl

/-- A solution of the Wirtinger–KZ system of the picture of a Morse string link has, along each
edge, the same sum of the coefficients of the words of each length as a variable: `1` in the
length `1`, and `0` otherwise. -/
theorem IsWirtingerKZ.sum_ofFn (hΘ : M.IsWirtingerKZ Θ) (hM : M.IsMorseLike h p) (e : Fin M.c)
    {t : ℝ} (ht : t ∈ Icc (M.lo e) (M.hi e)) (d : ℕ) :
    ∑ u : Fin d → Fin m, Θ e t (List.ofFn u) = if d = 1 then 1 else 0 := by
  rw [sum_ofFn_eq_sum_sym, Finset.sum_congr rfl fun s _ => hΘ.sum_lists hM e ht _,
    ← sum_ofFn_eq_sum_sym, sum_ofFn_wordGen]

/-- A solution of the Wirtinger–KZ system of the picture of a Morse string link has, along each
edge, the linear term of the variable of the string of the edge. -/
theorem IsWirtingerKZ.apply_singleton (hΘ : M.IsWirtingerKZ Θ) (hM : M.IsMorseLike h p)
    (e : Fin M.c) {t : ℝ} (ht : t ∈ Icc (M.lo e) (M.hi e)) (i : Fin m) :
    Θ e t [i] = if i = M.strand e then 1 else 0 := by
  have h1 := hΘ.sum_lists hM e ht {i}
  have h2 : (({i} : Multiset (Fin m)).lists.toFinset) = {[i]} := by
    ext w
    rw [Multiset.mem_toFinset, Multiset.mem_lists_iff, Finset.mem_singleton]
    exact eq_comm.trans Multiset.coe_eq_singleton
  rw [h2, Finset.sum_singleton, Finset.sum_singleton] at h1
  rw [h1, wordGen]
  simp

end StringPicture

end Milnor

end Kontsevich
