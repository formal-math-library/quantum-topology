/-
The edges of the picture of a Morse string link: critical points, first and last edges of the
strings.
-/
import Canon.Lemmas.Kontsevich.Milnor.FormBound

/-!
# The edges of the picture of a Morse string link

Combinatorics of the edges of a string picture (`Kontsevich.Milnor.StringPicture`) with the
properties of the picture of a Morse string link (`StringPicture.IsMorseLike`), continuing the
first section of `Canon.Lemmas.Kontsevich.Milnor.FormBound`.  The lower end of an edge is a
minimum or the bottom end of a string, its upper end is a maximum or the top end of a string;
every string has exactly one first edge and exactly one last edge.  The statements on ends are
phrased as identities between sums over the edges, the form in which they are used.

## Main results

* `StringPicture.sum_ite_isFirst`: the edges that are not first are the edges after the critical
  points.
* `StringPicture.IsMorseLike.sum_eq_sum_isTip_down`,
  `StringPicture.IsMorseLike.sum_eq_sum_isTip_up`: a sum over the edges, sorted by the critical
  point or the face at the lower end, respectively the upper end, of each edge.
* `StringPicture.IsMorseLike.sum_isFirst`, `StringPicture.IsMorseLike.sum_not_isTip`: a sum over
  the first edges, respectively the last edges, is a sum over the strings.
* `StringPicture.IsMorseLike.lo_pos_of_isTip`, `StringPicture.IsMorseLike.hi_lt_of_not_isFirst`:
  only the last edges reach the bottom of the box and only the first edges reach the top.
-/

open Set

namespace Kontsevich

namespace Milnor

open Invariance

namespace StringPicture

variable {m : ℕ} {M : StringPicture m}

/-- The coefficient of `dt` in `d log (z_e - z_f)` is symmetric in the two edges. -/
theorem form_swap (M : StringPicture m) (e f : Fin M.c) (t : ℝ) :
    M.form (f, e) t = M.form (e, f) t := by
  simp only [Picture.form]
  rw [← neg_sub (deriv (M.pos e) t), ← neg_sub (M.pos e t), neg_div_neg_eq]

/-- The level of a critical point at the end of a descending edge is the lower end of the
edge. -/
theorem tipLevel_eq_lo (M : StringPicture m) {e : Fin M.c} (hu : M.up e = false) :
    M.tipLevel e = M.lo e := by
  simp [tipLevel, Picture.tipLevel, hu]

/-- The level of a critical point at the end of an ascending edge is the upper end of the
edge. -/
theorem tipLevel_eq_hi (M : StringPicture m) {e : Fin M.c} (hu : M.up e = true) :
    M.tipLevel e = M.hi e := by
  simp [tipLevel, Picture.tipLevel, hu]

/-- The edge after a critical point is not the first edge of its string. -/
theorem IsTip.not_isFirst_next {e : Fin M.c} (he : M.IsTip e) : ¬ M.IsFirst (M.next e) :=
  fun hf => hf e he.val_next.symm he.strand_next.symm

open Classical in
/-- The edges that are not the first edge of their string are the edges after the critical
points: a sum over the former is a sum over the critical points. -/
theorem sum_ite_isFirst (M : StringPicture m) (F : Fin M.c → ℂ) :
    ∑ e, (if M.IsFirst e then 0 else F e) = ∑ e, (if M.IsTip e then F (M.next e) else 0) := by
  have h0 : ∀ e, (if M.IsFirst e then 0 else F e) = if ¬ M.IsFirst e then F e else 0 :=
    fun e => (ite_not _ _ _).symm
  rw [Finset.sum_congr rfl fun e _ => h0 e, ← Finset.sum_filter, ← Finset.sum_filter]
  symm
  refine Finset.sum_nbij M.next ?_ ?_ ?_ (fun _ _ => rfl)
  · intro e he
    rw [Finset.mem_filter] at he ⊢
    exact ⟨Finset.mem_univ _, he.2.not_isFirst_next⟩
  · intro e he e' he' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at he he'
    have := congrArg Fin.val h
    rw [he.val_next, he'.val_next] at this
    exact Fin.ext (by omega)
  · intro e he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at he
    obtain ⟨f, hf, hfe⟩ := exists_isTip_of_not_isFirst he
    exact ⟨f, by simpa using hf, hfe⟩

namespace IsMorseLike

variable {h : ℝ} {p : Fin m → ℂ}

/-- An ascending edge is not the first edge of its string. -/
theorem not_isFirst_of_up (hM : M.IsMorseLike h p) {e : Fin M.c} (he : M.up e = true) :
    ¬ M.IsFirst e := fun hf => by
  have := (hM.first e hf).1
  rw [he] at this
  cases this

/-- The two edges at a critical point have opposite signs. -/
theorem dir_next (hM : M.IsMorseLike h p) {e : Fin M.c} (he : M.IsTip e) :
    M.dir (M.next e) = -M.dir e := by
  simp only [dir, hM.up_next e he]
  cases M.up e <;> simp

open Classical in
/-- The lower end of every edge is a minimum, shared with one other edge, or the bottom end of a
string: a sum over the edges is the sum over the minima of the two terms of their edges, plus
the sum over the last edges. -/
theorem sum_eq_sum_isTip_down (hM : M.IsMorseLike h p) (F : Fin M.c → ℂ) :
    ∑ e, F e = ∑ e, (if M.IsTip e ∧ M.up e = false then F e + F (M.next e) else 0) +
      ∑ e, (if M.IsTip e then 0 else F e) := by
  have h1 := sum_ite_isFirst M fun e => if M.up e = true then F e else 0
  have h2 : ∑ e, (if M.IsTip e ∧ M.up e = false then F e + F (M.next e) else 0) =
      ∑ e, (if M.IsTip e ∧ M.up e = false then F e else 0) +
        ∑ e, (if M.IsTip e then (if M.up (M.next e) = true then F (M.next e) else 0)
          else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : M.IsTip e
    · rw [hM.up_next e he]
      cases hu : M.up e <;> simp [he]
    · simp [he]
  rw [h2, ← h1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hu : M.up e = true
  · simp [hu, hM.isTip_of_up hu, hM.not_isFirst_of_up hu]
  · rw [Bool.not_eq_true] at hu
    by_cases he : M.IsTip e <;> simp [hu, he]

open Classical in
/-- The upper end of every edge is a maximum, shared with one other edge, or the top end of a
string: a sum over the edges is the sum over the maxima of the two terms of their edges, plus
the sum over the first edges. -/
theorem sum_eq_sum_isTip_up (hM : M.IsMorseLike h p) (F : Fin M.c → ℂ) :
    ∑ e, F e = ∑ e, (if M.IsTip e ∧ M.up e = true then F e + F (M.next e) else 0) +
      ∑ e, (if M.IsFirst e then F e else 0) := by
  have h1 := sum_ite_isFirst M fun e => if M.up e = false then F e else 0
  have h2 : ∑ e, (if M.IsTip e ∧ M.up e = true then F e + F (M.next e) else 0) =
      ∑ e, (if M.IsTip e ∧ M.up e = true then F e else 0) +
        ∑ e, (if M.IsTip e then (if M.up (M.next e) = false then F (M.next e) else 0)
          else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : M.IsTip e
    · rw [hM.up_next e he]
      cases hu : M.up e <;> simp [he]
    · simp [he]
  rw [h2, ← h1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hu : M.up e = true
  · simp [hu, hM.isTip_of_up hu, hM.not_isFirst_of_up hu]
  · rw [Bool.not_eq_true] at hu
    by_cases he : M.IsFirst e <;> simp [hu, he]

/-- The level of a critical point is a height of the closed interval of its first edge. -/
theorem tipLevel_mem_Icc (hM : M.IsMorseLike h p) (e : Fin M.c) :
    M.tipLevel e ∈ Icc (M.lo e) (M.hi e) := by
  cases hu : M.up e
  · rw [tipLevel_eq_lo M hu]
    exact left_mem_Icc.mpr (hM.lo_lt_hi e).le
  · rw [tipLevel_eq_hi M hu]
    exact right_mem_Icc.mpr (hM.lo_lt_hi e).le

/-- The level of a critical point is a height of the closed interval of its second edge. -/
theorem tipLevel_mem_Icc_next (hM : M.IsMorseLike h p) {e : Fin M.c} (he : M.IsTip e) :
    M.tipLevel e ∈ Icc (M.lo (M.next e)) (M.hi (M.next e)) := by
  cases hu : M.up e
  · rw [tipLevel_eq_lo M hu, ← hM.lo_next e he hu]
    exact left_mem_Icc.mpr (hM.lo_lt_hi _).le
  · rw [tipLevel_eq_hi M hu, ← hM.hi_next e he hu]
    exact right_mem_Icc.mpr (hM.lo_lt_hi _).le

/-- An edge that ends at a critical point stays strictly above the bottom of the box. -/
theorem lo_pos_of_isTip (hM : M.IsMorseLike h p) {e : Fin M.c} (he : M.IsTip e) :
    0 < M.lo e := by
  cases hu : M.up e
  · have := (hM.tipLevel_mem e he).1
    rwa [tipLevel_eq_lo M hu] at this
  · obtain ⟨f, hf, rfl⟩ := exists_isTip_of_not_isFirst (hM.not_isFirst_of_up hu)
    have hf' : M.up f = false := by
      have := hM.up_next f hf
      rw [hu] at this
      simpa using this.symm
    rw [hM.lo_next f hf hf', ← tipLevel_eq_lo M hf']
    exact (hM.tipLevel_mem f hf).1

/-- An edge that is not the first edge of its string stays strictly below the top of the
box. -/
theorem hi_lt_of_not_isFirst (hM : M.IsMorseLike h p) {e : Fin M.c} (he : ¬ M.IsFirst e) :
    M.hi e < h := by
  obtain ⟨f, hf, rfl⟩ := exists_isTip_of_not_isFirst he
  cases hu : M.up f
  · have hn : M.up (M.next f) = true := by
      rw [hM.up_next f hf, hu]
      rfl
    rw [← tipLevel_eq_hi M hn]
    exact (hM.tipLevel_mem _ (hM.isTip_of_up hn)).2
  · rw [hM.hi_next f hf hu, ← tipLevel_eq_hi M hu]
    exact (hM.tipLevel_mem f hf).2

/-- Every string has a first edge. -/
theorem exists_isFirst (hM : M.IsMorseLike h p) (i : Fin m) :
    ∃ e, M.IsFirst e ∧ M.strand e = i := by
  classical
  obtain ⟨e0, he0⟩ := hM.strand_surj i
  set s : Finset (Fin M.c) := Finset.univ.filter fun e => M.strand e = i with hs
  have hne : s.Nonempty := ⟨e0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he0⟩⟩
  have hmem : M.strand (s.min' hne) = i := (Finset.mem_filter.mp (s.min'_mem hne)).2
  refine ⟨s.min' hne, fun f hf hsf => ?_, hmem⟩
  have hle := s.min'_le f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsf.trans hmem⟩)
  rw [Fin.le_def] at hle
  omega

/-- Every string has a last edge. -/
theorem exists_not_isTip (hM : M.IsMorseLike h p) (i : Fin m) :
    ∃ e, ¬ M.IsTip e ∧ M.strand e = i := by
  classical
  obtain ⟨e0, he0⟩ := hM.strand_surj i
  set s : Finset (Fin M.c) := Finset.univ.filter fun e => M.strand e = i with hs
  have hne : s.Nonempty := ⟨e0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he0⟩⟩
  have hmem : M.strand (s.max' hne) = i := (Finset.mem_filter.mp (s.max'_mem hne)).2
  refine ⟨s.max' hne, ?_, hmem⟩
  rintro ⟨hc, hsf⟩
  have hle := s.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsf.trans hmem⟩)
  rw [Fin.le_def] at hle
  simp at hle

open Classical in
/-- Every string has exactly one first edge: a sum over the first edges of a function of the
string is the sum over the strings. -/
theorem sum_isFirst (hM : M.IsMorseLike h p) (G : Fin m → ℂ) :
    ∑ e, (if M.IsFirst e then G (M.strand e) else 0) = ∑ i, G i := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij M.strand (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro e he e' he' hs
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at he he'
    by_contra hne
    exact hM.strand_ne_of_isFirst he he' hne hs
  · intro i _
    obtain ⟨e, he, hei⟩ := hM.exists_isFirst i
    exact ⟨e, by simpa using he, hei⟩

open Classical in
/-- Every string has exactly one last edge: a sum over the last edges of a function of the
string is the sum over the strings. -/
theorem sum_not_isTip (hM : M.IsMorseLike h p) (G : Fin m → ℂ) :
    ∑ e, (if M.IsTip e then 0 else G (M.strand e)) = ∑ i, G i := by
  have h0 : ∀ e, (if M.IsTip e then 0 else G (M.strand e)) =
      if ¬ M.IsTip e then G (M.strand e) else 0 := fun e => (ite_not _ _ _).symm
  rw [Finset.sum_congr rfl fun e _ => h0 e, ← Finset.sum_filter]
  refine Finset.sum_nbij M.strand (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro e he e' he' hs
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at he he'
    by_contra hne
    exact hM.strand_ne_of_not_isTip he he' hne hs
  · intro i _
    obtain ⟨e, he, hei⟩ := hM.exists_not_isTip i
    exact ⟨e, by simpa using he, hei⟩

end IsMorseLike

end StringPicture

end Milnor

end Kontsevich
