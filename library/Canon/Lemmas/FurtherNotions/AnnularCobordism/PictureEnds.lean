/-
The arcs of a picture and their ends.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.PictureMoves

/-!
# The ends of the arcs of a picture

A picture without compact components consists of arcs, and is determined up to isotopy by the ends
of the arcs.  The arcs do not cross: if an arc returns to the upper edge, the arcs that end between
its ends return there too, and the arcs that join the lower edge to the upper one have the same
order at both.

## Main definitions

* `FurtherNotions.AnnularCobordism.Picture.IsArcs`: the arcs of a picture, with their ends.

## Main results

* `FurtherNotions.AnnularCobordism.Picture.IsArcs.exists_isotopy`: pictures with the same ends of arcs
  are isotopic.
* `FurtherNotions.AnnularCobordism.Picture.IsArcs.mem_Ioo_of_mem_Ioo`,
  `FurtherNotions.AnnularCobordism.Picture.IsArcs.lt_of_lt`: arcs do not cross.
-/

open Set Function Filter Topology Metric Manifold
open scoped ContDiff

noncomputable section

namespace FurtherNotions.AnnularCobordism

/-- The points of an arc at the level `0` are its lower ends. -/
theorem IsArc.mem_bot {K : Set ℂ} {e e' : Bool × ℝ} (h : IsArc K e e') (r : ℝ) :
    (⟨r, 0⟩ : ℂ) ∈ K ↔ (false, r) = e ∨ (false, r) = e' := by
  obtain ⟨ε, hε, hc⟩ := h.exists_collar
  exact (hc ⟨r, 0⟩).1 hε

/-- The points of an arc at the level `1` are its upper ends. -/
theorem IsArc.mem_top {K : Set ℂ} {e e' : Bool × ℝ} (h : IsArc K e e') (r : ℝ) :
    (⟨r, 1⟩ : ℂ) ∈ K ↔ (true, r) = e ∨ (true, r) = e' := by
  obtain ⟨ε, hε, hc⟩ := h.exists_collar
  exact (hc ⟨r, 1⟩).2 (sub_lt_self 1 hε)

/-- The collars of finitely many arcs have a common height. -/
theorem exists_common_collar {ι : Type*} [Finite ι] {K : ι → Set ℂ} {e e' : ι → Bool × ℝ}
    (h : ∀ i, IsArc (K i) (e i) (e' i)) : ∃ ε > 0, ε ≤ 1 ∧ ∀ i (p : ℂ),
      (p.im < ε → (p ∈ K i ↔ (false, p.re) = e i ∨ (false, p.re) = e' i)) ∧
        (1 - ε < p.im → (p ∈ K i ↔ (true, p.re) = e i ∨ (true, p.re) = e' i)) := by
  choose ε hε hc using fun i => (h i).exists_collar
  obtain ⟨ε₀, hε₀, hle⟩ := exists_pos_le hε
  refine ⟨min ε₀ 1, by positivity, min_le_right _ _, fun i p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · exact (hc i p).1 (hp.trans_le ((min_le_left _ _).trans (hle i)))
  · exact (hc i p).2 (by linarith [min_le_left ε₀ 1, hle i])

/-- The upper ends become rays with positive argument, the lower ones rays with negative
argument. -/
theorem endAngle_pos_iff (d : Bool × ℝ) : 0 < endAngle d ↔ d.1 = true := by
  obtain ⟨_ | _, r⟩ := d
  · simp only [endAngle, Bool.false_eq_true, if_false, iff_false, not_lt]
    exact (Complex.arg_neg_iff.2 (by norm_num)).le
  · simp only [endAngle, if_true, iff_true]
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (by norm_num)) fun h => ?_
    have := (Complex.arg_eq_zero_iff.1 h.symm).2
    norm_num at this

/-- The order of the rays: the argument of a lower end increases with its radius, that of an upper
end decreases. -/
theorem endAngle_lt {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    endAngle (false, r) < endAngle (false, s) ∧ endAngle (true, s) < endAngle (true, r) := by
  have hl := Real.log_lt_log hr hrs
  have key : ∀ z w : ℂ, z.im ≠ 0 → w.im ≠ 0 → z.im * w.re - z.re * w.im < 0 →
      |z.arg - w.arg| < Real.pi → z.arg < w.arg := fun z w hz hw h1 h2 => by
    have hz0 : z ≠ 0 := fun h => hz (by rw [h, Complex.zero_im])
    have hw0 : w ≠ 0 := fun h => hw (by rw [h, Complex.zero_im])
    by_contra! h3
    have h4 := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 h3) (abs_lt.1 h2).2.le
    rw [Real.sin_sub, Complex.sin_arg, Complex.cos_arg hz0, Complex.sin_arg,
      Complex.cos_arg hw0] at h4
    have h5 : z.im / ‖z‖ * (w.re / ‖w‖) - z.re / ‖z‖ * (w.im / ‖w‖) =
        (z.im * w.re - z.re * w.im) / (‖z‖ * ‖w‖) := by
      field_simp
    rw [h5] at h4
    exact (div_neg_of_neg_of_pos h1 (mul_pos (norm_pos_iff.2 hz0) (norm_pos_iff.2 hw0))).not_ge h4
  have hb : ∀ z w : ℂ, 0 < z.im * w.im → |z.arg - w.arg| < Real.pi := fun z w h => by
    have h1 := Complex.neg_pi_lt_arg z
    have h2 := Complex.neg_pi_lt_arg w
    rcases lt_or_ge z.im 0 with h3 | h3
    · have h4 := Complex.arg_neg_iff.2 h3
      have h5 := Complex.arg_neg_iff.2 (neg_of_mul_pos_right h h3.le)
      rw [abs_lt]
      constructor <;> linarith
    · have h6 : z.im ≠ 0 := left_ne_zero_of_mul h.ne'
      have h4 := Complex.arg_nonneg_iff.2 h3
      have h5 := Complex.arg_nonneg_iff.2 (pos_of_mul_pos_right h h3).le
      have h8 := Complex.arg_lt_pi_iff.2 (Or.inr h6)
      have h9 := Complex.arg_lt_pi_iff.2 (Or.inr (right_ne_zero_of_mul h.ne'))
      rw [abs_lt]
      constructor <;> linarith
  constructor
  · refine key ⟨Real.log r, -1⟩ ⟨Real.log s, -1⟩ (by norm_num) (by norm_num) ?_
      (hb _ _ (by norm_num))
    change -1 * Real.log s - Real.log r * -1 < 0
    linarith
  · refine key ⟨Real.log s, 1⟩ ⟨Real.log r, 1⟩ (by norm_num) (by norm_num) ?_
      (hb _ _ (by norm_num))
    change 1 * Real.log r - Real.log s * 1 < 0
    linarith

namespace Picture

/-- The arcs of a picture, with their ends. -/
structure IsArcs {n m : ℕ} (α : Picture n m) {ι : Type} (K : ι → Set ℂ) (e e' : ι → Bool × ℝ) :
    Prop where
  isArc : ∀ i, IsArc (K i) (e i) (e' i)
  ne : ∀ i, e i ≠ e' i
  disjoint : Pairwise (Disjoint on K)
  iUnion : ⋃ i, K i = α.carrier

namespace IsArcs

variable {n m : ℕ} {α : Picture n m} {ι : Type} {K : ι → Set ℂ} {e e' : ι → Bool × ℝ}

/-- The lower ends of the arcs. -/
theorem bot (h : α.IsArcs K e e') (r : ℝ) :
    (∃ i, (false, r) = e i ∨ (false, r) = e' i) ↔ ∃ k < n, r = k + 1 := by
  obtain ⟨ε, hε, hc⟩ := α.exists_collar
  rw [← show (⟨r, 0⟩ : ℂ) ∈ α.carrier ↔ ∃ k < n, r = k + 1 from (hc ⟨r, 0⟩).1 hε, ← h.iUnion,
    mem_iUnion]
  exact exists_congr fun i => ((h.isArc i).mem_bot r).symm

/-- The upper ends of the arcs. -/
theorem top (h : α.IsArcs K e e') (r : ℝ) :
    (∃ i, (true, r) = e i ∨ (true, r) = e' i) ↔ ∃ k < m, r = k + 1 := by
  obtain ⟨ε, hε, hc⟩ := α.exists_collar
  rw [← show (⟨r, 1⟩ : ℂ) ∈ α.carrier ↔ ∃ k < m, r = k + 1 from
    (hc ⟨r, 1⟩).2 (sub_lt_self 1 hε), ← h.iUnion, mem_iUnion]
  exact exists_congr fun i => ((h.isArc i).mem_top r).symm

/-- Different arcs have different ends. -/
theorem eq_of_end (h : α.IsArcs K e e') {i j : ι} {d : Bool × ℝ} (hi : d = e i ∨ d = e' i)
    (hj : d = e j ∨ d = e' j) : i = j := by
  by_contra hij
  obtain ⟨_ | _, r⟩ := d
  · exact (h.disjoint hij).le_bot ⟨((h.isArc i).mem_bot r).2 hi, ((h.isArc j).mem_bot r).2 hj⟩
  · exact (h.disjoint hij).le_bot ⟨((h.isArc i).mem_top r).2 hi, ((h.isArc j).mem_top r).2 hj⟩

/-- The arcs upside down. -/
theorem flip (h : α.IsArcs K e e') : α.flip.IsArcs (fun i => mirror ⁻¹' K i)
    (fun i => (!(e i).1, (e i).2)) fun i => (!(e' i).1, (e' i).2) where
  isArc i := (h.isArc i).flip
  ne i := fun h1 => h.ne i (Prod.ext (Bool.not_inj (congrArg Prod.fst h1))
    (congrArg Prod.snd h1 :))
  disjoint i j hij := (h.disjoint hij).preimage mirror
  iUnion := by
    rw [← preimage_iUnion, h.iUnion]
    rfl

/-- Pictures with the same ends of arcs are isotopic. -/
theorem exists_isotopy [Finite ι] {β : Picture n m} {L : ι → Set ℂ} (h : α.IsArcs K e e')
    (h' : β.IsArcs L e e') :
    ∃ Θ : ℝ → ℂ → ℂ, IsSupportedFamily halfSlab Θ ∧ Θ 1 '' α.carrier = β.carrier := by
  obtain ⟨Θ, hΘ, hΘK⟩ := exists_isSupportedFamily_arcs h.isArc h'.isArc h.ne h.disjoint h'.disjoint
  refine ⟨Θ, hΘ, ?_⟩
  rw [← h.iUnion, ← h'.iUnion, image_iUnion]
  exact iUnion_congr hΘK

/-- The upper ends of the arcs but one that ends at the radii `a + 1` and `a + 2`. -/
theorem top_ne {m : ℕ} {α : Picture n (m + 2)} (h : α.IsArcs K e e') {i₀ : ι} {a : ℕ}
    (hi : e i₀ = (true, (a : ℝ) + 1)) (hi' : e' i₀ = (true, (a : ℝ) + 2)) (r : ℝ) :
    (∃ i : {i // i ≠ i₀}, (true, r) = e i ∨ (true, r) = e' i) ↔
      ∃ k < m + 2, k ≠ a ∧ k ≠ a + 1 ∧ r = k + 1 := by
  constructor
  · rintro ⟨⟨i, hii⟩, hr⟩
    obtain ⟨k, hk, rfl⟩ := (h.top r).1 ⟨i, hr⟩
    refine ⟨k, hk, fun h1 => hii ?_, fun h1 => hii ?_, rfl⟩
    · exact h.eq_of_end hr (Or.inl (by rw [hi, h1]))
    · refine h.eq_of_end hr (Or.inr (by
        rw [hi', h1]
        push_cast
        ring_nf))
  · rintro ⟨k, hk, h1, h2, rfl⟩
    obtain ⟨i, hr⟩ := (h.top _).2 ⟨k, hk, rfl⟩
    refine ⟨⟨i, ?_⟩, hr⟩
    rintro rfl
    rw [hi, hi', Prod.mk.injEq, Prod.mk.injEq] at hr
    rcases hr with ⟨-, hr⟩ | ⟨-, hr⟩
    · exact h1 (by exact_mod_cast add_right_cancel hr)
    · refine h2 ?_
      have : (k : ℝ) = (a + 1 : ℕ) := by
        push_cast
        linarith
      exact_mod_cast this

/-- The arcs with their ends exchanged where `σ` says so. -/
theorem swap (h : α.IsArcs K e e') (σ : ι → Prop) [DecidablePred σ] :
    α.IsArcs K (fun i => if σ i then e' i else e i) fun i => if σ i then e i else e' i where
  isArc i := by
    split_ifs
    · exact (h.isArc i).symm
    · exact h.isArc i
  ne i := by
    split_ifs
    · exact (h.ne i).symm
    · exact h.ne i
  disjoint := h.disjoint
  iUnion := h.iUnion

/-- Arcs do not cross: if one end of an arc lies between the ends of another one, so does the
other end. -/
theorem endAngle_mem (h : α.IsArcs K e e') {i j : ι} (hij : i ≠ j) {d d' : Bool × ℝ}
    (hd : d = e j ∨ d = e' j) (hd' : d' = e j ∨ d' = e' j)
    (hj : endAngle d ∈ Ioo (min (endAngle (e i)) (endAngle (e' i)))
      (max (endAngle (e i)) (endAngle (e' i)))) :
    endAngle d' ∈ Icc (min (endAngle (e i)) (endAngle (e' i)))
      (max (endAngle (e i)) (endAngle (e' i))) := by
  have hI : ∀ d, endAngle d ∈ Ioc (-Real.pi) Real.pi := fun d =>
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have key : ∀ {d}, d = e j ∨ d = e' j → endAngle d = min (endAngle (e j)) (endAngle (e' j)) ∨
      endAngle d = max (endAngle (e j)) (endAngle (e' j)) := by
    rintro d (rfl | rfl)
    · exact (min_choice _ _).elim (fun h => Or.inl h.symm) fun h => Or.inr (by
        rw [max_eq_left (min_eq_right_iff.1 h)])
    · exact (max_choice _ _).elim (fun h => Or.inl (by
        rw [min_eq_right (max_eq_left_iff.1 h)])) fun h => Or.inr h.symm
  exact (h.isArc i).isRadialLine.mem_Icc_of_mem_Ioo (h.isArc j).isRadialLine
    ((h.disjoint hij).preimage _) (lt_min (hI _).1 (hI _).1) (hj.1.trans hj.2)
    (max_le (hI _).2 (hI _).2) (key hd) (hI d) (key hd') (hI d') hj

/-- If an arc returns to the upper edge, the arcs that end between its ends return there too. -/
theorem mem_Ioo_of_mem_Ioo (h : α.IsArcs K e e') {i j : ι} {r s x : ℝ} (hi : e i = (true, r))
    (hi' : e' i = (true, s)) (hx : x ∈ Ioo r s) (hj : (true, x) = e j ∨ (true, x) = e' j)
    {d : Bool × ℝ} (hd : d = e j ∨ d = e' j) : d.1 = true ∧ d.2 ∈ Ioo r s := by
  have hij : i ≠ j := by
    rintro rfl
    rw [hi, hi', Prod.mk.injEq, Prod.mk.injEq] at hj
    exact hj.elim (fun h => hx.1.ne' h.2) fun h => hx.2.ne h.2
  have hr : 0 < r := (hi ▸ (h.isArc i).radius_pos :)
  have h1 := (endAngle_lt hr hx.1).2
  have h2 := (endAngle_lt (hr.trans hx.1) hx.2).2
  have h3 := h.endAngle_mem hij hj hd
  rw [hi, hi', min_eq_right (h2.trans h1).le, max_eq_left (h2.trans h1).le] at h3
  obtain ⟨h4, h5⟩ := h3 ⟨h2, h1⟩
  have hy : 0 < d.2 := hd.elim (fun h6 => h6 ▸ (h.isArc j).radius_pos)
    fun h6 => h6 ▸ (h.isArc j).symm.radius_pos
  obtain ⟨b, y⟩ := d
  obtain rfl : b = true := (endAngle_pos_iff (b, y)).1
    (((endAngle_pos_iff (true, s)).2 rfl).trans_le h4)
  refine ⟨rfl, lt_of_le_of_ne ?_ ?_, lt_of_le_of_ne ?_ ?_⟩
  · exact not_lt.1 fun h6 => (endAngle_lt hy h6).2.not_ge h5
  · rintro rfl
    exact hij (h.eq_of_end (Or.inl hi.symm) hd)
  · exact not_lt.1 fun h6 => (endAngle_lt (hr.trans (hx.1.trans hx.2)) h6).2.not_ge h4
  · rintro rfl
    exact hij (h.eq_of_end (Or.inr hi'.symm) hd)

/-- The arcs that join the lower edge to the upper one have the same order at both. -/
theorem lt_of_lt (h : α.IsArcs K e e') {i j : ι} {r s x y : ℝ} (hi : e i = (false, r))
    (hi' : e' i = (true, s)) (hj : e j = (false, x)) (hj' : e' j = (true, y)) (hrx : r < x) :
    s < y := by
  have hij : i ≠ j := by
    rintro rfl
    rw [hi, Prod.mk.injEq] at hj
    exact hrx.ne hj.2
  have hr : 0 < r := (hi ▸ (h.isArc i).radius_pos :)
  have hy : 0 < y := (hj' ▸ (h.isArc j).symm.radius_pos :)
  have h1 := (endAngle_pos_iff (true, s)).2 rfl
  have h2 := not_lt.1 ((endAngle_pos_iff (false, r)).not.2 Bool.false_ne_true)
  have h3 := not_lt.1 ((endAngle_pos_iff (false, x)).not.2 Bool.false_ne_true)
  have h4 := h.endAngle_mem hij (Or.inl hj.symm) (Or.inr hj'.symm)
  rw [hi, hi', min_eq_left (h2.trans h1.le), max_eq_right (h2.trans h1.le)] at h4
  refine lt_of_le_of_ne (not_lt.1 fun h5 => ?_) ?_
  · exact (endAngle_lt hy h5).2.not_ge (h4 ⟨(endAngle_lt hr hrx).1, h3.trans_lt h1⟩).2
  · rintro rfl
    exact hij (h.eq_of_end (Or.inr hi'.symm) (Or.inr hj'.symm))

end IsArcs

end Picture

end FurtherNotions.AnnularCobordism
