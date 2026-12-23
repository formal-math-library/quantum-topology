/-
The parameters of the double points of a long curve and the prohibited parameters.
-/
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Topology.Order.OrderClosed

/-!
# Prohibited parameters of a chord diagram on the line

The chords of a long chord diagram join `L i < R i`, and are numbered by their left ends.  In a
descending diagram the interval before a left end, back to the preceding chord end, carries no
crossing, and neither do small neighbourhoods of the chord ends and of infinity.  These parameters
make up the prohibited set; its part up to the first `j` chords is the parameter set of the tree
that is built chord by chord.

## Main definitions

* `Descending.ChordTimes k`: the ends of `k` chords.
* `Descending.ChordTimes.prev`: the chord end, or `-M`, before a left end.
* `Descending.ChordTimes.prohibited`: the prohibited parameters with margin `η`.
* `Descending.ChordTimes.built`: the part built from the first `j` chords.
-/

open Set

namespace Descending

/-- The parameters `L i < R i` of the ends of `k` chords on the line, all different, with the
chords numbered by their left ends. -/
structure ChordTimes (k : ℕ) where
  /-- The left ends. -/
  L : Fin k → ℝ
  /-- The right ends. -/
  R : Fin k → ℝ
  /-- A left end is to the left. -/
  lt : ∀ i, L i < R i
  /-- The chords are numbered by their left ends. -/
  mono : StrictMono L
  /-- A right end is not a left end. -/
  R_ne_L : ∀ i j, R i ≠ L j
  /-- The right ends are different. -/
  R_injective : Function.Injective R

namespace ChordTimes

variable {k : ℕ} (τ : ChordTimes k)

/-- All chord ends lie strictly between `-M` and `M`. -/
def Within (M : ℝ) : Prop :=
  0 < M ∧ ∀ i, -M < τ.L i ∧ τ.R i < M

/-- The chord ends. -/
noncomputable def ends : Finset ℝ :=
  Finset.univ.image τ.L ∪ Finset.univ.image τ.R

/-- The chord ends are the left and the right ends. -/
theorem mem_ends {t : ℝ} : t ∈ τ.ends ↔ ∃ i, t = τ.L i ∨ t = τ.R i := by
  classical
  simp [ends, eq_comm, exists_or]

variable {τ} in
/-- Ends within `M` are within every larger bound. -/
theorem Within.mono {M M' : ℝ} (h : τ.Within M) (hM : M ≤ M') : τ.Within M' :=
  ⟨h.1.trans_le hM, fun i => ⟨by linarith [(h.2 i).1], (h.2 i).2.trans_le hM⟩⟩

variable {τ} in
/-- Each end of chords within `M` lies in `(-M, M)`. -/
theorem Within.mem_Ioo {M : ℝ} (h : τ.Within M) {t : ℝ} (ht : t ∈ τ.ends) :
    t ∈ Ioo (-M) M := by
  obtain ⟨i, rfl | rfl⟩ := τ.mem_ends.1 ht
  · exact ⟨(h.2 i).1, (τ.lt i).trans (h.2 i).2⟩
  · exact ⟨(h.2 i).1.trans (τ.lt i), (h.2 i).2⟩

/-- The largest of `-M` and the chord ends before the left end of the chord `i`. -/
noncomputable def prev (M : ℝ) (i : Fin k) : ℝ :=
  (insert (-M) (τ.ends.filter (· < τ.L i))).max' (Finset.insert_nonempty _ _)

/-- The point before a left end lies strictly before it. -/
theorem prev_lt {M : ℝ} (h : τ.Within M) (i : Fin k) : τ.prev M i < τ.L i := by
  refine (Finset.max'_lt_iff _ _).2 fun t ht => ?_
  rcases Finset.mem_insert.1 ht with rfl | ht
  · exact (h.2 i).1
  · exact (Finset.mem_filter.1 ht).2

/-- The point before a left end is at least `-M`. -/
theorem neg_le_prev (M : ℝ) (i : Fin k) : -M ≤ τ.prev M i :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

/-- No chord end lies between `prev` and the left end. -/
theorem le_prev {M : ℝ} {i : Fin k} {t : ℝ} (ht : t ∈ τ.ends) (hti : t < τ.L i) :
    t ≤ τ.prev M i :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨ht, hti⟩))

/-- The point before a left end is `-M` or an earlier end. -/
theorem prev_eq_or (M : ℝ) (i : Fin k) :
    τ.prev M i = -M ∨ τ.prev M i ∈ τ.ends ∧ τ.prev M i < τ.L i := by
  have h := Finset.max'_mem (insert (-M) (τ.ends.filter (· < τ.L i))) (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.1 h with h | h
  · exact Or.inl h
  · exact Or.inr (Finset.mem_filter.1 h)

/-- The interval before a left end starts at `-M` or at an end of an earlier chord. -/
theorem prev_eq_or_exists_lt (M : ℝ) (i : Fin k) :
    τ.prev M i = -M ∨ ∃ j < i, τ.prev M i = τ.L j ∨ τ.prev M i = τ.R j := by
  refine (τ.prev_eq_or M i).imp_right fun ⟨h, hlt⟩ => ?_
  obtain ⟨j, hj⟩ := τ.mem_ends.1 h
  refine ⟨j, τ.mono.lt_iff_lt.1 ?_, hj⟩
  rcases hj with hj | hj
  · rwa [← hj]
  · exact (τ.lt j).trans (hj ▸ hlt)

/-- The prohibited parameters with margin `η`: those within `η` of infinity, of the interval
before a left end, or of a right end. -/
def prohibited (M η : ℝ) : Set ℝ :=
  {t | t ≤ -M + η ∨ M - η ≤ t ∨
    ∃ i, t ∈ Icc (τ.prev M i - η) (τ.L i + η) ∨ t ∈ Icc (τ.R i - η) (τ.R i + η)}

/-- The prohibited set grows with the margin. -/
theorem prohibited_mono {M η η' : ℝ} (h : η' ≤ η) :
    τ.prohibited M η' ⊆ τ.prohibited M η := by
  rintro t (ht | ht | ⟨i, ht | ht⟩)
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr ⟨i, Or.inl ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩)
  · exact Or.inr (Or.inr ⟨i, Or.inr ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩)

/-- Moving infinity outwards only shrinks the prohibited set. -/
theorem prohibited_anti {M M' η : ℝ} (hM : M ≤ M') (hη : 0 ≤ η) :
    τ.prohibited M' η ⊆ τ.prohibited M η := by
  rintro t (ht | ht | ⟨i, ht | ht⟩)
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · rcases le_or_gt t (-M + η) with h | h
    · exact Or.inl h
    refine Or.inr (Or.inr ⟨i, Or.inl ⟨?_, ht.2⟩⟩)
    rcases τ.prev_eq_or M i with h' | ⟨h', hlt⟩
    · rw [h']
      linarith
    · linarith [ht.1, τ.le_prev (M := M') h' hlt]
  · exact Or.inr (Or.inr ⟨i, Or.inr ht⟩)

/-- The parameters of the tree built from the first `j` chords, with stubs of length `ρ`: those
up to `-M`, the intervals before the left ends continued by `ρ`, and the stubs at the right
ends. -/
def built (M ρ : ℝ) (j : ℕ) : Set ℝ :=
  {t | t ≤ -M ∨ ∃ i : Fin k, (i : ℕ) < j ∧
    (t ∈ Icc (τ.prev M i) (τ.L i + ρ) ∨ t ∈ Icc (τ.R i - ρ) (τ.R i + ρ))}

/-- With no chord built the parameters are those up to `-M`. -/
theorem built_zero (M ρ : ℝ) : τ.built M ρ 0 = Iic (-M) := by
  ext t
  simp [built]

/-- One more chord adds its interval and its stub. -/
theorem built_succ (M ρ : ℝ) (i : Fin k) :
    τ.built M ρ (i + 1) = τ.built M ρ i ∪
      (Icc (τ.prev M i) (τ.L i + ρ) ∪ Icc (τ.R i - ρ) (τ.R i + ρ)) := by
  ext t
  constructor
  · rintro (h | ⟨j, hj, h⟩)
    · exact Or.inl (Or.inl h)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · exact Or.inl (Or.inr ⟨j, hj, h⟩)
      · obtain rfl := Fin.ext hj
        exact Or.inr h
  · rintro ((h | ⟨j, hj, h⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, h⟩
    · exact Or.inr ⟨i, Nat.lt_succ_self _, h⟩

/-- The parameters of the tree form a closed set. -/
theorem isClosed_built (M ρ : ℝ) (j : ℕ) : IsClosed (τ.built M ρ j) := by
  have h : τ.built M ρ j = Iic (-M) ∪ ⋃ i ∈ {i : Fin k | (i : ℕ) < j},
      (Icc (τ.prev M i) (τ.L i + ρ) ∪ Icc (τ.R i - ρ) (τ.R i + ρ)) := by
    ext t
    simp [built]
  rw [h]
  exact isClosed_Iic.union
    ((Set.toFinite _).isClosed_biUnion fun i _ => isClosed_Icc.union isClosed_Icc)

/-- With stubs no longer than the margin the tree lies in the prohibited set. -/
theorem built_subset_prohibited {M ρ η : ℝ} (hη : 0 ≤ η) (h : ρ ≤ η) (j : ℕ) :
    τ.built M ρ j ⊆ τ.prohibited M η := by
  rintro t (ht | ⟨i, -, ht | ht⟩)
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inr ⟨i, Or.inl ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩)
  · exact Or.inr (Or.inr ⟨i, Or.inr ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩)

/-- `δ` separates the chord ends from one another and from `±M`. -/
def IsGap (M δ : ℝ) : Prop :=
  0 < δ ∧ ∀ a ∈ insert (-M) (insert M τ.ends), ∀ b ∈ insert (-M) (insert M τ.ends),
    a < b → a + δ ≤ b

/-- Some positive `δ` separates the chord ends and `±M`. -/
theorem exists_isGap (M : ℝ) : ∃ δ, τ.IsGap M δ := by
  classical
  set S := insert (-M) (insert M τ.ends)
  set T := insert (1 : ℝ) (((S ×ˢ S).filter fun x => x.1 < x.2).image fun x => x.2 - x.1)
  refine ⟨T.min' (Finset.insert_nonempty _ _), (Finset.lt_min'_iff _ _).2 fun x hx => ?_,
    fun a ha b hb hab => ?_⟩
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · exact one_pos
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact sub_pos.2 (Finset.mem_filter.1 hy).2
  · have h : T.min' (Finset.insert_nonempty _ _) ≤ b - a := Finset.min'_le _ _
      (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(a, b),
        Finset.mem_filter.2 ⟨Finset.mk_mem_product ha hb, hab⟩, rfl⟩))
    linarith

variable {τ} {M δ : ℝ}

/-- The interval before a left end is at least `δ` long. -/
theorem IsGap.prev_add_le (h : τ.IsGap M δ) (hM : τ.Within M) (i : Fin k) :
    τ.prev M i + δ ≤ τ.L i := by
  refine h.2 _ ?_ _ ?_ (τ.prev_lt hM i)
  · rcases τ.prev_eq_or M i with h' | h' <;> simp [h']
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (τ.mem_ends.2 ⟨i, Or.inl rfl⟩))

/-- Two different ends are at least `δ` apart. -/
theorem IsGap.add_le (h : τ.IsGap M δ) {a b : ℝ} (ha : a ∈ τ.ends) (hb : b ∈ τ.ends)
    (hab : a < b) : a + δ ≤ b :=
  h.2 a (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha)) b
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hb)) hab

/-- A chord end outside a left end and the interval before it is at distance at least `δ` from
that interval. -/
theorem IsGap.dist_prev (h : τ.IsGap M δ) {i : Fin k} {t : ℝ} (ht : t ∈ τ.ends)
    (hne : t ≠ τ.L i) : t ≤ τ.prev M i ∨ τ.L i + δ ≤ t := by
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact Or.inl (τ.le_prev ht h')
  · exact Or.inr (h.add_le (τ.mem_ends.2 ⟨i, Or.inl rfl⟩) ht h')

/-- The ends stay `δ` away from `±M`. -/
theorem IsGap.mem_bounds (h : τ.IsGap M δ) (hM : τ.Within M) {t : ℝ} (ht : t ∈ τ.ends) :
    -M + δ ≤ t ∧ t + δ ≤ M :=
  ⟨h.2 _ (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht))
      (hM.mem_Ioo ht).1,
    h.2 _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)) _
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (hM.mem_Ioo ht).2⟩

end ChordTimes

end Descending
