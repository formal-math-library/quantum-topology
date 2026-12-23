/-
A further strand can be added to a string link map along any path in its complement.
-/
import Canon.Published2.StringLinkMap
import Mathlib.Topology.Homotopy.Path

/-!
# Adding a strand to a string link map

A path in the complement of the strands can be added as a further strand, if only its end points lie
on the two ends of the cylinder.  Any other path can first be pushed off the two ends.
-/

open Set unitInterval
open DiscStringLink (LinkHomotopic)

noncomputable section

namespace Published2.StringLinkMap

variable {n : ℕ} {q : Fin (n + 1) → ℂ} (k : Fin (n + 1))
  (γ : StringLinkMap fun j => q (k.succAbove j)) (l : Path ((q k, 0) : ℂ × ℝ) (q k, 1))
  (hl : ∀ t, l t ∈ γ.complement)

/-- The string link map obtained by adding the path `l` in the complement of `γ` as the `k`-th
strand. -/
def insert (hh : ∀ t, t ≠ 0 → t ≠ 1 → (l t).2 ∈ Ioo (0 : ℝ) 1) : StringLinkMap q where
  strand := k.insertNth (α := fun i => Path ((q i, 0) : ℂ × ℝ) (q i, 1)) l γ.strand
  norm_le := (Fin.forall_iff_succAbove k).2 ⟨fun t => by
    rw [Fin.insertNth_apply_same]
    exact mem_closedBall_zero_iff.1 (hl t).1.1, fun j t => by
    rw [Fin.insertNth_apply_succAbove]
    exact γ.norm_le j t⟩
  height_mem := (Fin.forall_iff_succAbove k).2 ⟨fun t => by
    rw [Fin.insertNth_apply_same]
    exact hh t, fun j t => by
    rw [Fin.insertNth_apply_succAbove]
    exact γ.height_mem j t⟩
  disjoint := by
    have hd (j : Fin n) : Disjoint (range l) (range (γ.strand j)) := disjoint_left.2 <| by
      rintro _ ⟨t, rfl⟩ ht
      exact (hl t).2 (mem_iUnion.2 ⟨j, ht⟩)
    intro i j hij
    rcases Fin.eq_self_or_eq_succAbove k i with hi | ⟨i', rfl⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove k j with hj | ⟨j', rfl⟩
    · exact (hij (hi.trans hj.symm)).elim
    · rw [hi, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      exact hd j'
    · rw [hj, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      exact (hd i').symm
    · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      exact γ.disjoint fun h => hij (congrArg k.succAbove h)

@[simp]
theorem insert_strand_self (hh) : (insert k γ l hl hh).strand k = l :=
  Fin.insertNth_apply_same (α := fun i => Path ((q i, 0) : ℂ × ℝ) (q i, 1)) k l γ.strand

@[simp]
theorem insert_strand_succAbove (hh) (j : Fin n) :
    (insert k γ l hl hh).strand (k.succAbove j) = γ.strand j :=
  Fin.insertNth_apply_succAbove (α := fun i => Path ((q i, 0) : ℂ × ℝ) (q i, 1)) k l γ.strand j

/-- Paths that are homotopic in the complement complete the strands to link-homotopic families. -/
theorem linkHomotopic_insertNth {l l' : Path ((q k, 0) : ℂ × ℝ) (q k, 1)} (F : l.Homotopy l')
    (hF : ∀ w, F w ∈ γ.complement) :
    LinkHomotopic q
      (fun i => (k.insertNth (α := fun i => Path ((q i, 0) : ℂ × ℝ) (q i, 1)) l γ.strand i).extend)
      fun i =>
        (k.insertNth (α := fun i => Path ((q i, 0) : ℂ × ℝ) (q i, 1)) l' γ.strand i).extend := by
  let π (s : ℝ) : I := projIcc 0 1 zero_le_one s
  have hπ : Continuous π := continuous_projIcc
  let H : Fin (n + 1) → ℝ × ℝ → ℂ × ℝ := k.insertNth (α := fun _ => ℝ × ℝ → ℂ × ℝ)
    (fun w => F (π w.1, π w.2)) fun j w => γ.strand j (π w.2)
  have hk : H k = fun w => F (π w.1, π w.2) := Fin.insertNth_apply_same ..
  have hj (j : Fin n) : H (k.succAbove j) = fun w => γ.strand j (π w.2) :=
    Fin.insertNth_apply_succAbove ..
  have hd (j : Fin n) (t s s' : ℝ) : H k (t, s) ≠ H (k.succAbove j) (t, s') := by
    rw [hk, hj]
    exact fun h => (hF _).2 (mem_iUnion.2 ⟨j, _, h.symm⟩)
  refine ⟨H, (Fin.forall_iff_succAbove k).2 ⟨?_, fun j => ?_⟩,
    (Fin.forall_iff_succAbove k).2 ⟨fun t _ s _ => ?_, fun j t _ s _ => ?_⟩,
    (Fin.forall_iff_succAbove k).2 ⟨fun t _ => ?_, fun j t _ => ?_⟩,
    (Fin.forall_iff_succAbove k).2 ⟨fun s _ => ?_, fun j s _ => ?_⟩,
    fun t _ i j hij s _ s' _ => ?_⟩
  · rw [hk]
    exact (F.continuous.comp (by fun_prop)).continuousOn
  · rw [hj]
    exact ((γ.strand j).continuous.comp (by fun_prop)).continuousOn
  · rw [hk]
    exact (hF _).1
  · rw [hj]
    exact γ.strand_mem_cylinder j _
  · simp [hk, π]
  · simp [hj, π]
  · simp only [hk, Fin.insertNth_apply_same, π, projIcc_left, projIcc_right]
    exact ⟨F.apply_zero _, F.apply_one _⟩
  · simp only [hj, Fin.insertNth_apply_succAbove]
    exact ⟨rfl, rfl⟩
  · rcases Fin.eq_self_or_eq_succAbove k i with hi | ⟨i', rfl⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove k j with hj' | ⟨j', rfl⟩
    · exact (hij (hi.trans hj'.symm)).elim
    · rw [hi]
      exact hd j' t s s'
    · rw [hj']
      exact (hd i' t s' s).symm
    · rw [hj, hj]
      exact γ.strand_ne (fun h => hij (congrArg k.succAbove h)) _ _

include hl in
/-- A path in the complement can be pushed off the two ends of the cylinder: the family of strands
that it completes is link-homotopic to a string link map with the given other strands. -/
theorem exists_linkHomotopic_insertNth :
    ∃ δ : StringLinkMap q, (∀ j, δ.strand (k.succAbove j) = γ.strand j) ∧
      LinkHomotopic q (fun i => (δ.strand i).extend) fun i =>
        (k.insertNth (α := fun i => Path ((q i, 0) : ℂ × ℝ) (q i, 1)) l γ.strand i).extend := by
  have hd : Disjoint (range l) (⋃ i, range (γ.strand i)) := disjoint_left.2 <| by
    rintro _ ⟨t, rfl⟩ ht
    exact (hl t).2 ht
  obtain ⟨δ, hδ, hd⟩ := hd.exists_thickenings (isCompact_range l.continuous)
    (isCompact_iUnion fun i => isCompact_range (γ.strand i).continuous).isClosed
  obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min hδ one_pos)
  obtain ⟨hεδ, hε1⟩ := lt_min_iff.1 hε'
  -- at the time `τ` the height `h` of the path at the time `t` is `(1 - τ ε) h + τ ε t`
  let S (w : I × I) : ℂ × ℝ := ((l w.2).1, (1 - w.1 * ε) * (l w.2).2 + w.1 * ε * w.2)
  have hS (w : I × I) : S w ∈ γ.complement := by
    have h0 : 0 ≤ w.1 * ε := mul_nonneg w.1.2.1 hε.le
    have h1 : w.1 * ε ≤ ε := mul_le_of_le_one_left hε.le w.1.2.2
    have hh := (hl w.2).1.2
    refine ⟨⟨(hl w.2).1.1, ?_, ?_⟩, fun h => disjoint_left.1 hd (Metric.mem_thickening_iff.2
      ⟨l w.2, ⟨w.2, rfl⟩, ?_⟩) (Metric.self_subset_thickening hδ _ h)⟩
    · exact add_nonneg (mul_nonneg (by linarith) hh.1) (mul_nonneg h0 w.2.2.1)
    · change (1 - w.1 * ε) * (l w.2).2 + w.1 * ε * w.2 ≤ 1
      nlinarith [hh.2, w.2.2.2]
    · have h2 : |(w.2 : ℝ) - (l w.2).2| ≤ 1 :=
        abs_le.2 ⟨by linarith [hh.2, w.2.2.1], by linarith [hh.1, w.2.2.2]⟩
      rw [Prod.dist_eq, max_lt_iff, dist_self, Real.dist_eq]
      refine ⟨hδ, ?_⟩
      rw [show (S w).2 - (l w.2).2 = w.1 * ε * (w.2 - (l w.2).2) by simp only [S]; ring, abs_mul,
        abs_of_nonneg h0]
      nlinarith [abs_nonneg ((w.2 : ℝ) - (l w.2).2)]
  have hc : Continuous S := by
    fun_prop
  let l' : Path ((q k, 0) : ℂ × ℝ) (q k, 1) :=
    { toFun := fun t => S (1, t)
      continuous_toFun := by fun_prop
      source' := by simp [S]
      target' := by simp [S] }
  let F : l.Homotopy l' :=
    { toFun := S
      map_zero_left := fun t => by simp [S]
      map_one_left := fun t => rfl
      prop' := by
        rintro t _ (rfl | rfl)
        · simp [S]
        · simp [S] }
  refine ⟨insert k γ l' (fun t => hS _) fun t h0 h1 => ?_, insert_strand_succAbove k γ l' _ _, ?_⟩
  · have hh := (hl t).1.2
    have h0' : 0 < (t : ℝ) := unitInterval.pos_iff_ne_zero.2 h0
    have h1' : (t : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 h1
    change (1 - 1 * ε) * (l t).2 + 1 * ε * t ∈ Ioo (0 : ℝ) 1
    constructor <;> nlinarith [hh.1, hh.2]
  · exact (linkHomotopic_insertNth k γ F hS).symm

end Published2.StringLinkMap
