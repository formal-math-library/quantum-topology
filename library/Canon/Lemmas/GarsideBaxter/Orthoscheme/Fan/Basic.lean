import Canon.Lemmas.GarsideBaxter.Orthoscheme.Filtration.Comonotone
import Canon.Lemmas.GarsideBaxter.Orthoscheme.Filtration.Level
import Canon.Lemmas.GarsideBaxter.Orthoscheme.Filtration.Scale
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Fans of weighted flags

The fan of a set `P` of subspaces is the space of the weighted flags all whose levels lie in `P`.
Two flags share a chamber when they are comonotone; a broken line is a chain of steps between
comonotone flags of the fan, and the distance of the fan is the infimum of their lengths. It is
at least the distance of the flags, so it is a metric, and it is a length metric: maps that are
Lipschitz on each chamber are Lipschitz.

* `GarsideBaxter.Orthoscheme.Fan`: the fan, with its metric.
* `GarsideBaxter.Orthoscheme.Fan.IsBrokenLine`: broken lines and their lengths.
* `GarsideBaxter.Orthoscheme.Fan.dist_eq_of_comonotone`: chambers are isometrically embedded.
* `GarsideBaxter.Orthoscheme.Fan.dist_map_le`: Lipschitz maps from a fan.
-/

open Module

namespace GarsideBaxter.Orthoscheme

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

namespace WeightedFlag

/-- The value of a constant flag. -/
theorem const_apply (r : ℝ) {x : V} (hx : x ≠ 0) :
    (const r : WeightedFlag K V) x = r :=
  if_neg hx

/-- A constant flag shares a chamber with every flag. -/
theorem comonotone_const (v : WeightedFlag K V) (r : ℝ) : v.Comonotone (const r) := by
  intro x y h
  rcases eq_or_ne x 0 with rfl | hx
  · simp [v.map_zero'] at h
  rcases eq_or_ne y 0 with rfl | hy
  · simp [(const r : WeightedFlag K V).map_zero']
  rw [const_apply r hx, const_apply r hy]

/-- Below the least value the level is `⊤`. -/
theorem exists_level_eq_top [Finite V] (v : WeightedFlag K V) : ∃ s, v.level s = ⊤ := by
  obtain ⟨b, a, -, hb, -⟩ := exists_common_adapted v v
  obtain ⟨M, hM⟩ := (Set.finite_range a).bddBelow
  refine ⟨M, ?_⟩
  rw [hb.level_eq, Set.eq_univ_of_forall (s := {i | M ≤ a i}) fun i => hM ⟨i, rfl⟩,
    Set.image_univ, b.span_eq]

/-- Above the greatest value the level is `⊥`. -/
theorem exists_level_eq_bot [Finite V] (v : WeightedFlag K V) : ∃ s, v.level s = ⊥ := by
  obtain ⟨b, a, -, hb, -⟩ := exists_common_adapted v v
  obtain ⟨M, hM⟩ := (Set.finite_range a).bddAbove
  refine ⟨M + 1, ?_⟩
  rw [hb.level_eq, Set.eq_empty_of_forall_notMem (s := {i | M + 1 ≤ a i})
    fun i hi => absurd (hM ⟨i, rfl⟩) (by linarith [Set.mem_ofPred_eq.mp hi]), Set.image_empty,
    Submodule.span_empty]

end WeightedFlag

/-- The fan of a set of subspaces: the weighted flags all whose levels lie in it. -/
@[ext]
structure Fan (P : Set (Submodule K V)) where
  /-- The flag. -/
  flag : WeightedFlag K V
  /-- All levels belong to the set. -/
  level_mem : ∀ s, flag.level s ∈ P

namespace Fan

variable {P : Set (Submodule K V)} [Finite V]

/-- The constant point with value `r` of a non-empty fan; its levels are levels of every point. -/
noncomputable def const (p : Fan P) (r : ℝ) : Fan P where
  flag := .const r
  level_mem s := by
    rw [WeightedFlag.level_const]
    split_ifs
    · obtain ⟨t, ht⟩ := p.flag.exists_level_eq_top
      exact ht ▸ p.level_mem t
    · obtain ⟨t, ht⟩ := p.flag.exists_level_eq_bot
      exact ht ▸ p.level_mem t

/-- `IsBrokenLine p q L`: a broken line of length `L` runs from `p` to `q`, each of its steps in
one chamber. -/
inductive IsBrokenLine : Fan P → Fan P → ℝ → Prop
  | refl (p : Fan P) : IsBrokenLine p p 0
  | cons {p q r : Fan P} {L : ℝ} : p.flag.Comonotone q.flag → IsBrokenLine q r L →
      IsBrokenLine p r (dist p.flag q.flag + L)

variable {p q r : Fan P} {L L' : ℝ}

/-- A single step is a broken line. -/
theorem isBrokenLine_step (h : p.flag.Comonotone q.flag) :
    IsBrokenLine p q (dist p.flag q.flag) := by
  simpa using IsBrokenLine.cons h (.refl q)

/-- Broken lines can be composed. -/
theorem IsBrokenLine.trans (h : IsBrokenLine p q L) (h' : IsBrokenLine q r L') :
    IsBrokenLine p r (L + L') := by
  induction h with
  | refl => simpa using h'
  | cons hc _ ih => exact (add_assoc _ _ L').symm ▸ .cons hc (ih h')

/-- Broken lines can be reversed. -/
theorem IsBrokenLine.symm (h : IsBrokenLine p q L) : IsBrokenLine q p L := by
  induction h with
  | refl p => exact .refl p
  | @cons a b c L hc _ ih =>
    have := ih.trans (isBrokenLine_step hc.symm)
    rwa [dist_comm b.flag, add_comm] at this

/-- A broken line is at least as long as the distance of the flags at its ends. -/
theorem IsBrokenLine.dist_flag_le (h : IsBrokenLine p q L) : dist p.flag q.flag ≤ L := by
  induction h with
  | refl p => simp
  | @cons a b c L _ _ ih => linarith [dist_triangle a.flag b.flag c.flag]

/-- Any two points of a fan are joined by a broken line, through a constant flag. -/
theorem exists_isBrokenLine (p q : Fan P) : ∃ L, IsBrokenLine p q L :=
  ⟨_, (isBrokenLine_step (q := p.const 0) (p.flag.comonotone_const 0)).trans
    (isBrokenLine_step (p := p.const 0) (q.flag.comonotone_const 0).symm)⟩

noncomputable instance : Dist (Fan P) where
  dist p q := sInf {L | IsBrokenLine p q L}

private theorem bddBelow_lengths (p q : Fan P) : BddBelow {L | IsBrokenLine p q L} :=
  ⟨dist p.flag q.flag, fun _ h => h.dist_flag_le⟩

/-- A broken line bounds the distance. -/
theorem dist_le_of_isBrokenLine (h : IsBrokenLine p q L) : dist p q ≤ L :=
  csInf_le (bddBelow_lengths p q) h

/-- The distance of the flags is at most the distance in the fan. -/
theorem dist_flag_le (p q : Fan P) : dist p.flag q.flag ≤ dist p q :=
  le_csInf (exists_isBrokenLine p q) fun _ h => h.dist_flag_le

/-- There are broken lines of length arbitrarily close to the distance. -/
theorem exists_isBrokenLine_lt (p q : Fan P) {c : ℝ} (hc : dist p q < c) :
    ∃ L < c, IsBrokenLine p q L := by
  obtain ⟨L, hL, hLc⟩ := exists_lt_of_csInf_lt (exists_isBrokenLine p q) hc
  exact ⟨L, hLc, hL⟩

noncomputable instance : MetricSpace (Fan P) where
  dist_self p := le_antisymm (dist_le_of_isBrokenLine (.refl p))
    (by simpa using dist_flag_le p p)
  dist_comm p q := by
    change sInf _ = sInf _
    exact congrArg sInf (Set.ext fun L => ⟨IsBrokenLine.symm, IsBrokenLine.symm⟩)
  dist_triangle p q r := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨L, hL, h⟩ := exists_isBrokenLine_lt p q (lt_add_of_pos_right _ (half_pos hε))
    obtain ⟨L', hL', h'⟩ := exists_isBrokenLine_lt q r (lt_add_of_pos_right _ (half_pos hε))
    linarith [dist_le_of_isBrokenLine (h.trans h')]
  eq_of_dist_eq_zero {p q} h :=
    Fan.ext (dist_eq_zero.1 (le_antisymm ((dist_flag_le p q).trans_eq h) dist_nonneg))

/-- Chambers are isometrically embedded in the fan. -/
theorem dist_eq_of_comonotone (h : p.flag.Comonotone q.flag) :
    dist p q = dist p.flag q.flag :=
  le_antisymm (dist_le_of_isBrokenLine (isBrokenLine_step h)) (dist_flag_le p q)

/-- The forgetful map to the flags is `1`-Lipschitz. -/
theorem lipschitzWith_flag : LipschitzWith 1 (flag : Fan P → WeightedFlag K V) :=
  LipschitzWith.mk_one fun p q => dist_flag_le p q

/-- A map that does not increase lengths on any chamber by more than the factor `C` is
`C`-Lipschitz. -/
theorem dist_map_le {Y : Type*} [PseudoMetricSpace Y] {f : Fan P → Y} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ p q : Fan P, p.flag.Comonotone q.flag → dist (f p) (f q) ≤ C * dist p.flag q.flag)
    (p q : Fan P) : dist (f p) (f q) ≤ C * dist p q := by
  have hline : ∀ {p q : Fan P} {L : ℝ}, IsBrokenLine p q L → dist (f p) (f q) ≤ C * L := by
    intro p q L h
    induction h with
    | refl p => simp
    | @cons a b c L hc _ ih =>
      rw [mul_add]
      exact (dist_triangle _ _ _).trans (add_le_add (hf a b hc) ih)
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨L, hL, h⟩ := exists_isBrokenLine_lt p q
    (lt_add_of_pos_right _ (div_pos hε (by linarith : (0 : ℝ) < C + 1)))
  refine (hline h).trans_lt ?_
  have h₁ := mul_le_mul_of_nonneg_left hL.le hC
  have h₂ : C * (ε / (C + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  rw [mul_add] at h₁
  linarith

end Fan

end GarsideBaxter.Orthoscheme
