/-
Frames of slabs: the alternating sum over the corners of the integrand of a word, at strictly
decreasing heights.
-/
import Canon.Lemmas.Kontsevich.Invariance.SlabFrame
import Canon.Lemmas.Vassiliev.CubeCoordinate

/-!
# The alternating sum over the corners of the integrand of a word

The pictures `F.pic ε` of a frame `F` of `k` slabs are indexed by the corners `ε` of a cube.  Two
corners that differ only in slabs not containing a height `t` give the same positions of an edge
near `t`, because the bump of a slab lives strictly inside the slab
(`SlabFrame.IsAdmissible.pos_eventuallyEq`); hence they give the same form of a pair of edges at
`t` (`SlabFrame.IsAdmissible.form_eq_of_forall`).  As the slabs are pairwise disjoint
(`SlabFrame.IsAdmissible.eq_of_mem_Icc`), the form at a height outside a slab does not depend on
the truth value of the slab (`SlabFrame.IsAdmissible.form_flip`), and at a height of a slab it
depends on the truth value of that slab alone (`SlabFrame.IsAdmissible.form_congr`).

The integrand of a word of `k` pairs of edges at strictly decreasing heights is a product of `k`
such forms.  If every slab contains one of the heights, then each height lies in the slab of its
rank from the top (`SlabFrame.IsAdmissible.mem_Icc_ord_of_forall_exists`), and the alternating
sum of the integrands over the corners is the product of the jumps of the letters; otherwise the
integrand does not depend on the truth value of some slab, and the alternating sum vanishes
(`SlabFrame.IsAdmissible.sum_wordIntegrand`).
-/

open scoped ContDiff
open MeasureTheory ChordDiagram Set Vassiliev

noncomputable section

namespace Kontsevich

namespace Invariance

namespace SlabFrame

variable {k : ℕ} {F : SlabFrame k}

/-- Two slabs of an admissible frame with a common height are equal. -/
theorem IsAdmissible.eq_of_mem_Icc (hF : F.IsAdmissible) {l l' : Fin k} {t : ℝ}
    (h : t ∈ Icc (F.bot l) (F.top l)) (h' : t ∈ Icc (F.bot l') (F.top l')) : l = l' := by
  obtain ⟨i, rfl⟩ := hF.ord_bijective.2 l
  obtain ⟨j, rfl⟩ := hF.ord_bijective.2 l'
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd (h'.2.trans_lt ((hF.ord_anti i j hij).trans_le h.1)) (lt_irrefl _)
  · rw [hij]
  · exact absurd (h.2.trans_lt ((hF.ord_anti j i hij).trans_le h'.1)) (lt_irrefl _)

/-- Two corners that differ only in slabs not containing the height `t` give the same positions
of an edge near `t`, if `t` is a height of the edge. -/
theorem IsAdmissible.pos_eventuallyEq (hF : F.IsAdmissible) {ε ε' : Fin k → Bool} {t : ℝ}
    (h : ∀ l, ε l = ε' l ∨ t ∉ Icc (F.bot l) (F.top l)) (g : Fin F.c)
    (hg : F.lo g < t ∧ t < F.hi g) :
    (F.pic ε).pos g =ᶠ[nhds t] (F.pic ε').pos g := by
  have h1 : ∀ᶠ t' in nhds t, F.lo g < t' := lt_mem_nhds hg.1
  have h2 : ∀ᶠ t' in nhds t, t' < F.hi g := gt_mem_nhds hg.2
  have h3 : ∀ᶠ t' in nhds t, ∀ l, ε l = ε' l ∨ t' ∉ Icc (F.bot l) (F.top l) := by
    rw [Filter.eventually_all]
    intro l
    rcases h l with h | h
    · exact Filter.Eventually.of_forall fun _ => Or.inl h
    · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h] with t' ht' using Or.inr ht'
  filter_upwards [h1, h2, h3] with t' h1 h2 h3
  have hsum : (∑ l, (if ε l = F.sg l then (1 : ℝ) else -1) * F.bump l g t') =
      ∑ l, (if ε' l = F.sg l then (1 : ℝ) else -1) * F.bump l g t' := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases h3 l with h | h
    · rw [h]
    · have h0 : F.bump l g t' = 0 := by
        by_contra hne
        exact h (Ioo_subset_Icc_self (hF.bump_supp l g t' h1 h2 hne).2)
      rw [h0, mul_zero, mul_zero]
  change F.base g t' + ((∑ l, (if ε l = F.sg l then (1 : ℝ) else -1) * F.bump l g t' : ℝ) : ℂ) *
      F.dir = F.base g t' +
      ((∑ l, (if ε' l = F.sg l then (1 : ℝ) else -1) * F.bump l g t' : ℝ) : ℂ) * F.dir
  rw [hsum]

/-- Two corners that differ only in slabs not containing the height `t` give the same form of a
pair of edges at `t`, if `t` is a height of both edges. -/
theorem IsAdmissible.form_eq_of_forall (hF : F.IsAdmissible) {ε ε' : Fin k → Bool} {t : ℝ}
    (h : ∀ l, ε l = ε' l ∨ t ∉ Icc (F.bot l) (F.top l)) (q : Fin F.c × Fin F.c)
    (h1 : F.lo q.1 < t ∧ t < F.hi q.1) (h2 : F.lo q.2 < t ∧ t < F.hi q.2) :
    (F.pic ε).form q t = (F.pic ε').form q t := by
  have e1 := hF.pos_eventuallyEq h q.1 h1
  have e2 := hF.pos_eventuallyEq h q.2 h2
  unfold Picture.form
  rw [e1.deriv_eq, e2.deriv_eq, e1.eq_of_nhds, e2.eq_of_nhds]

/-- Outside a slab the form of a pair of edges does not depend on the truth value of the
slab. -/
theorem IsAdmissible.form_flip (hF : F.IsAdmissible) (l : Fin k) (ε : Fin k → Bool)
    (q : Fin F.c × Fin F.c) {t : ℝ} (ht : t ∉ Icc (F.bot l) (F.top l))
    (h1 : F.lo q.1 < t ∧ t < F.hi q.1) (h2 : F.lo q.2 < t ∧ t < F.hi q.2) :
    (F.pic (Cube.flip l ε)).form q t = (F.pic ε).form q t := by
  refine hF.form_eq_of_forall (fun l' => ?_) q h1 h2
  by_cases hl : l' = l
  · subst hl
    exact Or.inr ht
  · exact Or.inl (by simp [Cube.flip, hl])

/-- In a slab the form of a pair of edges depends only on the truth value of the slab. -/
theorem IsAdmissible.form_congr (hF : F.IsAdmissible) (l : Fin k) {ε ε' : Fin k → Bool}
    (h : ε l = ε' l) (q : Fin F.c × Fin F.c) {t : ℝ} (ht : t ∈ Icc (F.bot l) (F.top l))
    (h1 : F.lo q.1 < t ∧ t < F.hi q.1) (h2 : F.lo q.2 < t ∧ t < F.hi q.2) :
    (F.pic ε).form q t = (F.pic ε').form q t := by
  refine hF.form_eq_of_forall (fun l' => ?_) q h1 h2
  by_cases hl : l' = l
  · subst hl
    exact Or.inl h
  · exact Or.inr fun ht' => hl (hF.eq_of_mem_Icc ht' ht)

/-- If every slab of an admissible frame of `k` slabs contains one of `k` strictly decreasing
heights, then each height lies in the slab of its rank from the top. -/
theorem IsAdmissible.mem_Icc_ord_of_forall_exists (hF : F.IsAdmissible) {τ : Fin k → ℝ}
    (hτ : StrictAnti τ) (h : ∀ l, ∃ j, τ j ∈ Icc (F.bot l) (F.top l)) (j : Fin k) :
    τ j ∈ Icc (F.bot (F.ord j)) (F.top (F.ord j)) := by
  choose f hf using h
  have hmono : StrictMono (f ∘ F.ord) := by
    intro i i' hii'
    have h2 : τ (f (F.ord i')) < τ (f (F.ord i)) :=
      (hf (F.ord i')).2.trans_lt ((hF.ord_anti i i' hii').trans_le (hf (F.ord i)).1)
    exact hτ.lt_iff_gt.1 h2
  have hj : f (F.ord j) = j := congrFun hmono.eq_id j
  have hmem := hf (F.ord j)
  rwa [hj] at hmem

/-- The alternating sum over the corners of the integrands of a word at strictly decreasing
heights: the product of the jumps of its letters if each height lies in the slab of its rank
from the top, and zero otherwise. -/
theorem IsAdmissible.sum_wordIntegrand (hF : F.IsAdmissible) (w : Fin k → Fin F.c × Fin F.c)
    {τ : Fin k → ℝ} (hτ : StrictAnti τ) :
    ∑ ε : Fin k → Bool, (-1 : ℂ) ^ Cube.numFalse ε * (F.pic ε).wordIntegrand w τ =
      if ∀ j, τ j ∈ Icc (F.bot (F.ord j)) (F.top (F.ord j)) then ∏ j, F.jump (w j) (τ j)
      else 0 := by
  classical
  unfold Picture.wordIntegrand
  by_cases hall : ∀ j, τ j ∈ Icc (F.bot (F.ord j)) (F.top (F.ord j))
  · rw [if_pos hall]
    refine (Cube.sum_prod_eq_prod_sub _ F.ord hF.ord_bijective fun ε ε' j hε => ?_).trans ?_
    · by_cases ha : (F.lo (w j).1 < τ j ∧ τ j < F.hi (w j).1) ∧
          (F.lo (w j).2 < τ j ∧ τ j < F.hi (w j).2)
      · have ha' : (F.pic ε').Alive (w j).1 (τ j) ∧ (F.pic ε').Alive (w j).2 (τ j) := ha
        have ha'' : (F.pic ε).Alive (w j).1 (τ j) ∧ (F.pic ε).Alive (w j).2 (τ j) := ha
        rw [if_pos ha', if_pos ha'']
        exact hF.form_congr (F.ord j) hε (w j) (hall j) ha.1 ha.2
      · have ha' : ¬((F.pic ε').Alive (w j).1 (τ j) ∧ (F.pic ε').Alive (w j).2 (τ j)) := ha
        have ha'' : ¬((F.pic ε).Alive (w j).1 (τ j) ∧ (F.pic ε).Alive (w j).2 (τ j)) := ha
        rw [if_neg ha', if_neg ha'']
    · refine Finset.prod_congr rfl fun j _ => ?_
      unfold jump
      by_cases ha : (F.lo (w j).1 < τ j ∧ τ j < F.hi (w j).1) ∧
          (F.lo (w j).2 < τ j ∧ τ j < F.hi (w j).2)
      · have ha' : ∀ ε, (F.pic ε).Alive (w j).1 (τ j) ∧ (F.pic ε).Alive (w j).2 (τ j) :=
          fun _ => ha
        rw [if_pos (ha' _), if_pos (ha' _), if_pos ⟨ha.1.1, ha.1.2, ha.2.1, ha.2.2⟩]
      · have ha' : ∀ ε, ¬((F.pic ε).Alive (w j).1 (τ j) ∧ (F.pic ε).Alive (w j).2 (τ j)) :=
          fun _ => ha
        rw [if_neg (ha' _), if_neg (ha' _), sub_zero,
          if_neg fun h => ha ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩]
  · rw [if_neg hall]
    obtain ⟨l, hl⟩ : ∃ l, ∀ j, τ j ∉ Icc (F.bot l) (F.top l) := by
      by_contra hcon
      refine hall (hF.mem_Icc_ord_of_forall_exists hτ fun l => ?_)
      by_contra hl
      exact hcon ⟨l, fun j hj => hl ⟨j, hj⟩⟩
    refine Cube.sum_prod_eq_zero _ l fun ε j => ?_
    by_cases ha : (F.lo (w j).1 < τ j ∧ τ j < F.hi (w j).1) ∧
        (F.lo (w j).2 < τ j ∧ τ j < F.hi (w j).2)
    · have ha' : ∀ ε, (F.pic ε).Alive (w j).1 (τ j) ∧ (F.pic ε).Alive (w j).2 (τ j) :=
        fun _ => ha
      rw [if_pos (ha' _), if_pos (ha' _)]
      exact hF.form_flip l ε (w j) (hl j) ha.1 ha.2
    · have ha' : ∀ ε, ¬((F.pic ε).Alive (w j).1 (τ j) ∧ (F.pic ε).Alive (w j).2 (τ j)) :=
        fun _ => ha
      rw [if_neg (ha' _), if_neg (ha' _)]

end SlabFrame

end Invariance

end Kontsevich

end
