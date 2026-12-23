/-
Webs with subdivided segments.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneWebs
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Subdivisions of webs

A web is a subdivision of another when its segments are pieces of the segments of the other one,
with their directions and thicknesses, that reach both ends of each segment.  The pieces of one
segment then form a chain from its tail to its head.

* `GlFoam.IsSubdivision`: the segments of a web are pieces of those of another.
* `GlFoam.IsSubdivision.exists_head_eq`, `GlFoam.IsSubdivision.exists_tail_eq`: the chain.
* `GlFoam.IsSubdivision.induction`: induction along the pieces of a segment.
-/

namespace GlFoam

/-- The segments of `Γ'` are pieces of those of `Γ`, the segment `e'` of `parent e'`: they run
along them with their thicknesses and reach both ends of every segment of `Γ`. -/
structure IsSubdivision (Γ Γ' : PlaneWeb) (parent : Fin Γ'.numEdges → Fin Γ.numEdges) : Prop where
  /-- A piece starts on its segment. -/
  tail_mem : ∀ e', Γ'.tail e' ∈ segment ℝ (Γ.tail (parent e')) (Γ.head (parent e'))
  /-- A piece ends on its segment. -/
  head_mem : ∀ e', Γ'.head e' ∈ segment ℝ (Γ.tail (parent e')) (Γ.head (parent e'))
  /-- A piece runs along its segment. -/
  forward : ∀ e', ∃ t : ℝ, 0 < t ∧
    Γ'.head e' - Γ'.tail e' = t • (Γ.head (parent e') - Γ.tail (parent e'))
  /-- A piece is as thick as its segment. -/
  thickness_eq : ∀ e', Γ'.thickness e' = Γ.thickness (parent e')
  /-- A piece starts at the tail of every segment. -/
  exists_first : ∀ e, ∃ e', parent e' = e ∧ Γ'.tail e' = Γ.tail e
  /-- A piece ends at the head of every segment. -/
  exists_last : ∀ e, ∃ e', parent e' = e ∧ Γ'.head e' = Γ.head e

/-- A web is a subdivision of itself. -/
theorem IsSubdivision.refl (Γ : PlaneWeb) : IsSubdivision Γ Γ id where
  tail_mem _ := left_mem_segment ℝ _ _
  head_mem _ := right_mem_segment ℝ _ _
  forward _ := ⟨1, one_pos, (one_smul ℝ _).symm⟩
  thickness_eq _ := rfl
  exists_first e := ⟨e, rfl, rfl⟩
  exists_last e := ⟨e, rfl, rfl⟩

namespace PlaneWeb

/-- The coordinate along a segment, `0` at its tail and `1` at its head. -/
noncomputable def along (Γ : PlaneWeb) (e : Fin Γ.numEdges) (x : ℝ × ℝ) : ℝ :=
  ((x.1 - (Γ.tail e).1) * ((Γ.head e).1 - (Γ.tail e).1) +
      (x.2 - (Γ.tail e).2) * ((Γ.head e).2 - (Γ.tail e).2)) /
    (((Γ.head e).1 - (Γ.tail e).1) ^ 2 + ((Γ.head e).2 - (Γ.tail e).2) ^ 2)

/-- The coordinate of the point with a given coordinate. -/
theorem along_line (Γ : PlaneWeb) (e : Fin Γ.numEdges) (t : ℝ) :
    Γ.along e (Γ.tail e + t • (Γ.head e - Γ.tail e)) = t := by
  have h : ((Γ.head e).1 - (Γ.tail e).1) ^ 2 + ((Γ.head e).2 - (Γ.tail e).2) ^ 2 ≠ 0 := by
    intro h0
    have h1 := sq_nonneg ((Γ.head e).1 - (Γ.tail e).1)
    have h2 := sq_nonneg ((Γ.head e).2 - (Γ.tail e).2)
    refine Γ.tail_ne_head e (Prod.ext ?_ ?_)
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
        (show ((Γ.head e).1 - (Γ.tail e).1) ^ 2 = 0 by linarith)
      exact le_antisymm (sub_nonneg.1 this.ge) (sub_nonpos.1 this.le)
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
        (show ((Γ.head e).2 - (Γ.tail e).2) ^ 2 = 0 from le_antisymm
            ((le_add_of_nonneg_left h1).trans_eq h0) h2)
      exact le_antisymm (sub_nonneg.1 this.ge) (sub_nonpos.1 this.le)
  simp only [along, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul]
  rw [div_eq_iff h]
  ring

/-- The coordinates of the ends. -/
theorem along_ends (Γ : PlaneWeb) (e : Fin Γ.numEdges) :
    Γ.along e (Γ.tail e) = 0 ∧ Γ.along e (Γ.head e) = 1 :=
  ⟨by simpa using Γ.along_line e 0, by simpa using Γ.along_line e 1⟩

/-- A point of a segment is that of its coordinate, between `0` and `1`. -/
theorem eq_along (Γ : PlaneWeb) {e : Fin Γ.numEdges} {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (Γ.tail e) (Γ.head e)) :
    x = Γ.tail e + Γ.along e x • (Γ.head e - Γ.tail e) ∧ 0 ≤ Γ.along e x ∧ Γ.along e x ≤ 1 := by
  rw [segment_eq_image'] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  simp only [along_line]
  exact ⟨trivial, ht.1, ht.2⟩

end PlaneWeb

namespace IsSubdivision

variable {Γ Γ' : PlaneWeb} {parent : Fin Γ'.numEdges → Fin Γ.numEdges}
  (h : IsSubdivision Γ Γ' parent) (e' : Fin Γ'.numEdges)

include h

/-- A piece lies on its segment. -/
theorem segment_subset : segment ℝ (Γ'.tail e') (Γ'.head e') ⊆
    segment ℝ (Γ.tail (parent e')) (Γ.head (parent e')) :=
  (convex_segment _ _).segment_subset (h.tail_mem e') (h.head_mem e')

/-- The coordinates grow along a piece. -/
theorem along_lt : 0 ≤ Γ.along (parent e') (Γ'.tail e') ∧
    Γ.along (parent e') (Γ'.tail e') < Γ.along (parent e') (Γ'.head e') ∧
      Γ.along (parent e') (Γ'.head e') ≤ 1 := by
  obtain ⟨t, ht, hd⟩ := h.forward e'
  obtain ⟨e₀, h0, -⟩ := Γ.eq_along (h.tail_mem e')
  obtain ⟨e₁, -, h1⟩ := Γ.eq_along (h.head_mem e')
  refine ⟨h0, ?_, h1⟩
  have : Γ'.head e' = Γ.tail (parent e') +
      (Γ.along (parent e') (Γ'.tail e') + t) •
        (Γ.head (parent e') - Γ.tail (parent e')) := by
    rw [sub_eq_iff_eq_add] at hd
    rw [hd]
    conv_lhs => rw [e₀]
    module
  rw [this, PlaneWeb.along_line]
  exact lt_add_of_pos_right _ ht

variable {e'}

/-- A point shared by pieces of two segments is a common end of them. -/
theorem mem_ends_of_parent_ne {e'' : Fin Γ'.numEdges} (hne : parent e' ≠ parent e'') {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ (Γ'.tail e') (Γ'.head e'))
    (hp' : p ∈ segment ℝ (Γ'.tail e'') (Γ'.head e'')) :
    p ∈ ({Γ.tail (parent e'), Γ.head (parent e')} : Set (ℝ × ℝ)) ∩
      {Γ.tail (parent e''), Γ.head (parent e'')} :=
  Γ.meet _ _ hne ⟨h.segment_subset e' hp, h.segment_subset e'' hp'⟩

/-- Two pieces of one segment that start together are one. -/
theorem tail_unique {e'' : Fin Γ'.numEdges} (hp : parent e' = parent e'')
    (ht : Γ'.tail e' = Γ'.tail e'') : e' = e'' := by
  by_contra hne
  obtain ⟨s, hs, hds⟩ := h.forward e'
  obtain ⟨t, ht0, hdt⟩ := h.forward e''
  rw [hp] at hds
  set v := Γ.head (parent e'') - Γ.tail (parent e'') with hv
  have hv0 : v ≠ 0 := sub_ne_zero.2 (Γ.tail_ne_head _).symm
  set m := min s t / 2
  have hm : 0 < m ∧ m < s ∧ m < t := by
    have := min_le_left s t; have := min_le_right s t; have := lt_min hs ht0
    exact ⟨by simp only [m]; linarith, by simp only [m]; linarith, by simp only [m]; linarith⟩
  have mem : ∀ (f : Fin Γ'.numEdges) (r : ℝ), 0 < r → m < r → Γ'.head f - Γ'.tail f = r • v →
      Γ'.tail f + m • v ∈ segment ℝ (Γ'.tail f) (Γ'.head f) := by
    intro f r hr hmr hf
    rw [segment_eq_image']
    refine ⟨m / r, ⟨div_nonneg hm.1.le hr.le, (div_le_one hr).2 hmr.le⟩, ?_⟩
    simp only [hf, smul_smul, div_mul_cancel₀ m hr.ne']
  have := (Γ'.meet e' e'' hne ⟨mem e' s hs hm.2.1 hds, ht ▸ mem e'' t ht0 hm.2.2 hdt⟩).1
  rcases this with e | e
  · exact hm.1.ne' ((smul_eq_zero.1 (by simpa using e : m • v = 0)).resolve_right hv0)
  · refine hm.2.1.ne (smul_left_injective ℝ hv0 ?_)
    show m • v = s • v
    rw [← hds, ← Set.mem_singleton_iff.1 e]
    simp

/-- Two pieces of one segment that end together are one. -/
theorem head_unique {e'' : Fin Γ'.numEdges} (hp : parent e' = parent e'')
    (ht : Γ'.head e' = Γ'.head e'') : e' = e'' := by
  by_contra hne
  obtain ⟨s, hs, hds⟩ := h.forward e'
  obtain ⟨t, ht0, hdt⟩ := h.forward e''
  rw [hp] at hds
  set v := Γ.head (parent e'') - Γ.tail (parent e'') with hv
  have hv0 : v ≠ 0 := sub_ne_zero.2 (Γ.tail_ne_head _).symm
  set m := min s t / 2
  have hm : 0 < m ∧ m < s ∧ m < t := by
    have := min_le_left s t; have := min_le_right s t; have := lt_min hs ht0
    exact ⟨by simp only [m]; linarith, by simp only [m]; linarith, by simp only [m]; linarith⟩
  have mem : ∀ (f : Fin Γ'.numEdges) (r : ℝ), 0 < r → m < r → Γ'.head f - Γ'.tail f = r • v →
      Γ'.head f - m • v ∈ segment ℝ (Γ'.tail f) (Γ'.head f) := by
    intro f r hr hmr hf
    rw [segment_eq_image']
    refine ⟨1 - m / r, ⟨by have := (div_le_one hr).2 hmr.le; exact sub_nonneg.2 this,
      by have := div_nonneg hm.1.le hr.le; exact sub_le_self _ this⟩, ?_⟩
    rw [sub_eq_iff_eq_add] at hf
    simp only [hf, add_sub_cancel_right, smul_smul, sub_mul, one_mul,
      div_mul_cancel₀ m hr.ne', sub_smul]
    abel
  have := (Γ'.meet e' e'' hne ⟨mem e' s hs hm.2.1 hds, ht ▸ mem e'' t ht0 hm.2.2 hdt⟩).1
  rcases this with e | e
  · refine hm.2.1.ne (smul_left_injective ℝ hv0 ?_)
    show m • v = s • v
    rw [← hds, ← e]
    abel
  · have e := Set.mem_singleton_iff.1 e
    exact hm.1.ne' ((smul_eq_zero.1 (sub_eq_self.1 e)).resolve_right hv0)

variable (e')

/-- A piece that does not start at the tail of its segment follows another piece. -/
theorem exists_head_eq (hne : Γ'.tail e' ≠ Γ.tail (parent e')) :
    ∃ e'', parent e'' = parent e' ∧ Γ'.head e'' = Γ'.tail e' := by
  classical
  have hc := Γ'.degree _ (Or.inl ⟨e', rfl⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  obtain ⟨f, hf, hfe⟩ := Finset.exists_mem_ne
    (s := Finset.univ.filter fun f => Γ'.tail f = Γ'.tail e' ∨ Γ'.head f = Γ'.tail e') (by omega) e'
  have hf := (Finset.mem_filter.1 hf).2
  have hpf : parent f = parent e' := by
    by_contra hp
    have hmem : Γ'.tail e' ∈ segment ℝ (Γ'.tail f) (Γ'.head f) := by
      rcases hf with hf | hf <;> rw [← hf]
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    rcases (h.mem_ends_of_parent_ne (Ne.symm hp) (left_mem_segment ℝ _ _) hmem).1 with e | e
    · exact hne e
    · have := h.along_lt e'
      rw [Set.mem_singleton_iff.1 e, (Γ.along_ends _).2] at this
      exact this.2.1.not_ge this.2.2
  exact ⟨f, hpf, hf.resolve_left fun e => hfe (h.tail_unique hpf e)⟩

/-- A piece that does not end at the head of its segment is followed by another piece. -/
theorem exists_tail_eq (hne : Γ'.head e' ≠ Γ.head (parent e')) :
    ∃ e'', parent e'' = parent e' ∧ Γ'.tail e'' = Γ'.head e' := by
  classical
  have hc := Γ'.degree _ (Or.inr ⟨e', rfl⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  obtain ⟨f, hf, hfe⟩ := Finset.exists_mem_ne
    (s := Finset.univ.filter fun f => Γ'.tail f = Γ'.head e' ∨ Γ'.head f = Γ'.head e') (by omega) e'
  have hf := (Finset.mem_filter.1 hf).2
  have hpf : parent f = parent e' := by
    by_contra hp
    have hmem : Γ'.head e' ∈ segment ℝ (Γ'.tail f) (Γ'.head f) := by
      rcases hf with hf | hf <;> rw [← hf]
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    rcases (h.mem_ends_of_parent_ne (Ne.symm hp) (right_mem_segment ℝ _ _) hmem).1 with e | e
    · have := h.along_lt e'
      rw [e, (Γ.along_ends _).1] at this
      exact this.1.not_gt this.2.1
    · exact hne (Set.mem_singleton_iff.1 e)
  exact ⟨f, hpf, hf.resolve_right fun e => hfe (h.head_unique hpf e)⟩

/-- Induction along the pieces of a segment. -/
theorem induction {motive : Fin Γ'.numEdges → Prop}
    (first : ∀ e', Γ'.tail e' = Γ.tail (parent e') → motive e')
    (step : ∀ e'' e', parent e'' = parent e' → Γ'.head e'' = Γ'.tail e' → motive e'' → motive e') :
    motive e' := by
  classical
  suffices ∀ n, ∀ f, (Finset.univ.filter fun g => parent g = parent f ∧
      Γ.along (parent f) (Γ'.tail g) < Γ.along (parent f) (Γ'.tail f)).card = n → motive f from
    this _ _ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f hf
    by_cases hfirst : Γ'.tail f = Γ.tail (parent f)
    · exact first f hfirst
    · obtain ⟨g, hg, hgf⟩ := h.exists_head_eq f hfirst
      refine step g f hg hgf (ih _ ?_ g rfl)
      have hlt : Γ.along (parent f) (Γ'.tail g) < Γ.along (parent f) (Γ'.tail f) := by
        rw [← hgf, ← hg]
        exact (h.along_lt g).2.1
      rw [← hf]
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨g, ?_, ?_⟩)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hg] at hx ⊢
        exact ⟨hx.1, hx.2.trans hlt⟩
      · simp [hg, hlt]
      · simp

/-- An end of a segment is an end of a piece of it. -/
theorem exists_piece_at {p : ℝ × ℝ} {e : Fin Γ.numEdges} (he : Γ.tail e = p ∨ Γ.head e = p) :
    ∃ f, parent f = e ∧ (Γ'.tail f = p ∨ Γ'.head f = p) := by
  rcases he with he | he
  · obtain ⟨f, h1, h2⟩ := h.exists_first e
    exact ⟨f, h1, Or.inl (h2.trans he)⟩
  · obtain ⟨f, h1, h2⟩ := h.exists_last e
    exact ⟨f, h1, Or.inr (h2.trans he)⟩

end IsSubdivision

end GlFoam
