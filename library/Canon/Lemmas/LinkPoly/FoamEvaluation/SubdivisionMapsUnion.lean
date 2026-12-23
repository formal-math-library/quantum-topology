/-
The unions of the segments of two webs and of subdivisions of them.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamWebColouring
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepPigments
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneEdges
import Canon.Lemmas.LinkPoly.FoamEvaluation.FanEuler

/-!
# Pieces in the union of two webs

When two webs and subdivisions of them are steps round one quadrilateral, segments with the same
ends are cut in the same way and the sides are not cut.  So flows and turns along pieces are those
along their segments, and selected segments have the Euler characteristic of their pieces.

* `GlFoam.unionParent`: the segment of a piece in the union.
* `GlFoam.IsSubdivision.exists_twin`, `GlFoam.IsSubdivision.union_side`: the two facts.
* `GlFoam.IsSubdivision.isPigmentStep_pullback`: the steps of pigments.
* `GlFoam.IsSubdivision.pairEuler_pullback`: the Euler characteristics.
-/

namespace GlFoam

variable {Γ Γ' Γ₁ Γ₁' : PlaneWeb} {parent : Fin Γ'.numEdges → Fin Γ.numEdges}
  {parent₁ : Fin Γ₁'.numEdges → Fin Γ₁.numEdges} {P : Fin 4 → ℝ × ℝ}

/-- The segment of the union that a piece of the union is cut from. -/
def unionParent (parent : Fin Γ'.numEdges → Fin Γ.numEdges)
    (parent₁ : Fin Γ₁'.numEdges → Fin Γ₁.numEdges) :
    Fin Γ'.numEdges ⊕ Fin Γ₁'.numEdges → Fin Γ.numEdges ⊕ Fin Γ₁.numEdges :=
  Sum.map parent parent₁

/-- Segments of the two webs that begin or end together and have one direction coincide. -/
theorem IsSquareStep.ends_eq_of_parallel (hs : IsSquareStep Γ Γ₁ P) {x y} {v : ℝ × ℝ}
    (hv : v ≠ 0) {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    (hx : unionHead Γ Γ₁ x - unionTail Γ Γ₁ x = s • v)
    (hy : unionHead Γ Γ₁ y - unionTail Γ Γ₁ y = t • v)
    (he : unionTail Γ Γ₁ x = unionTail Γ Γ₁ y ∨ unionHead Γ Γ₁ x = unionHead Γ Γ₁ y) :
    unionTail Γ Γ₁ x = unionTail Γ Γ₁ y ∧ unionHead Γ Γ₁ x = unionHead Γ Γ₁ y := by
  refine (hs.meet x y).resolve_right fun hsub => ?_
  set m := min s t / 2 with hm
  have hm' : 0 < m ∧ m < s ∧ m < t := by
    have := min_le_left s t; have := min_le_right s t; have := lt_min hs0 ht0
    exact ⟨by simp only [m]; linarith, by simp only [m]; linarith, by simp only [m]; linarith⟩
  have mem : ∀ {a b : ℝ × ℝ} {r : ℝ}, 0 < r → m < r → b - a = r • v →
      a + m • v ∈ segment ℝ a b ∧ b - m • v ∈ segment ℝ a b := fun {a b r} hr hmr hab => by
    rw [segment_eq_image']
    refine ⟨⟨m / r, ⟨div_nonneg hm'.1.le hr.le, (div_le_one hr).2 hmr.le⟩, ?_⟩,
      ⟨1 - m / r, ⟨by have := (div_le_one hr).2 hmr.le; linarith,
        by have := div_nonneg hm'.1.le hr.le; linarith⟩, ?_⟩⟩
    · simp only [hab, smul_smul, div_mul_cancel₀ m hr.ne']
    · rw [sub_eq_iff_eq_add] at hab
      simp only [hab, add_sub_cancel_right, smul_smul, sub_mul, one_mul,
        div_mul_cancel₀ m hr.ne', sub_smul]
      abel
  rcases he with he | he
  · rcases (hsub ⟨(mem hs0 hm'.2.1 hx).1, he ▸ (mem ht0 hm'.2.2 hy).1⟩).1 with e | e
    · exact hm'.1.ne' ((smul_eq_zero.1 (by simpa using e : m • v = 0)).resolve_right hv)
    · refine hm'.2.1.ne (smul_left_injective ℝ hv ?_)
      show m • v = s • v
      rw [← hx, ← Set.mem_singleton_iff.1 e]
      simp
  · rcases (hsub ⟨(mem hs0 hm'.2.1 hx).2, he ▸ (mem ht0 hm'.2.2 hy).2⟩).1 with e | e
    · refine hm'.2.1.ne (smul_left_injective ℝ hv ?_)
      show m • v = s • v
      rw [← hx, ← e]
      abel
    · exact hm'.1.ne' ((smul_eq_zero.1
        (sub_eq_self.1 (Set.mem_singleton_iff.1 e))).resolve_right hv)

/-- A segment of the union is not a point. -/
theorem union_tail_ne_head (x : Fin Γ.numEdges ⊕ Fin Γ₁.numEdges) :
    unionTail Γ Γ₁ x ≠ unionHead Γ Γ₁ x := by
  rcases x with e | e
  exacts [Γ.tail_ne_head e, Γ₁.tail_ne_head e]

/-- A segment of the union with both ends on another has its ends. -/
theorem IsSquareStep.ends_eq_of_mem (hs : IsSquareStep Γ Γ₁ P) {x y}
    (ht : unionTail Γ Γ₁ x ∈ segment ℝ (unionTail Γ Γ₁ y) (unionHead Γ Γ₁ y))
    (hh : unionHead Γ Γ₁ x ∈ segment ℝ (unionTail Γ Γ₁ y) (unionHead Γ Γ₁ y)) :
    unionTail Γ Γ₁ x = unionTail Γ Γ₁ y ∧ unionHead Γ Γ₁ x = unionHead Γ Γ₁ y := by
  rcases hs.meet x y with h | hsub
  · exact h
  have hne := union_tail_ne_head x
  rcases (hsub ⟨left_mem_segment ℝ _ _, ht⟩).2 with h₁ | h₁ <;>
    rcases (hsub ⟨right_mem_segment ℝ _ _, hh⟩).2 with h₂ | h₂
  · exact absurd (h₁.trans h₂.symm) hne
  · exact ⟨h₁, h₂⟩
  · exact absurd ⟨h₁, h₂⟩ (hs.not_against x y)
  · exact absurd (h₁.trans h₂.symm) hne

/-- Images of a finite set under two functions that identify the same elements have one size. -/
theorem card_image_eq_of_fibres {α β δ : Type*} [DecidableEq β] [DecidableEq δ] {S : Finset α}
    {f : α → β} {g : α → δ} (h : ∀ a ∈ S, ∀ b ∈ S, (f a = f b ↔ g a = g b)) :
    (S.image f).card = (S.image g).card := by
  have hf : ((S.image fun a => (f a, g a)).image Prod.fst).card =
      (S.image fun a => (f a, g a)).card := by
    refine Finset.card_image_of_injOn fun u hu v hv e => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
    exact Prod.ext e ((h a ha b hb).1 e)
  have hg : ((S.image fun a => (f a, g a)).image Prod.snd).card =
      (S.image fun a => (f a, g a)).card := by
    refine Finset.card_image_of_injOn fun u hu v hv e => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
    exact Prod.ext ((h a ha b hb).2 e) e
  rw [Finset.image_image] at hf hg
  exact hf.trans hg.symm

namespace IsSubdivision

variable (h : IsSubdivision Γ Γ' parent) (h₁ : IsSubdivision Γ₁ Γ₁' parent₁)

include h h₁

/-- A piece of the union lies on its segment and runs along it. -/
theorem union_piece (x' : Fin Γ'.numEdges ⊕ Fin Γ₁'.numEdges) :
    unionTail Γ' Γ₁' x' ∈ segment ℝ (unionTail Γ Γ₁ (unionParent parent parent₁ x'))
        (unionHead Γ Γ₁ (unionParent parent parent₁ x')) ∧
    unionHead Γ' Γ₁' x' ∈ segment ℝ (unionTail Γ Γ₁ (unionParent parent parent₁ x'))
        (unionHead Γ Γ₁ (unionParent parent parent₁ x')) ∧
    (∃ t : ℝ, 0 < t ∧ unionHead Γ' Γ₁' x' - unionTail Γ' Γ₁' x' =
      t • (unionHead Γ Γ₁ (unionParent parent parent₁ x') -
        unionTail Γ Γ₁ (unionParent parent parent₁ x'))) ∧
    unionTail Γ' Γ₁' x' ≠ unionHead Γ Γ₁ (unionParent parent parent₁ x') ∧
    unionHead Γ' Γ₁' x' ≠ unionTail Γ Γ₁ (unionParent parent parent₁ x') := by
  rcases x' with f | f
  · refine ⟨h.tail_mem f, h.head_mem f, h.forward f, fun e => ?_, fun e => ?_⟩ <;>
      have := h.along_lt f
    · rw [show Γ'.tail f = Γ.head (parent f) from e, (Γ.along_ends _).2] at this
      linarith
    · rw [show Γ'.head f = Γ.tail (parent f) from e, (Γ.along_ends _).1] at this
      linarith
  · refine ⟨h₁.tail_mem f, h₁.head_mem f, h₁.forward f, fun e => ?_, fun e => ?_⟩ <;>
      have := h₁.along_lt f
    · rw [show Γ₁'.tail f = Γ₁.head (parent₁ f) from e, (Γ₁.along_ends _).2] at this
      linarith
    · rw [show Γ₁'.head f = Γ₁.tail (parent₁ f) from e, (Γ₁.along_ends _).1] at this
      linarith

/-- The pieces of a segment of the union reach both ends. -/
theorem union_first_last (x : Fin Γ.numEdges ⊕ Fin Γ₁.numEdges) :
    (∃ x', unionParent parent parent₁ x' = x ∧ unionTail Γ' Γ₁' x' = unionTail Γ Γ₁ x) ∧
      ∃ x', unionParent parent parent₁ x' = x ∧ unionHead Γ' Γ₁' x' = unionHead Γ Γ₁ x := by
  rcases x with e | e
  · obtain ⟨f, hf, hf'⟩ := h.exists_first e
    obtain ⟨g, hg, hg'⟩ := h.exists_last e
    exact ⟨⟨.inl f, by simp [unionParent, hf], hf'⟩, ⟨.inl g, by simp [unionParent, hg], hg'⟩⟩
  · obtain ⟨f, hf, hf'⟩ := h₁.exists_first e
    obtain ⟨g, hg, hg'⟩ := h₁.exists_last e
    exact ⟨⟨.inr f, by simp [unionParent, hf], hf'⟩, ⟨.inr g, by simp [unionParent, hg], hg'⟩⟩

/-- A piece that does not end at the head of its segment is followed by another. -/
theorem union_next {x' : Fin Γ'.numEdges ⊕ Fin Γ₁'.numEdges}
    (hne : unionHead Γ' Γ₁' x' ≠ unionHead Γ Γ₁ (unionParent parent parent₁ x')) :
    ∃ y', unionParent parent parent₁ y' = unionParent parent parent₁ x' ∧
      unionTail Γ' Γ₁' y' = unionHead Γ' Γ₁' x' := by
  rcases x' with f | f
  · obtain ⟨g, hg, hg'⟩ := h.exists_tail_eq f hne
    exact ⟨.inl g, by simp [unionParent, hg], hg'⟩
  · obtain ⟨g, hg, hg'⟩ := h₁.exists_tail_eq f hne
    exact ⟨.inr g, by simp [unionParent, hg], hg'⟩

/-- A piece that does not start at the tail of its segment follows another. -/
theorem union_prev {x' : Fin Γ'.numEdges ⊕ Fin Γ₁'.numEdges}
    (hne : unionTail Γ' Γ₁' x' ≠ unionTail Γ Γ₁ (unionParent parent parent₁ x')) :
    ∃ y', unionParent parent parent₁ y' = unionParent parent parent₁ x' ∧
      unionHead Γ' Γ₁' y' = unionTail Γ' Γ₁' x' := by
  rcases x' with f | f
  · obtain ⟨g, hg, hg'⟩ := h.exists_head_eq f hne
    exact ⟨.inl g, by simp [unionParent, hg], hg'⟩
  · obtain ⟨g, hg, hg'⟩ := h₁.exists_head_eq f hne
    exact ⟨.inr g, by simp [unionParent, hg], hg'⟩

/-- Induction along the pieces of the union. -/
theorem union_induction {motive : Fin Γ'.numEdges ⊕ Fin Γ₁'.numEdges → Prop}
    (first : ∀ x', unionTail Γ' Γ₁' x' = unionTail Γ Γ₁ (unionParent parent parent₁ x') → motive x')
    (step : ∀ y' x', unionParent parent parent₁ y' = unionParent parent parent₁ x' →
      unionHead Γ' Γ₁' y' = unionTail Γ' Γ₁' x' → motive y' → motive x')
    (x' : Fin Γ'.numEdges ⊕ Fin Γ₁'.numEdges) : motive x' := by
  rcases x' with f | f
  · exact h.induction f (motive := fun f => motive (.inl f)) (fun g hg => first _ hg)
      fun g g' hp hg => step _ _ (by simp [unionParent, hp]) hg
  · exact h₁.induction f (motive := fun f => motive (.inr f)) (fun g hg => first _ hg)
      fun g g' hp hg => step _ _ (by simp [unionParent, hp]) hg

variable (hs : IsSquareStep Γ Γ₁ P) (hs' : IsSquareStep Γ' Γ₁' P)

include hs' in
/-- **Twins.**  Segments with the same ends have pieces with the same ends. -/
theorem exists_twin (x' : Fin Γ'.numEdges ⊕ Fin Γ₁'.numEdges) :
    ∀ y, unionTail Γ Γ₁ y = unionTail Γ Γ₁ (unionParent parent parent₁ x') →
      unionHead Γ Γ₁ y = unionHead Γ Γ₁ (unionParent parent parent₁ x') →
      ∃ y', unionParent parent parent₁ y' = y ∧ unionTail Γ' Γ₁' y' = unionTail Γ' Γ₁' x' ∧
        unionHead Γ' Γ₁' y' = unionHead Γ' Γ₁' x' := by
  have along : ∀ {a b}, unionTail Γ Γ₁ (unionParent parent parent₁ a) =
        unionTail Γ Γ₁ (unionParent parent parent₁ b) →
      unionHead Γ Γ₁ (unionParent parent parent₁ a) =
        unionHead Γ Γ₁ (unionParent parent parent₁ b) →
      unionTail Γ' Γ₁' a = unionTail Γ' Γ₁' b →
      unionTail Γ' Γ₁' a = unionTail Γ' Γ₁' b ∧ unionHead Γ' Γ₁' a = unionHead Γ' Γ₁' b := by
    intro a b ht hh e
    obtain ⟨-, -, ⟨s, hs0, hd⟩, -⟩ := h.union_piece h₁ a
    obtain ⟨-, -, ⟨t, ht0, hd'⟩, -⟩ := h.union_piece h₁ b
    rw [ht, hh] at hd
    exact hs'.ends_eq_of_parallel (sub_ne_zero.2 (union_tail_ne_head _).symm) hs0 ht0 hd hd'
      (Or.inl e)
  refine h.union_induction h₁ (motive := fun x' => ∀ y,
    unionTail Γ Γ₁ y = unionTail Γ Γ₁ (unionParent parent parent₁ x') →
      unionHead Γ Γ₁ y = unionHead Γ Γ₁ (unionParent parent parent₁ x') →
      ∃ y', unionParent parent parent₁ y' = y ∧ unionTail Γ' Γ₁' y' = unionTail Γ' Γ₁' x' ∧
        unionHead Γ' Γ₁' y' = unionHead Γ' Γ₁' x')
    (fun x' hx y hyt hyh => ?_) (fun z' x' hp hz ih y hyt hyh => ?_) x'
  · obtain ⟨⟨y', rfl, hy'⟩, -⟩ := h.union_first_last h₁ y
    exact ⟨y', rfl, along hyt hyh (hy'.trans (hyt.trans hx.symm))⟩
  · obtain ⟨w', rfl, hwt, hwh⟩ := ih y (hp ▸ hyt) (hp ▸ hyh)
    obtain ⟨y', hy, hy'⟩ := h.union_next h₁ (x' := w') (by
      rw [hwh, hz, hyh]
      exact (h.union_piece h₁ x').2.2.2.1)
    refine ⟨y', hy, along ?_ ?_ (hy'.trans (hwh.trans hz))⟩ <;> rw [hy]
    exacts [hyt, hyh]

include hs in
/-- Segments of pieces with the same ends have the same ends. -/
theorem union_parent_ends {x' y' : Fin Γ'.numEdges ⊕ Fin Γ₁'.numEdges}
    (ht : unionTail Γ' Γ₁' x' = unionTail Γ' Γ₁' y')
    (hh : unionHead Γ' Γ₁' x' = unionHead Γ' Γ₁' y') :
    unionTail Γ Γ₁ (unionParent parent parent₁ x') =
        unionTail Γ Γ₁ (unionParent parent parent₁ y') ∧
      unionHead Γ Γ₁ (unionParent parent parent₁ x') =
        unionHead Γ Γ₁ (unionParent parent parent₁ y') := by
  rcases hs.meet (unionParent parent parent₁ x') (unionParent parent parent₁ y') with e | hsub
  · exact e
  obtain ⟨at', ah, -, ane, ane'⟩ := h.union_piece h₁ x'
  obtain ⟨bt, bh, -, bne, bne'⟩ := h.union_piece h₁ y'
  rw [← ht] at bt bne
  rw [← hh] at bh bne'
  exact ⟨((hsub ⟨at', bt⟩).1.resolve_right ane).symm.trans ((hsub ⟨at', bt⟩).2.resolve_right bne),
    (Set.mem_singleton_iff.1 ((hsub ⟨ah, bh⟩).1.resolve_left ane')).symm.trans
      (Set.mem_singleton_iff.1 ((hsub ⟨ah, bh⟩).2.resolve_left bne'))⟩

include hs hs' in
/-- **Sides.**  A piece of a side is the whole side, and a piece along a side is cut from it. -/
theorem union_side (x' : Fin Γ'.numEdges ⊕ Fin Γ₁'.numEdges) (k : Fin 4)
    (hk : s(unionTail Γ' Γ₁' x', unionHead Γ' Γ₁' x') = s(P k, P (k + 1)) ∨
      s(unionTail Γ Γ₁ (unionParent parent parent₁ x'),
        unionHead Γ Γ₁ (unionParent parent parent₁ x')) = s(P k, P (k + 1))) :
    unionTail Γ' Γ₁' x' = unionTail Γ Γ₁ (unionParent parent parent₁ x') ∧
      unionHead Γ' Γ₁' x' = unionHead Γ Γ₁ (unionParent parent parent₁ x') := by
  obtain ⟨z, hz⟩ := hs.exists_segment k
  -- a piece with the ends of a side is cut from a segment with these ends
  have whole : ∀ w', s(unionTail Γ' Γ₁' w', unionHead Γ' Γ₁' w') = s(P k, P (k + 1)) →
      unionTail Γ' Γ₁' w' = unionTail Γ Γ₁ (unionParent parent parent₁ w') ∧
        unionHead Γ' Γ₁' w' = unionHead Γ Γ₁ (unionParent parent parent₁ w') := by
    intro w' hw
    obtain ⟨hwt, hwh, ⟨t, ht0, hd⟩, -⟩ := h.union_piece h₁ w'
    have hzw : unionTail Γ Γ₁ z = unionTail Γ Γ₁ (unionParent parent parent₁ w') ∧
        unionHead Γ Γ₁ z = unionHead Γ Γ₁ (unionParent parent parent₁ w') := by
      rcases Sym2.eq_iff.1 (hz.trans hw.symm) with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact hs.ends_eq_of_mem (e₁ ▸ hwt) (e₂ ▸ hwh)
      · exact hs.ends_eq_of_mem (e₁ ▸ hwh) (e₂ ▸ hwt)
    rw [← hzw.1, ← hzw.2] at hd ⊢
    rcases Sym2.eq_iff.1 (hz.trans hw.symm) with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · exact ⟨e₁.symm, e₂.symm⟩
    · rw [← e₁, ← e₂, ← neg_sub (unionHead Γ Γ₁ z), ← neg_one_smul ℝ] at hd
      have := smul_left_injective ℝ (sub_ne_zero.2 (union_tail_ne_head z).symm) hd
      linarith
  rcases hk with hk | hk
  · exact whole x' hk
  obtain ⟨w', hw'⟩ := hs'.exists_segment k
  obtain ⟨e₁, e₂⟩ := whole w' hw'
  have hpar : unionTail Γ Γ₁ (unionParent parent parent₁ x') = unionTail Γ' Γ₁' w' ∧
      unionHead Γ Γ₁ (unionParent parent parent₁ x') = unionHead Γ' Γ₁' w' := by
    rw [e₁, e₂] at hw' ⊢
    rcases Sym2.eq_iff.1 (hk.trans hw'.symm) with h' | ⟨a, b⟩
    exacts [h', absurd ⟨a, b⟩ (hs.not_against _ _)]
  revert hk
  refine fun _ => ?_
  revert hpar
  refine h.union_induction h₁ (motive := fun v' =>
    unionTail Γ Γ₁ (unionParent parent parent₁ v') = unionTail Γ' Γ₁' w' ∧
      unionHead Γ Γ₁ (unionParent parent parent₁ v') = unionHead Γ' Γ₁' w' →
    unionTail Γ' Γ₁' v' = unionTail Γ Γ₁ (unionParent parent parent₁ v') ∧
      unionHead Γ' Γ₁' v' = unionHead Γ Γ₁ (unionParent parent parent₁ v')) ?_ ?_ x'
  · intro v' hv hp
    obtain ⟨-, -, ⟨t, ht0, hd⟩, -⟩ := h.union_piece h₁ v'
    rw [hp.1, hp.2] at hd
    obtain ⟨-, hh⟩ := hs'.ends_eq_of_parallel (sub_ne_zero.2 (union_tail_ne_head w').symm) ht0
      one_pos hd (one_smul ℝ _).symm (Or.inl (hv.trans hp.1))
    exact ⟨hv, hh.trans hp.2.symm⟩
  · intro u' v' hp huv ih hp'
    rw [← hp] at hp'
    have := (ih hp').2
    rw [huv, hp] at this
    exact absurd this (h.union_piece h₁ v').2.2.2.1

variable {N : ℕ} (γ : Fin Γ.numEdges → Finset (Fin N)) (γ₁ : Fin Γ₁.numEdges → Finset (Fin N))

include hs hs' in
/-- Turns round the quadrilateral along a piece are those along its segment. -/
theorem polygonTurns_piece (x' : Fin Γ'.numEdges ⊕ Fin Γ₁'.numEdges) :
    polygonTurns P (unionTail Γ' Γ₁' x') (unionHead Γ' Γ₁' x') =
      polygonTurns P (unionTail Γ Γ₁ (unionParent parent parent₁ x'))
        (unionHead Γ Γ₁ (unionParent parent parent₁ x')) := by
  by_cases hk : ∃ k, s(unionTail Γ' Γ₁' x', unionHead Γ' Γ₁' x') = s(P k, P (k + 1)) ∨
      s(unionTail Γ Γ₁ (unionParent parent parent₁ x'),
        unionHead Γ Γ₁ (unionParent parent parent₁ x')) = s(P k, P (k + 1))
  · obtain ⟨k, hk⟩ := hk
    obtain ⟨e₁, e₂⟩ := h.union_side h₁ hs hs' x' k hk
    rw [e₁, e₂]
  · simp only [not_exists, not_or] at hk
    have zero : ∀ p q, (∀ k, s(p, q) ≠ s(P k, P (k + 1))) → polygonTurns P p q = 0 := by
      intro p q hpq
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [if_neg, if_neg, sub_zero]
      · exact fun e => hpq k (by rw [e.1, e.2, Sym2.eq_swap])
      · exact fun e => hpq k (by rw [e.1, e.2])
    rw [zero _ _ fun k => (hk k).1, zero _ _ fun k => (hk k).2]

include hs hs' in
/-- Flows along a piece are those along its segment. -/
theorem pigmentFlow_piece (x' : Fin Γ'.numEdges ⊕ Fin Γ₁'.numEdges) (i : Fin N) :
    Γ'.pigmentFlow (γ ∘ parent) i (unionTail Γ' Γ₁' x') (unionHead Γ' Γ₁' x') =
        Γ.pigmentFlow γ i (unionTail Γ Γ₁ (unionParent parent parent₁ x'))
          (unionHead Γ Γ₁ (unionParent parent parent₁ x')) ∧
      Γ₁'.pigmentFlow (γ₁ ∘ parent₁) i (unionTail Γ' Γ₁' x') (unionHead Γ' Γ₁' x') =
        Γ₁.pigmentFlow γ₁ i (unionTail Γ Γ₁ (unionParent parent parent₁ x'))
          (unionHead Γ Γ₁ (unionParent parent parent₁ x')) := by
  set x := unionParent parent parent₁ x' with hx
  have back : ∀ (z' : Fin Γ'.numEdges ⊕ Fin Γ₁'.numEdges),
      s(unionTail Γ' Γ₁' z', unionHead Γ' Γ₁' z') =
        s(unionTail Γ' Γ₁' x', unionHead Γ' Γ₁' x') →
      s(unionTail Γ Γ₁ (unionParent parent parent₁ z'),
        unionHead Γ Γ₁ (unionParent parent parent₁ z')) =
          s(unionTail Γ Γ₁ x, unionHead Γ Γ₁ x) := by
    intro z' hz
    rcases Sym2.eq_iff.1 hz with ⟨a, b⟩ | hz
    · obtain ⟨a', b'⟩ := h.union_parent_ends h₁ hs a b
      rw [a', b']
    · exact absurd hz (hs'.not_against _ _)
  constructor
  · by_cases he : ∃ e, Γ.tail e = unionTail Γ Γ₁ x ∧ Γ.head e = unionHead Γ Γ₁ x
    · obtain ⟨e, et, eh⟩ := he
      obtain ⟨y', hy, yt, yh⟩ := h.exists_twin h₁ hs' x' (.inl e) et eh
      rcases y' with f | f <;> simp [unionParent] at hy
      rw [← et, ← eh, Γ.pigmentFlow_eq, ← yt, ← yh]
      exact (Γ'.pigmentFlow_eq _ _ f).trans (by simp [hy])
    · rw [Γ.pigmentFlow_eq_zero, Γ'.pigmentFlow_eq_zero]
      · intro f hf
        refine (Sym2.eq_iff.1 (back (.inl f) hf)).elim (fun e => he ⟨_, e⟩) fun e => ?_
        exact hs.not_against (.inl (parent f)) x e
      · intro e e'
        rcases Sym2.eq_iff.1 e' with e' | e'
        exacts [he ⟨e, e'⟩, hs.not_against (.inl e) x e']
  · by_cases he : ∃ e, Γ₁.tail e = unionTail Γ Γ₁ x ∧ Γ₁.head e = unionHead Γ Γ₁ x
    · obtain ⟨e, et, eh⟩ := he
      obtain ⟨y', hy, yt, yh⟩ := h.exists_twin h₁ hs' x' (.inr e) et eh
      rcases y' with f | f <;> simp [unionParent] at hy
      rw [← et, ← eh, Γ₁.pigmentFlow_eq, ← yt, ← yh]
      exact (Γ₁'.pigmentFlow_eq _ _ f).trans (by simp [hy])
    · rw [Γ₁.pigmentFlow_eq_zero, Γ₁'.pigmentFlow_eq_zero]
      · intro f hf
        refine (Sym2.eq_iff.1 (back (.inr f) hf)).elim (fun e => he ⟨_, e⟩) fun e => ?_
        exact hs.not_against (.inr (parent₁ f)) x e
      · intro e e'
        rcases Sym2.eq_iff.1 e' with e' | e'
        exacts [he ⟨e, e'⟩, hs.not_against (.inr e) x e']

include hs hs' in
/-- The pigments step round the quadrilateral in the subdivisions as in the webs. -/
theorem isPigmentStep_pullback (S : Finset (Fin N)) :
    IsPigmentStep (Γ := Γ') (Γ' := Γ₁') (γ ∘ parent) (γ₁ ∘ parent₁) S P ↔
      IsPigmentStep γ γ₁ S P := by
  -- it is enough to check the steps along the segments of the union
  have reduce : ∀ {Δ Δ₁ : PlaneWeb} (δ : Fin Δ.numEdges → Finset (Fin N))
      (δ₁ : Fin Δ₁.numEdges → Finset (Fin N)), IsSquareStep Δ Δ₁ P →
      (∀ (x : Fin Δ.numEdges ⊕ Fin Δ₁.numEdges) i,
        Δ₁.pigmentFlow δ₁ i (unionTail Δ Δ₁ x) (unionHead Δ Δ₁ x) =
          Δ.pigmentFlow δ i (unionTail Δ Δ₁ x) (unionHead Δ Δ₁ x) +
            if i ∈ S then polygonTurns P (unionTail Δ Δ₁ x) (unionHead Δ Δ₁ x) else 0) →
      IsPigmentStep δ δ₁ S P := by
    intro Δ Δ₁ δ δ₁ hΔ hall i p q
    by_cases hx : ∃ x, s(unionTail Δ Δ₁ x, unionHead Δ Δ₁ x) = s(p, q)
    · obtain ⟨x, hx⟩ := hx
      rcases Sym2.eq_iff.1 hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hall x i
      · have hsw : ∀ a b, polygonTurns P b a = -polygonTurns P a b := fun a b => by
          simp only [polygonTurns, ← Finset.sum_neg_distrib, neg_sub]
        rw [Δ₁.pigmentFlow_swap, Δ.pigmentFlow_swap, hsw, hall x i]
        split_ifs <;> ring
    · simp only [not_exists] at hx
      rw [Δ₁.pigmentFlow_eq_zero _ _ fun e => hx (.inr e),
        Δ.pigmentFlow_eq_zero _ _ fun e => hx (.inl e), polygonTurns, Finset.sum_eq_zero]
      · simp
      · intro k _
        obtain ⟨z, hz⟩ := hΔ.exists_segment k
        rw [if_neg, if_neg, sub_zero]
        · exact fun e => hx z (by rw [hz, e.1, e.2, Sym2.eq_swap])
        · exact fun e => hx z (by rw [hz, e.1, e.2])
  constructor
  · refine fun hst => reduce γ γ₁ hs fun x i => ?_
    obtain ⟨⟨x', rfl, -⟩, -⟩ := h.union_first_last h₁ x
    obtain ⟨e, e₁⟩ := h.pigmentFlow_piece h₁ hs hs' γ γ₁ x' i
    rw [← e, ← e₁, ← h.polygonTurns_piece h₁ hs hs' x']
    exact hst i _ _
  · refine fun hst => reduce _ _ hs' fun x' i => ?_
    obtain ⟨e, e₁⟩ := h.pigmentFlow_piece h₁ hs hs' γ γ₁ x' i
    rw [e, e₁, h.polygonTurns_piece h₁ hs hs' x']
    exact hst i _ _

include hs hs' in
open Classical in
/-- **Euler characteristics.**  Selected segments of the union, as pairs of ends, have the Euler
characteristic of their pieces. -/
theorem pairEuler_pullback (U : Finset (Sym2 (ℝ × ℝ)))
    (hU : ∀ ε ∈ U, ∃ x, s(unionTail Γ Γ₁ x, unionHead Γ Γ₁ x) = ε) :
    pairEuler ((Finset.univ.filter fun x' =>
        s(unionTail Γ Γ₁ (unionParent parent parent₁ x'),
          unionHead Γ Γ₁ (unionParent parent parent₁ x')) ∈ U).image
      fun x' => s(unionTail Γ' Γ₁' x', unionHead Γ' Γ₁' x')) = pairEuler U := by
  set X := Finset.univ.filter fun x' => s(unionTail Γ Γ₁ (unionParent parent parent₁ x'),
    unionHead Γ Γ₁ (unionParent parent parent₁ x')) ∈ U with hXdef
  have hX : ∀ x', x' ∈ X ↔ s(unionTail Γ Γ₁ (unionParent parent parent₁ x'),
      unionHead Γ Γ₁ (unionParent parent parent₁ x')) ∈ U := fun x' => by simp [X]
  set pair := fun x' => s(unionTail Γ' Γ₁' x', unionHead Γ' Γ₁' x') with hpair
  set last := fun x' : Fin Γ'.numEdges ⊕ Fin Γ₁'.numEdges =>
    unionHead Γ' Γ₁' x' = unionHead Γ Γ₁ (unionParent parent parent₁ x') with hlast
  -- pieces with one parent pair and one head have the same ends
  have same : ∀ {a b}, s(unionTail Γ Γ₁ (unionParent parent parent₁ a),
        unionHead Γ Γ₁ (unionParent parent parent₁ a)) =
      s(unionTail Γ Γ₁ (unionParent parent parent₁ b),
        unionHead Γ Γ₁ (unionParent parent parent₁ b)) →
      unionHead Γ' Γ₁' a = unionHead Γ' Γ₁' b → pair a = pair b := by
    intro a b e eh
    obtain ⟨et, ee⟩ := (Sym2.eq_iff.1 e).resolve_right (hs.not_against _ _)
    obtain ⟨-, -, ⟨s, hs0, hd⟩, -⟩ := h.union_piece h₁ a
    obtain ⟨-, -, ⟨t, ht0, hd'⟩, -⟩ := h.union_piece h₁ b
    rw [et, ee] at hd
    obtain ⟨e₁, e₂⟩ := hs'.ends_eq_of_parallel (sub_ne_zero.2 (union_tail_ne_head _).symm)
      hs0 ht0 hd hd' (Or.inr eh)
    simp only [pair, e₁, e₂]
  have parents : ∀ {a b}, pair a = pair b →
      unionHead Γ' Γ₁' a = unionHead Γ' Γ₁' b ∧
        unionTail Γ Γ₁ (unionParent parent parent₁ a) =
            unionTail Γ Γ₁ (unionParent parent parent₁ b) ∧
          unionHead Γ Γ₁ (unionParent parent parent₁ a) =
            unionHead Γ Γ₁ (unionParent parent parent₁ b) := by
    intro a b e
    obtain ⟨et, eh⟩ := (Sym2.eq_iff.1 e).resolve_right (hs'.not_against _ _)
    exact ⟨eh, h.union_parent_ends h₁ hs et eh⟩
  -- an old end is no inner point of a segment
  have inner : ∀ {p : ℝ × ℝ} {a}, (∃ y, unionTail Γ Γ₁ y = p ∨ unionHead Γ Γ₁ y = p) →
      p ∈ segment ℝ (unionTail Γ Γ₁ a) (unionHead Γ Γ₁ a) →
      p = unionTail Γ Γ₁ a ∨ p = unionHead Γ Γ₁ a := by
    rintro p a ⟨y, hy⟩ hp
    rcases hs.meet y a with ⟨e₁, e₂⟩ | hsub
    · exact hy.imp (fun e => e.symm.trans e₁) fun e => e.symm.trans e₂
    · refine (hsub ⟨?_, hp⟩).2.imp id Set.mem_singleton_iff.1
      rcases hy with rfl | rfl
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  -- the last pieces are as many as the segments
  set segPair := fun x' : Fin Γ'.numEdges ⊕ Fin Γ₁'.numEdges =>
    s(unionTail Γ Γ₁ (unionParent parent parent₁ x'),
      unionHead Γ Γ₁ (unionParent parent parent₁ x')) with hsegPair
  have hLast : ((X.filter last).image pair).card = U.card := by
    rw [card_image_eq_of_fibres (g := segPair) fun a ha b hb => ⟨fun e => by
      obtain ⟨-, et, eh⟩ := parents e
      simp only [segPair, et, eh], fun e => same e ?_⟩]
    · refine congrArg Finset.card (Finset.Subset.antisymm ?_ fun ε hε => ?_)
      · intro ε hε
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hε
        exact (hX a).1 (Finset.mem_filter.1 ha).1
      · obtain ⟨x, rfl⟩ := hU ε hε
        obtain ⟨-, a, rfl, hl⟩ := h.union_first_last h₁ x
        exact Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨(hX a).2 hε, hl⟩, rfl⟩
    · rw [(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2]
      exact ((Sym2.eq_iff.1 e).resolve_right (hs.not_against _ _)).2
  -- the others as many as the new points
  set new := (X.filter fun x' => ¬ last x').image fun x' => unionHead Γ' Γ₁' x' with hnew
  have hNotLast : ((X.filter fun x' => ¬ last x').image pair).card = new.card := by
    refine card_image_eq_of_fibres fun a ha b hb => ⟨fun e => (parents e).1, fun e => same ?_ e⟩
    rcases hs.meet (unionParent parent parent₁ a) (unionParent parent parent₁ b) with
      ⟨e₁, e₂⟩ | hsub
    · rw [e₁, e₂]
    · refine absurd (Set.mem_singleton_iff.1 ?_) (Finset.mem_filter.1 ha).2
      refine (hsub ⟨(h.union_piece h₁ a).2.1, ?_⟩).1.resolve_left (h.union_piece h₁ a).2.2.2.2
      exact e ▸ (h.union_piece h₁ b).2.1
  have hdisj : Disjoint ((X.filter last).image pair)
      ((X.filter fun x' => ¬ last x').image pair) := by
    simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_filter]
    rintro _ ⟨a, ⟨-, ha⟩, rfl⟩ ⟨b, ⟨-, hb⟩, e⟩
    obtain ⟨eh, -, eph⟩ := parents e
    exact hb (eh.trans (ha.trans eph.symm))
  have hsplit : X.image pair =
      (X.filter last).image pair ∪ (X.filter fun x' => ¬ last x').image pair := by
    rw [← Finset.image_union, Finset.filter_union_filter_not_eq]
  -- the points
  have hends : pairEnds (X.image pair) = pairEnds U ∪ new ∧ Disjoint (pairEnds U) new := by
    constructor
    · ext p
      simp only [mem_pairEnds, Finset.mem_image, Finset.mem_union, new, Finset.mem_filter]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, hp⟩
        have old : ∀ a, a ∈ X → last a → p = unionHead Γ' Γ₁' a → ∃ e ∈ U, p ∈ e :=
          fun a ha hl hp => ⟨_, (hX a).1 ha, by rw [hp, hl]; exact Sym2.mem_mk_right _ _⟩
        rcases Sym2.mem_iff.1 hp with rfl | rfl
        · by_cases hf : unionTail Γ' Γ₁' a = unionTail Γ Γ₁ (unionParent parent parent₁ a)
          · exact Or.inl ⟨_, (hX a).1 ha, by rw [hf]; exact Sym2.mem_mk_left _ _⟩
          · obtain ⟨b, hb, hb'⟩ := h.union_prev h₁ hf
            have hbX : b ∈ X := by rw [hX, hb]; exact (hX a).1 ha
            by_cases hl : last b
            · exact Or.inl (old b hbX hl hb'.symm)
            · exact Or.inr ⟨b, ⟨hbX, hl⟩, hb'⟩
        · by_cases hl : last a
          · exact Or.inl (old a ha hl rfl)
          · exact Or.inr ⟨a, ⟨ha, hl⟩, rfl⟩
      · rintro (⟨ε, hε, hp⟩ | ⟨a, ⟨ha, -⟩, rfl⟩)
        · obtain ⟨x, rfl⟩ := hU ε hε
          obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := h.union_first_last h₁ x
          rcases Sym2.mem_iff.1 hp with rfl | rfl
          · exact ⟨_, ⟨a, by rw [hX, ha]; exact hε, rfl⟩, by rw [← ha']; exact Sym2.mem_mk_left _ _⟩
          · exact ⟨_, ⟨b, by rw [hX, hb]; exact hε, rfl⟩,
              by rw [← hb']; exact Sym2.mem_mk_right _ _⟩
        · exact ⟨_, ⟨a, ha, rfl⟩, Sym2.mem_mk_right _ _⟩
    · simp only [Finset.disjoint_left, mem_pairEnds, new, Finset.mem_image, Finset.mem_filter]
      rintro p ⟨ε, hε, hp⟩ ⟨a, ⟨-, hal⟩, rfl⟩
      obtain ⟨x, rfl⟩ := hU ε hε
      obtain ⟨-, ah, -, -, ane'⟩ := h.union_piece h₁ a
      rcases inner ⟨x, (Sym2.mem_iff.1 hp).imp Eq.symm Eq.symm⟩ ah with e | e
      exacts [ane' e, hal e]
  unfold pairEuler
  rw [hends.1, Finset.card_union_of_disjoint hends.2, hsplit, Finset.card_union_of_disjoint hdisj,
    hLast, hNotLast]
  push_cast
  ring

end IsSubdivision

end GlFoam
