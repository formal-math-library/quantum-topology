/-
Labels that run along the strands of a framed link are constant on its components.
-/
import Canon.Lemmas.Checks.FramedTangleArcs
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.LabelledLayers
import Canon.Lemmas.FoamCategories.Kirby.Windows.Turns

/-!
# Labels of components

The parallels of a framed link are labelled at all levels of its diagram, below and above the level,
in such a way that the labels run along the strands of each layer and agree on the two sides of each
point but the marked ones.  Then all points of a component have the same labels.

## Main results

* `FoamCat.exists_name_of_strand`: each strand of a diagram without ends lies on a component.
* `FoamCat.exists_componentLabels`: the labels of a component.
-/

open Diagram.Layered

namespace FoamCat

variable {r : ℕ} {β : Type*} {T : FramedTangle r [] []}

/-- There are strands only between the first and the last layer of a diagram without ends. -/
theorem level_of_strand {j s : ℕ} {y : TangleStrand r}
    (h : (levelWord [] T.layers j)[s]? = some y) : 0 < j ∧ j < T.layers.length := by
  refine ⟨Nat.pos_of_ne_zero ?_, Nat.lt_of_not_le fun hj => ?_⟩
  · rintro rfl
    simp [levelWord] at h
  · rcases hj.eq_or_lt with rfl | hj
    · simp [(levelWord_eq T.isPath).2] at h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hj)
      simp [levelWord, List.getElem?_eq_none (Nat.le_of_lt_succ hj)] at h

/-- A strand at a level is the end of segments above and below the level. -/
theorem exists_segments_of_strand {j s : ℕ} {y : TangleStrand r}
    (h : (levelWord [] T.layers j)[s]? = some y) :
    (∃ t σ, segmentAt T.layers (j, t) = some σ ∧ (σ.tail = (j, s) ∨ σ.head = (j, s))) ∧
      ∃ i t σ, j = i + 1 ∧ segmentAt T.layers (i, t) = some σ ∧
        (σ.tail = (j, s) ∨ σ.head = (j, s)) := by
  obtain ⟨h₀, h₁⟩ := level_of_strand h
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₀.ne'
  have hl := List.getElem?_eq_getElem h₁
  have hl' := List.getElem?_eq_getElem (Nat.lt_of_succ_lt h₁)
  have hs := (List.getElem?_eq_some_iff.1 h).1
  constructor
  · exact (exists_segment_of_mem (p := s) hl).1 (by rwa [(levelWord_eq T.isPath).1 _ _ hl] at hs)
  · obtain ⟨t, σ, h⟩ := (exists_segment_of_mem (p := s) hl').2
      (by simpa [levelWord, hl'] using hs)
    exact ⟨i, t, σ, rfl, h⟩

/-- **Each strand of a diagram without ends lies on a component.** -/
theorem exists_name_of_strand {j s : ℕ} {y : TangleStrand r}
    (h : (levelWord [] T.layers j)[s]? = some y) : ∃ i, y.1 = some i := by
  refine Option.ne_none_iff_exists'.1 fun hy => ?_
  obtain ⟨⟨t, σ, hσ, hX⟩, -⟩ := exists_segments_of_strand h
  have e := (strand_of_end T.isPath hσ hX).symm.trans h
  obtain ⟨path, hrun, hmem, hhead, -⟩ := Checks.FramedTangleArcs.exists_arc T hσ
    (by rw [← hy, ← Option.some_injective _ e])
  obtain ⟨a, q, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hmem)
  obtain ⟨α, hα, -⟩ := hrun.2.2 a List.mem_cons_self
  obtain ⟨h₀, h₁⟩ := level_of_strand (strand_of_end T.isPath hα (Or.inl rfl))
  rcases hhead a α rfl hα with h | h <;> omega

variable (M : TangleMarking T) {below above : ℕ → List (List β)}

/-- **The labels of a component.**  Labels that run along the strands of each layer and agree below
and above each point but the marked ones are the same at all points of a component. -/
theorem exists_componentLabels
    (hlayer : ∀ j l, T.layers[j]? = some l → LayerRuns l (above j) (below (j + 1)))
    (hoff : ∀ j s, (∀ i, M.point i ≠ (j, s)) → (below j)[s]? = (above j)[s]?) :
    ∃ K : Fin r → Option (List β), ∀ (j s : ℕ) (i : Fin r) (up : Bool),
      (levelWord [] T.layers j)[s]? = some (some i, up) →
      (below j)[s]? = (K i).map (fun X => if up then X else X.reverse) ∧
        (above j)[s]? = (K i).map fun X => if up then X else X.reverse := by
  -- the labels of a segment, read where it begins and where it ends
  let F (s : ℕ × ℕ) : Option (List β) := (segmentAt T.layers s).bind fun σ =>
    if σ.tail.1 = s.1 then (above s.1)[σ.tail.2]?
    else ((below (s.1 + 1))[σ.tail.2]?).map List.reverse
  have hT : ∀ s σ, segmentAt T.layers s = some σ → F s =
      if σ.tail.1 = s.1 then (above s.1)[σ.tail.2]?
      else ((below (s.1 + 1))[σ.tail.2]?).map List.reverse := fun s σ hσ => by simp [F, hσ]
  have hH : ∀ s σ, segmentAt T.layers s = some σ → F s =
      if σ.head.1 = s.1 then ((above s.1)[σ.head.2]?).map List.reverse
      else (below (s.1 + 1))[σ.head.2]? := fun s σ hσ => by
    obtain ⟨l, hl, hσ'⟩ := segmentAt_eq_some.1 hσ
    rw [hT s σ hσ, (hlayer _ l hl).segment hσ']
  -- they are the same all along a component
  have hconst : ∀ i x, (hx : x < (M.path i).length) → F (M.path i)[x] =
      F ((M.path i)[0]'(Nat.zero_lt_of_lt hx)) := by
    intro i x
    induction x with
    | zero => exact fun _ => rfl
    | succ x ih =>
      intro hx
      have hx' := Nat.lt_of_succ_lt hx
      obtain ⟨σ, hσ, -, -, eσ⟩ := M.exists_pathSegment i hx'
      obtain ⟨τ, hτ, -, eτ, -⟩ := M.exists_pathSegment i hx
      have hQ : ∀ i', M.point i' ≠ σ.head := fun i' h => by
        rw [eσ, ← M.pathPoint_zero] at h
        have := (M.pathPoint_inj i' (Nat.zero_lt_of_lt (M.one_lt_length_path i')) hx h).2
        omega
      rw [← ih hx', hT _ τ hτ, hH _ σ hσ, eτ, ← eσ]
      -- the two segments are on the two sides of their common point
      have e := (strand_of_end T.isPath hσ (Or.inr rfl)).symm.trans
        (strand_of_end T.isPath hτ (Q := σ.head) (Or.inl (eτ.trans eσ.symm)))
      simp only [eτ.trans eσ.symm, (segmentAt_ends hσ).1, decide_false, decide_true,
        Option.some.injEq, Prod.mk.injEq] at e
      have h₁ := (segmentAt_ends hσ).2.2.1
      have h₂ := (segmentAt_ends hτ).2.1
      rw [eτ.trans eσ.symm] at h₂
      have h := hoff σ.head.1 σ.head.2 hQ
      by_cases hs : σ.head.1 = (M.path i)[x].1
      · have ht : σ.head.1 ≠ (M.path i)[x + 1].1 := fun ht => by simp [← hs, ← ht] at e
        have ht' := h₂.resolve_left ht
        rw [if_neg ht, if_pos hs, ← ht', ← hs, h]
      · have ht : σ.head.1 = (M.path i)[x + 1].1 := by
          by_contra ht
          have hne : τ.head ≠ σ.head := fun h =>
            (segmentAt_ends hτ).1 ((eτ.trans eσ.symm).trans h.symm)
          simp [hs, ht, hne] at e
        have hs' := h₁.resolve_left hs
        rw [if_pos ht, if_neg hs, ← ht, ← hs', h]
  refine ⟨fun i => F ((M.path i)[0]'(Nat.zero_lt_of_lt (M.one_lt_length_path i))),
    fun j s i up h => ?_⟩
  have hK : ∀ t σ, segmentAt T.layers t = some σ → (σ.tail = (j, s) ∨ σ.head = (j, s)) →
      F t = F ((M.path i)[0]'(Nat.zero_lt_of_lt (M.one_lt_length_path i))) ∧
        up = if j = t.1 then decide (σ.tail = (j, s)) else decide (σ.head = (j, s)) := by
    intro t σ hσ hX
    have e := (strand_of_end T.isPath hσ hX).symm.trans h
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨x, hx, rfl⟩ := List.mem_iff_getElem.1 ((M.isCircuit i).2 t σ hσ e.1)
    exact ⟨hconst i x hx, e.2.symm⟩
  obtain ⟨⟨t, σ, hσ, hX⟩, j', t', σ', rfl, hσ', hX'⟩ := exists_segments_of_strand h
  obtain ⟨e, rfl⟩ := hK _ σ hσ hX
  obtain ⟨e', h'⟩ := hK _ σ' hσ' hX'
  simp only [Nat.succ_ne_self, if_false, if_true] at h' ⊢
  constructor
  · rw [h', ← e']
    by_cases hh : σ'.head = (j' + 1, s)
    · rw [hH _ σ' hσ', hh]
      simp
    · rw [hT _ σ' hσ', hX'.resolve_right hh]
      simp [hh]
  · rw [← e]
    by_cases hh : σ.tail = (j' + 1, s)
    · rw [hT _ σ hσ, hh]
      simp
    · rw [hH _ σ hσ, hX.resolve_left hh]
      simp [hh]

end FoamCat
