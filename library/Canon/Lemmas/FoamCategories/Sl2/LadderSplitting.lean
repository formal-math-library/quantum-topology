/-
Closed ladders over an increasing sequence of zeros and twos factor through the empty ladder.
-/
import Canon.Lemmas.FoamCategories.Sl2.FoamMoves
import Canon.Lemmas.FoamCategories.Sl2.LadderReduction

/-!
# Closed ladders split

Over an increasing sequence of labels `0` and `2`, such as `(0, …, 0, 2, …, 2)`, the identity foam
of every closed ladder is a sum of composites through the empty ladder.  So an evaluation of foams
that is faithful on the foams of the empty web is faithful on all closed webs.

## Main results

* `FoamCat.Sl2.factors_empty_of_closed`.
-/

open PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ}

/-- A rung with the uprights read from right to left, as a plain rung. -/
def Rung.toPlain (l : Rung m) : PlainRung :=
  (m - 2 - l.step.2, decide (l.step.1 = -1), l.label)

/-- The labels read from right to left, with zeros beyond the last upright. -/
def labelsRev (ℓ : Labels m) (k : ℕ) : ℤ :=
  if h : k < m then ((ℓ ⟨m - 1 - k, by omega⟩ : ℕ) : ℤ) else 0

/-- The labels read from right to left at an upright. -/
theorem labelsRev_rev (ℓ : Labels m) (j : Fin m) : labelsRev ℓ (m - 1 - j) = ((ℓ j : ℕ) : ℤ) := by
  have hj := j.isLt
  rw [labelsRev, dif_pos (by omega)]
  congr 3
  exact Fin.ext (show m - 1 - (m - 1 - (j : ℕ)) = j by omega)

/-- Labels are determined by their reading from right to left. -/
theorem labelsRev_injective : Function.Injective (labelsRev (m := m)) := by
  intro ℓ ℓ' h
  funext j
  have := congrFun h (m - 1 - j)
  rw [labelsRev_rev, labelsRev_rev] at this
  exact Fin.ext (by exact_mod_cast this)

/-- A rung moves its label from its source to its target. -/
theorem act_apply {l : Rung m} {ℓ ℓ' : Labels m} (h : l.act (some ℓ) = some ℓ') (j : Fin m) :
    ((ℓ' j : ℕ) : ℤ) = (ℓ j : ℕ) + (l.label : ℤ) *
      ((if j = l.step.target then 1 else 0) - if j = l.step.source then 1 else 0) := by
  simp only [Rung.act] at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  have hne := l.step.source_ne_target
  by_cases ht : j = l.step.target
  · subst ht
    rw [Function.update_self, if_pos rfl, if_neg (Ne.symm hne)]
    push_cast
    ring
  · rw [Function.update_of_ne ht, if_neg ht]
    by_cases hs : j = l.step.source
    · subst hs
      rw [Function.update_self, if_pos rfl]
      push_cast [Nat.cast_sub hc.1]
      ring
    · rw [Function.update_of_ne hs, if_neg hs]
      ring

/-- The labels above a rung, read from right to left. -/
theorem labelsRev_act {l : Rung m} {ℓ ℓ' : Labels m} (h : l.act (some ℓ) = some ℓ') (k : ℕ) :
    labelsRev ℓ' k = labelsRev ℓ k + PlainRung.delta l.toPlain k := by
  obtain ⟨⟨e, n⟩, hl⟩ : ∃ s, l.step = s := ⟨_, rfl⟩
  have hn := n.isLt
  by_cases hk : k < m
  · simp only [labelsRev, dif_pos hk, act_apply h, PlainRung.delta, Rung.toPlain, hl]
    rcases Int.units_eq_one_or e with rfl | rfl
    · have ht : (⟨m - 1 - k, by omega⟩ : Fin m) = Step.target (1, n) ↔ k = m - 2 - n + 1 := by
        simp [Step.target, Step.left, Fin.ext_iff]
        omega
      have hs : (⟨m - 1 - k, by omega⟩ : Fin m) = Step.source (1, n) ↔ k = m - 2 - n := by
        simp [Step.source, Step.right, Fin.ext_iff]
        omega
      rw [if_congr ht rfl rfl, if_congr hs rfl rfl,
        if_neg (show ¬decide ((1 : ℤˣ) = -1) = true by decide)]
      ring
    · have ht : (⟨m - 1 - k, by omega⟩ : Fin m) = Step.target (-1, n) ↔ k = m - 2 - n := by
        simp [Step.target, Step.right, Fin.ext_iff, show (-1 : ℤˣ) ≠ 1 by decide]
        omega
      have hs : (⟨m - 1 - k, by omega⟩ : Fin m) = Step.source (-1, n) ↔ k = m - 2 - n + 1 := by
        simp [Step.source, Step.left, Fin.ext_iff, show (-1 : ℤˣ) ≠ 1 by decide]
        omega
      rw [if_congr ht rfl rfl, if_congr hs rfl rfl,
        if_pos (show decide ((-1 : ℤˣ) = -1) = true by decide)]
  · simp only [labelsRev, dif_neg hk, PlainRung.delta, Rung.toPlain, hl]
    rw [if_neg (show k ≠ m - 2 - n by omega), if_neg (show k ≠ m - 2 - n + 1 by omega)]
    ring

/-- A ladder that avoids the zero object is valid when read from right to left. -/
theorem valid_toPlain {ℓ : Labels m} : ∀ {w : List (Rung m)} {ℓ' : Labels m},
    wordAct Rung.act w (some ℓ) = some ℓ' →
      PlainRung.Valid (w.map Rung.toPlain) (labelsRev ℓ) ∧
        PlainRung.labelsAfter (w.map Rung.toPlain) (labelsRev ℓ) = labelsRev ℓ'
  | [], ℓ', h => by
    obtain rfl := Option.some.inj h
    exact ⟨range_labelsRev ℓ, rfl⟩
  | l :: w, ℓ', h => by
    rw [wordAct_cons] at h
    rcases hw : wordAct Rung.act w (some ℓ) with _ | μ
    · simp [hw] at h
    · rw [hw] at h
      obtain ⟨hv, he⟩ := valid_toPlain hw
      have hl : ∀ k, PlainRung.labelsAfter ((l :: w).map Rung.toPlain) (labelsRev ℓ) k =
          labelsRev ℓ' k := fun k => by
        simp only [List.map_cons, PlainRung.labelsAfter, he, labelsRev_act h]
      refine ⟨⟨?_, hv, fun k => ?_⟩, funext hl⟩
      · cases l <;> simp [Rung.toPlain, Rung.label]
      · have := hl k
        simp only [List.map_cons] at this ⊢
        rw [this]
        exact range_labelsRev ℓ' k
where
  /-- Labels lie in `[0, 2]`. -/
  range_labelsRev (ℓ : Labels m) (k : ℕ) : 0 ≤ labelsRev ℓ k ∧ labelsRev ℓ k ≤ 2 := by
    unfold labelsRev
    split_ifs with h
    · have := (ℓ ⟨m - 1 - k, by omega⟩).isLt
      omega
    · omega

/-- A rung with a given plain rung of label one and raising, read from right to left. -/
theorem eq_single_of_toPlain {l : Rung m} {i : ℕ} (h : l.toPlain = (i, true, 1)) :
    ∃ n : Fin (m - 1), l = .single (-1, n) ∧ i = m - 2 - n := by
  cases l with
  | double a => simp [Rung.toPlain, Rung.label] at h
  | single a =>
    simp only [Rung.toPlain, Rung.step, Rung.label, Prod.mk.injEq, and_true] at h
    exact ⟨a.2, by rw [← of_decide_eq_true h.2], h.1.symm⟩

/-- A rung with a given plain rung of label one and lowering, read from right to left. -/
theorem eq_single_of_toPlain' {l : Rung m} {i : ℕ} (h : l.toPlain = (i, false, 1)) :
    ∃ n : Fin (m - 1), l = .single (1, n) ∧ i = m - 2 - n := by
  cases l with
  | double a => simp [Rung.toPlain, Rung.label] at h
  | single a =>
    simp only [Rung.toPlain, Rung.step, Rung.label, Prod.mk.injEq, and_true] at h
    exact ⟨a.2, by rw [← (Int.units_eq_one_or a.1).resolve_right (of_decide_eq_false h.2)],
      h.1.symm⟩

variable {ℓ : Labels m}

variable [FoamRelations m]

/-- A ladder of rungs labelled `1` only. -/
def AllSingle (w : List (Rung m)) : Prop :=
  ∀ l ∈ w, l.label = 1

/-- Every ladder factors through a ladder of rungs labelled `1`. -/
theorem factors_allSingle (x : Option (Labels m)) :
    ∀ w : List (Rung m), Factors {v | AllSingle v} x w
  | [] => factors_of_mem (by simp [AllSingle])
  | l :: w => by
    have h := (factors_allSingle x w).whisk [l] []
    simp only [List.singleton_append, List.append_nil] at h
    refine h.trans ?_
    rintro _ ⟨v, hv, rfl⟩
    cases l with
    | single a => exact factors_of_mem (by simpa [AllSingle, Rung.label] using hv)
    | double a =>
      have h' := (factors_double (x := wordAct Rung.act v x) a).whisk [] v
      simp only [List.nil_append, List.singleton_append, Set.image_singleton] at h'
      refine h'.trans fun u hu => ?_
      obtain rfl : u = [.single a, .single a] ++ v := by simpa using hu
      exact factors_of_mem (by simpa [AllSingle, Rung.label] using hv)

/-- Only members with the right labels above matter. -/
theorem Factors.of_sameEnd {S : Set (List (Rung m))} {x : Option (Labels m)}
    {w : List (Rung m)} (h : Factors S x w) :
    Factors {u | u ∈ S ∧ wordAct Rung.act u x = wordAct Rung.act w x} x w := by
  obtain ⟨s, hs, i, hi, hsum⟩ := Submodule.mem_sup.1 h
  rw [Factors, ← hsum]
  refine add_mem ?_ (ideal_le_throughSet hi)
  clear hsum
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨u, hu, α, β, hα, hβ, rfl⟩ := hs
    by_cases he : wordAct Rung.act u x = wordAct Rung.act w x
    · exact mul_mem_throughSet (by exact ⟨hu, he⟩) hα hβ
    · have h0 : α = 0 := by
        refine (Submodule.mem_bot ℤ).1 (Submodule.span_le.2 ?_ hα)
        rintro _ ⟨d, hd, -⟩
        exact absurd hd.wordAct_eq.symm he
      simp [h0]
  | zero => simp
  | add s s' _ _ ih ih' => exact add_mem ih ih'
  | smul r s _ ih => exact Submodule.smul_mem _ r ih

/-- The moves of closed ladders of rungs labelled `1`, as factorisations. -/
theorem factors_move {x : Option (Labels m)} {μ : Labels m} (hx : x = some μ)
    {b₁ b₂ : List PlainRung} {c : Bool} {u : List (Rung m)} (hu : u.map Rung.toPlain = b₁)
    (hs : AllSingle u) (hm : PlainRung.Move (labelsRev μ) b₁ b₂ c) :
    ∃ u' : List (Rung m), u'.map Rung.toPlain = b₂ ∧ AllSingle u' ∧ Factors {u'} x u := by
  cases hm with
  | exchange i j r s hij =>
    obtain ⟨k, l, rfl, hk, hl⟩ : ∃ k l, u = [k, l] ∧ k.toPlain = (i, true, r) ∧
        l.toPlain = (j, false, s) := by
      rcases u with _ | ⟨k, _ | ⟨l, _ | _⟩⟩ <;> simp at hu
      exact ⟨k, l, rfl, hu.1, hu.2⟩
    obtain rfl : 1 = r := by simpa [Rung.toPlain, hs k (by simp)] using congrArg (fun p => p.2.2) hk
    obtain rfl : 1 = s := by simpa [Rung.toPlain, hs l (by simp)] using congrArg (fun p => p.2.2) hl
    obtain ⟨n, rfl, rfl⟩ := eq_single_of_toPlain hk
    obtain ⟨n', rfl, rfl⟩ := eq_single_of_toPlain' hl
    exact ⟨[.single (1, n'), .single (-1, n)], by simp [hk, hl], by simp [AllSingle, Rung.label],
      factors_exchange _ _ (fun e => hij (by rw [show n = n' from e]))
        fun e => absurd e.1 (show (-1 : ℤˣ) ≠ 1 by decide)⟩
  | swap i h h' =>
    obtain ⟨n, rfl, hi⟩ := pair_of_toPlain hu
    subst hi
    refine ⟨[.single (Step.reverse (-1, n)), .single (-1, n)], ?_,
      by simp [AllSingle, Rung.label], factors_square (-1, n) hx ?_ ?_⟩
    · simp [Rung.toPlain, Rung.step, Rung.label, Step.reverse, show (1 : ℤˣ) ≠ -1 by decide]
    · exact Fin.ext (by have := (labelsRev_node μ n).2; omega)
    · exact Fin.ext (by have := (labelsRev_node μ n).1; omega)
  | cancel i h =>
    obtain ⟨n, rfl, hi⟩ := pair_of_toPlain hu
    subst hi
    refine ⟨[], rfl, by simp [AllSingle], factors_tube (-1, n) hx ?_⟩
    have := (labelsRev_node μ n).1
    have := (labelsRev_node μ n).2
    omega
  | circle i h h' =>
    obtain ⟨n, rfl, hi⟩ := pair_of_toPlain hu
    subst hi
    refine ⟨[], rfl, by simp [AllSingle], factors_neck (-1, n) hx ?_ ?_⟩
    · exact Fin.ext (by have := (labelsRev_node μ n).2; omega)
    · exact Fin.ext (by have := (labelsRev_node μ n).1; omega)
  | cancelThick i h h' => exact absurd hs (not_allSingle_of_thick hu (by simp))
  | lowerThin i h h' => exact absurd hs (not_allSingle_of_thick hu (by simp))
  | raiseThin i h h' => exact absurd hs (not_allSingle_of_thick hu (by simp))
where
  /-- A raising rung after a lowering one at one node, read from right to left. -/
  pair_of_toPlain {i : ℕ} {u : List (Rung m)}
      (hu : u.map Rung.toPlain = [(i, true, 1), (i, false, 1)]) :
      ∃ n : Fin (m - 1), u = [.single (-1, n), .single (Step.reverse (-1, n))] ∧
        i = m - 2 - n := by
    rcases u with _ | ⟨k, _ | ⟨l, _ | _⟩⟩ <;> simp at hu
    obtain ⟨n, rfl, hi⟩ := eq_single_of_toPlain hu.1
    obtain ⟨n', rfl, hi'⟩ := eq_single_of_toPlain' hu.2
    obtain rfl : n = n' := Fin.ext (by have := n.isLt; have := n'.isLt; omega)
    exact ⟨n, by simp [Step.reverse], hi⟩
  /-- The labels at a node, read from right to left. -/
  labelsRev_node (μ : Labels m) (n : Fin (m - 1)) :
      labelsRev μ (m - 2 - n) = ((μ (Step.target (-1, n)) : ℕ) : ℤ) ∧
        labelsRev μ (m - 2 - n + 1) = ((μ (Step.source (-1, n)) : ℕ) : ℤ) := by
    have := n.isLt
    rw [← labelsRev_rev μ (Step.target (-1, n)), ← labelsRev_rev μ (Step.source (-1, n))]
    simp only [Step.target, Step.source, show (-1 : ℤˣ) ≠ 1 by decide, if_false, Step.left,
      Step.right]
    exact ⟨congrArg _ (by omega), congrArg _ (by omega)⟩
  /-- A ladder with a thick plain rung is not made of rungs labelled `1`. -/
  not_allSingle_of_thick {b : List PlainRung} {u : List (Rung m)}
      (hu : u.map Rung.toPlain = b) (hb : ∃ p ∈ b, p.2.2 = 2) : ¬AllSingle u := by
    obtain ⟨p, hp, h2⟩ := hb
    subst hu
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hp
    intro h
    simp [Rung.toPlain, h l hl] at h2

/-- **Closed ladders split.** Over an increasing sequence of zeros and twos the identity of every
closed ladder is a sum of composites through the empty ladder. -/
theorem factors_empty_of_closed (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) (hmono : Monotone ℓ)
    {w : List (Rung m)} (hw : wordAct Rung.act w (some ℓ) = some ℓ) :
    Factors {[]} (some ℓ) w := by
  have hrev02 : ∀ k, labelsRev ℓ k = 0 ∨ labelsRev ℓ k = 2 := fun k => by
    unfold labelsRev
    split_ifs with hk
    · rcases h02 ⟨m - 1 - k, by omega⟩ with e | e <;> simp [e]
    · exact Or.inl rfl
  have hanti : ∀ k, labelsRev ℓ (k + 1) ≤ labelsRev ℓ k := fun k => by
    unfold labelsRev
    split_ifs with h1 h2
    · have h : (⟨m - 1 - (k + 1), by omega⟩ : Fin m) ≤ (⟨m - 1 - k, by omega⟩ : Fin m) :=
        Fin.mk_le_mk.2 (by omega)
      exact Int.ofNat_le.2 (hmono h)
    · omega
    · omega
    · rfl
  suffices H : ∀ (v : List PlainRung), PlainRung.Valid v (labelsRev ℓ) →
      PlainRung.labelsAfter v (labelsRev ℓ) = labelsRev ℓ → ∀ u : List (Rung m),
        u.map Rung.toPlain = v → AllSingle u → Factors {[]} (some ℓ) u by
    refine (factors_allSingle _ w).of_sameEnd.trans ?_
    rintro u ⟨hu, he⟩
    rw [hw] at he
    exact H _ (valid_toPlain he).1 (valid_toPlain he).2 u rfl hu
  intro v hv hv'
  refine PlainRung.closed_induction hrev02 hanti (P := fun v => ∀ u : List (Rung m),
    u.map Rung.toPlain = v → AllSingle u → Factors {[]} (some ℓ) u)
    (fun u hu _ => factors_of_mem (List.map_eq_nil_iff.1 hu)) ?_ v hv hv'
  intro p b₁ b₂ q c hmove _ _ ih u hu hs
  obtain ⟨u₁₂, u₃, rfl, hu₁₂, hq⟩ := List.map_eq_append_iff.1 hu
  obtain ⟨u₁, u₂, rfl, hp, hb⟩ := List.map_eq_append_iff.1 hu₁₂
  rcases hμ : wordAct Rung.act u₃ (some ℓ) with _ | μ
  · refine factors_of_none ?_
    rw [wordAct_append, hμ]
    exact wordAct_none _
  · rw [← hq, (valid_toPlain hμ).2] at hmove
    obtain ⟨u₂', hb', hs', hfac⟩ := factors_move hμ hb
      (fun l hl => hs l (by simp [hl])) hmove
    refine (hfac.whisk u₁ u₃).trans ?_
    simp only [Set.image_singleton, Set.mem_singleton_iff, forall_eq]
    refine ih _ (by simp [hp, hb', hq]) fun l hl => ?_
    rcases List.mem_append.1 hl with hl | hl
    · rcases List.mem_append.1 hl with hl | hl
      · exact hs l (by simp [hl])
      · exact hs' l hl
    · exact hs l (by simp [hl])
where
  /-- The zero object absorbs every word. -/
  wordAct_none : ∀ v : List (Rung m), wordAct Rung.act v none = none
    | [] => rfl
    | l :: v => by rw [wordAct_cons, wordAct_none v]; rfl

end FoamCat.Sl2
