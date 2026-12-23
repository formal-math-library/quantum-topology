/-
The code of an antiparallel bigon pulled straight.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BigonStraighten

/-!
# The code of the straightened diagram

In the diagram with an antiparallel bigon pulled straight an arc is a row of arcs of the old
diagram through the two crossings, and a component without crossings is an old one or a cycle of
arcs through the two crossings alone.  So the straightened diagram is the old one with these
crossings erased, and has the code of any other diagram that is this.

* `GlFoam.DrawnDiagram.IsAntiBigon.erasureMatch_straightened`: the two crossings are erased.
* `GlFoam.DrawnDiagram.ErasureMatch.exists_codeMatch`: erasures of the same crossings correspond.
* `GlFoam.DrawnDiagram.SecondAntiMatch.exists_codeMatch`: the diagram without the bigon
  corresponds to the bigon pulled straight.
-/

namespace GlFoam

namespace DrawnDiagram

variable (D : DrawnDiagram)

/-- The segments after the segment of a crossing lie along the arcs that follow it. -/
theorem exists_iterate_strand (y : Fin D.numCrossings × Bool) :
    ∀ n, ∃ m k, D.succEdge^[n] (D.strand y) = D.arcSegment ⟨D.arcEnd^[m] y, k⟩
  | 0 => ⟨0, 0, rfl⟩
  | n + 1 => by
    obtain ⟨m, k, hk⟩ := exists_iterate_strand y n
    rw [Function.iterate_succ_apply', hk, succEdge_arcSegment]
    split_ifs with h
    · exact ⟨m, _, rfl⟩
    · exact ⟨m + 1, 0, by rw [Function.iterate_succ_apply']; rfl⟩

/-- Segments of crossings in one component are joined by arcs. -/
theorem exists_arcEnd_iterate {y z : Fin D.numCrossings × Bool}
    (h : D.succEdge.SameCycle (D.strand y) (D.strand z)) : ∃ m, D.arcEnd^[m] y = z := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  obtain ⟨m, k, hk⟩ := D.exists_iterate_strand y n
  rw [← Equiv.Perm.coe_pow] at hk
  have he : (⟨D.arcEnd^[m] y, k⟩ : Σ x, Fin (D.arcLength x + 1)) = ⟨z, 0⟩ :=
    D.arcSegment_injective (hk.symm.trans hn)
  exact ⟨m, congrArg Sigma.fst he⟩

/-- The segment of a crossing and the end of its arc lie in one component. -/
theorem sameCycle_arcEnd (y : Fin D.numCrossings × Bool) :
    D.succEdge.SameCycle (D.strand y) (D.strand (D.arcEnd y)) :=
  ⟨(D.arcLength y + 1 : ℕ), by rw [zpow_natCast, Equiv.Perm.coe_pow, D.strand_arcEnd]⟩

/-- Arcs come back. -/
theorem exists_iterate_arcEnd (y : Fin D.numCrossings × Bool) :
    ∃ n, D.arcEnd^[n + 1] y = y := by
  refine ⟨orderOf D.arcPerm - 1, ?_⟩
  show (⇑D.arcPerm)^[orderOf D.arcPerm - 1 + 1] y = y
  rw [Nat.sub_add_cancel (orderOf_pos D.arcPerm), ← Equiv.Perm.coe_pow, pow_orderOf_eq_one,
    Equiv.Perm.one_apply]

namespace IsAntiBigon

/-- The pieces come in two rows, one of the lower and one of the upper points. -/
theorem row_table : ∀ l : Bool, ∀ i : Fin 8, i ≠ 2 → i ≠ 3 →
    (startIndex l i ∈ ([0, 1, 4, 5] : List (Fin 8)) ↔
      finishIndex l i ∈ ([0, 1, 4, 5] : List (Fin 8))) := by
  decide

/-- At most two more pieces lead from a piece to a corner. -/
theorem corner_table : ∀ l : Bool, ∀ i : Fin 8, i ≠ 2 ∧ i ≠ 3 →
    finishIndex l i < 4 ∨ ∃ j j' : Fin 8, (j ≠ 2 ∧ j ≠ 3) ∧ (j' ≠ 2 ∧ j' ≠ 3) ∧
      startIndex l j = finishIndex l i ∧
      (finishIndex l j < 4 ∨ startIndex l j' = finishIndex l j ∧ finishIndex l j' < 4) := by
  decide

/-- The three pieces below and the three above. -/
theorem three_table : ∀ l : Bool,
    (∃ i j k : Fin 8, (i ≠ 2 ∧ i ≠ 3) ∧ (j ≠ 2 ∧ j ≠ 3) ∧ (k ≠ 2 ∧ k ≠ 3) ∧
      startIndex l i = (bif l then 1 else 0) ∧ finishIndex l i = startIndex l j ∧
        finishIndex l j = startIndex l k ∧ finishIndex l k = (bif l then 0 else 1)) ∧
      ∃ i j k : Fin 8, (i ≠ 2 ∧ i ≠ 3) ∧ (j ≠ 2 ∧ j ≠ 3) ∧ (k ≠ 2 ∧ k ≠ 3) ∧
        startIndex l i = (bif l then 3 else 2) ∧ finishIndex l i = startIndex l j ∧
          finishIndex l j = startIndex l k ∧ finishIndex l k = (bif l then 2 else 3) := by
  decide

variable {D} {A B : Fin D.numCrossings} {l : Bool}

/-- A plain segment of the straightened diagram leads from the first name to the second. -/
def Hop (A B : Fin D.numCrossings) (l : Bool)
    (n n' : Fin D.numEdges ⊕ Fin D.numCrossings × Fin 8) : Prop :=
  ∃ x, IsKept A B x ∧ D.IsPossible x ∧ startName A B l x = n ∧ finishName A B l x = n'

/-- Plain segments lead from the first name to the second. -/
abbrev Leads (A B : Fin D.numCrossings) (l : Bool) :
    Fin D.numEdges ⊕ Fin D.numCrossings × Fin 8 →
      Fin D.numEdges ⊕ Fin D.numCrossings × Fin 8 → Prop :=
  Relation.ReflTransGen (Hop A B l)

/-- A plain segment is kept. -/
theorem isKept_of_isPlain {e : Fin D.numEdges} (he : D.IsPlain e) : IsKept A B (.inl e) :=
  fun c b _ h => D.not_isPlain_strand (c, b) (h ▸ he)

/-- A plain segment off the sides leads forwards. -/
theorem hop_edge {e : Fin D.numEdges} (he : D.IsPlain e)
    (hm : .inl e ∉ D.bigonPieces l true A B) : Hop A B l (.inl e) (.inl (D.succEdge e)) :=
  ⟨.inl e, isKept_of_isPlain he, fun _ h => Sum.inl_injective h ▸ he, by simp [startName, hm],
    by simp [finishName, hm]⟩

/-- A plain segment of a side leads backwards. -/
theorem hop_back {e : Fin D.numEdges} (hm : .inl e ∈ D.bigonPieces l true A B) :
    Hop A B l (.inl (D.succEdge e)) (.inl e) := by
  have he : D.IsPlain e := by
    rcases mem_pieces hm with ⟨e', h, hp⟩ | ⟨d, i, h, -⟩
    exacts [Sum.inl_injective h ▸ hp, absurd h Sum.inl_ne_inr]
  exact ⟨.inl e, isKept_of_isPlain he, fun _ h => Sum.inl_injective h ▸ he, by simp [startName, hm],
    by simp [finishName, hm]⟩

/-- A piece of a ladder leads from its start to its finish. -/
theorem hop_piece {c : Fin D.numCrossings} (hc : c = A ∨ c = B) {i : Fin 8}
    (hi : i ≠ 2 ∧ i ≠ 3) :
    Hop A B l (D.nodeName c (startIndex l i)) (D.nodeName c (finishIndex l i)) :=
  ⟨.inr (c, i), ⟨hc, hi⟩, fun _ h => absurd h Sum.inr_ne_inl, rfl, rfl⟩

/-- Three pieces lead through a crossing below, and three above. -/
theorem leads_through {c : Fin D.numCrossings} (hc : c = A ∨ c = B) :
    Leads A B l (.inl (D.strand (c, !l))) (.inl (D.strand (c, l))) ∧
      Leads A B l (.inl (D.succEdge (D.strand (c, !l)))) (.inl (D.succEdge (D.strand (c, l)))) := by
  obtain ⟨⟨i, j, k, hi, hj, hk, e₁, e₂, e₃, e₄⟩,
    ⟨i', j', k', hi', hj', hk', e₁', e₂', e₃', e₄'⟩⟩ := three_table l
  constructor
  · have h := ((Relation.ReflTransGen.single (hop_piece (l := l) hc hi)).tail
      (e₂ ▸ hop_piece (l := l) hc hj)).tail (e₃ ▸ hop_piece (l := l) hc hk)
    rw [e₁, e₄] at h
    cases l <;> exact h
  · have h := ((Relation.ReflTransGen.single (hop_piece (l := l) hc hi')).tail
      (e₂' ▸ hop_piece (l := l) hc hj')).tail (e₃' ▸ hop_piece (l := l) hc hk')
    rw [e₁', e₄'] at h
    cases l <;> exact h

/-- Along an arc that is no side plain segments lead forwards. -/
theorem leads_arc {z : Fin D.numCrossings × Bool} (hz : (z.1 = A ∨ z.1 = B) → z.2 ≠ !l) :
    Leads A B l (.inl (D.succEdge (D.strand z))) (.inl (D.strand (D.arcEnd z))) := by
  suffices h : ∀ k ≤ D.arcLength z, Leads A B l (.inl (D.succEdge (D.strand z)))
      (.inl (D.succEdge^[k + 1] (D.strand z))) by
    simpa [D.strand_arcEnd] using h _ le_rfl
  intro k hk
  induction k with
  | zero => exact .refl
  | succ k ih =>
    rw [Function.iterate_succ_apply' D.succEdge (k + 1)]
    refine (ih (by omega)).tail (hop_edge (D.isPlain_iterate (by omega)) fun hm => ?_)
    obtain ⟨c, hc, j, hj⟩ := inl_mem_pieces_iff.1 hm
    have he : (⟨(c, !l), ⟨j.val + 1, by omega⟩⟩ : Σ x, Fin (D.arcLength x + 1)) =
        ⟨z, ⟨k + 1, by omega⟩⟩ := D.arcSegment_injective hj
    have hcz : ((c, !l) : Fin D.numCrossings × Bool) = z := congrArg Sigma.fst he
    subst hcz
    exact hz hc rfl

/-- Along a side they lead backwards. -/
theorem leads_back {c : Fin D.numCrossings} (hc : c = A ∨ c = B) :
    ∀ {k}, k ≤ D.arcLength (c, !l) → Leads A B l
      (.inl (D.succEdge^[k + 1] (D.strand (c, !l)))) (.inl (D.succEdge (D.strand (c, !l))))
  | 0, _ => .refl
  | k + 1, hk => by
    rw [Function.iterate_succ_apply' D.succEdge (k + 1)]
    exact .head (hop_back (inl_mem_pieces_iff.2 ⟨c, hc, ⟨k, by omega⟩, rfl⟩))
      (leads_back hc (by omega))

variable (h : D.IsAntiBigon A B l)
include h

/-- The other crossing of a side. -/
theorem exists_partner {c : Fin D.numCrossings} (hc : c = A ∨ c = B) :
    ∃ c', (c' = A ∨ c' = B) ∧ D.arcEnd (c', !l) = (c, l) ∧ D.arcEnd (c, !l) = (c', l) := by
  rcases hc with rfl | rfl
  exacts [⟨B, .inr rfl, h.arc_positive, h.arc_negative⟩,
    ⟨A, .inl rfl, h.arc_negative, h.arc_positive⟩]

/-- An arc that is no side comes into the bigon on the side `!l`. -/
theorem arcEnd_snd {z : Fin D.numCrossings × Bool} (hz : (z.1 = A ∨ z.1 = B) → z.2 ≠ !l)
    (hc : (D.arcEnd z).1 = A ∨ (D.arcEnd z).1 = B) :
    D.arcEnd z = ((D.arcEnd z).1, !l) := by
  by_contra hne
  obtain ⟨c', hc', hc₁, -⟩ := h.exists_partner hc
  have hl : (D.arcEnd z).2 = l := by
    by_contra hl
    exact hne (Prod.ext rfl (by cases hb : (D.arcEnd z).2 <;> cases l <;> simp_all))
  obtain rfl := D.arcEnd_injective (hc₁.trans (Prod.ext rfl hl.symm))
  exact hz hc' rfl

/-- The strand that comes in leaves at the other crossing. -/
theorem leads_detour {c : Fin D.numCrossings} (hc : c = A ∨ c = B) :
    ∃ c', (c' = A ∨ c' = B) ∧ D.arcEnd (c, !l) = (c', l) ∧
      Leads A B l (.inl (D.strand (c, !l))) (.inl (D.succEdge (D.strand (c', l)))) := by
  obtain ⟨c', hc', h₁, h₂⟩ := h.exists_partner hc
  refine ⟨c', hc', h₂, ((leads_through hc).1.trans ?_).trans (leads_through hc').2⟩
  rw [← h₁, D.strand_arcEnd]
  exact leads_back hc' le_rfl

/-- **A row of arcs through the bigon is led along.** -/
theorem leads_row : ∀ (n : ℕ) {z : Fin D.numCrossings × Bool},
    ((z.1 = A ∨ z.1 = B) → z.2 ≠ !l) →
    ¬((D.arcEnd^[n + 1] z).1 = A ∨ (D.arcEnd^[n + 1] z).1 = B) →
    (∀ j < n, (D.arcEnd^[j + 1] z).1 = A ∨ (D.arcEnd^[j + 1] z).1 = B) →
    Leads A B l (.inl (D.succEdge (D.strand z))) (.inl (D.strand (D.arcEnd^[n + 1] z))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hz hout hin
    rcases n with _ | n
    · exact leads_arc hz
    · have hy := h.arcEnd_snd hz (hin 0 (Nat.succ_pos n))
      obtain ⟨c', hc', hend, hd⟩ := h.leads_detour (hin 0 (Nat.succ_pos n))
      simp only [zero_add, Function.iterate_one] at hend hd
      rw [← hy] at hend hd
      have h2 : ∀ k, D.arcEnd^[k + 2] z = D.arcEnd^[k] (c', l) := fun k => by
        rw [Function.iterate_add_apply]
        exact congrArg _ hend
      rcases n with _ | n
      · exact absurd (show (D.arcEnd^[2] z).1 = A ∨ _ by rw [h2 0]; exact hc') hout
      · rw [show n + 2 + 1 = (n + 1) + 2 by omega, h2] at hout ⊢
        refine ((leads_arc hz).trans hd).trans (ih n (by omega) (fun _ he => ?_) hout
          fun j hj => ?_)
        · cases l <;> simp at he
        · rw [← h2]
          exact hin (j + 2) (by omega)

/-- A cycle of arcs within the bigon is led along. -/
theorem leads_cycle : ∀ (m : ℕ) {c d : Fin D.numCrossings}, (c = A ∨ c = B) →
    (∀ j ≤ m, (D.arcEnd^[j] (c, !l)).1 = A ∨ (D.arcEnd^[j] (c, !l)).1 = B) →
    D.arcEnd^[m] (c, !l) = (d, !l) →
    Leads A B l (.inl (D.strand (c, !l))) (.inl (D.strand (d, !l))) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro c d hc hin hm
    obtain ⟨c', hc', hend, hd⟩ := h.leads_detour hc
    rcases m with _ | _ | m
    · rw [show D.strand (c, !l) = D.strand (d, !l) from congrArg _ hm]
    · rw [Function.iterate_one, hend] at hm
      simpa using congrArg Prod.snd hm
    · have hz : (((c', l) : Fin D.numCrossings × Bool).1 = A ∨
          ((c', l) : Fin D.numCrossings × Bool).1 = B) → l ≠ !l := fun _ => by simp
      have hin2 := hin 2 (by omega)
      rw [Function.iterate_succ_apply, Function.iterate_one, hend] at hin2
      have hy := h.arcEnd_snd hz hin2
      have h2 : ∀ k, D.arcEnd^[k + 2] (c, !l) = D.arcEnd^[k] ((D.arcEnd (c', l)).1, !l) :=
        fun k => by
          rw [Function.iterate_add_apply, Function.iterate_succ_apply, Function.iterate_one, hend,
            ← hy]
      refine (hd.trans (hy ▸ leads_arc hz)).trans (ih m (by omega) hin2 (fun j hj => ?_) ?_)
      · rw [← h2]
        exact hin (j + 2) (by omega)
      · rw [← h2, hm]

omit h in
open Classical in
/-- A segment of the old diagram in the component of a point, the sides being read backwards. -/
noncomputable def oldSegment (A B : Fin D.numCrossings) (l : Bool) :
    Fin D.numEdges ⊕ Fin D.numCrossings × Fin 8 → Fin D.numEdges :=
  Sum.elim (fun f => if hf : OnSide A B l (D.succEdge.symm f) then
      D.strand ((D.arcEnd (hf.choose, !l)).1, !l) else f)
    fun y => D.strand (y.1, bif decide (y.2 ∈ ([0, 1, 4, 5] : List (Fin 8))) then !l else l)

omit h in
/-- Along a side it is the strand that goes on from there. -/
theorem oldSegment_succ_arcSegment {c : Fin D.numCrossings} (hc : c = A ∨ c = B)
    (k : Fin (D.arcLength (c, !l) + 1)) :
    oldSegment A B l (.inl (D.succEdge (D.arcSegment ⟨(c, !l), k⟩))) =
      D.strand ((D.arcEnd (c, !l)).1, !l) := by
  have hf : OnSide A B l (D.succEdge.symm (D.succEdge (D.arcSegment ⟨(c, !l), k⟩))) := by
    rw [Equiv.symm_apply_apply]
    exact ⟨c, hc, k, rfl⟩
  simp only [oldSegment, Sum.elim_inl, dif_pos hf]
  obtain ⟨-, j, hj⟩ := hf.choose_spec
  exact congrArg (fun w => D.strand ((D.arcEnd w).1, !l))
    (congrArg Sigma.fst (D.arcSegment_injective (hj.trans (D.succEdge.symm_apply_apply _))))

omit h in
/-- Elsewhere it is the segment itself. -/
theorem oldSegment_of_not {f : Fin D.numEdges} (hf : ¬ OnSide A B l (D.succEdge.symm f)) :
    oldSegment A B l (.inl f) = f :=
  dif_neg hf

/-- At a point of a ladder it is in the component of the row of the point. -/
theorem sameCycle_oldSegment_nodeName {c : Fin D.numCrossings} (hc : c = A ∨ c = B) (k : Fin 8) :
    D.succEdge.SameCycle (oldSegment A B l (D.nodeName c k))
      (D.strand (c, bif decide (k ∈ ([0, 1, 4, 5] : List (Fin 8))) then !l else l)) := by
  obtain ⟨c', hc', h₁, h₂⟩ := h.exists_partner hc
  have hnot : ∀ b, b = !l → ¬ OnSide A B l (D.succEdge.symm (D.strand (c, b))) := fun b hb ho => by
    rcases h.onSide_iff_succEdge.1 ho with hm | ⟨d, -, hd⟩
    · exact inl_strand_not_mem _ (D.succEdge.apply_symm_apply _ ▸ hm)
    · rw [Equiv.apply_symm_apply] at hd
      have := congrArg Prod.snd (D.strand_injective hd)
      simp [hb] at this
  have hin : oldSegment A B l (.inl (D.strand (c, l))) = D.strand (c, !l) := by
    conv_lhs => rw [← h₁, D.strand_arcEnd, Function.iterate_succ_apply']
    exact (oldSegment_succ_arcSegment hc' (Fin.last _)).trans (by rw [h₁])
  have hout : oldSegment A B l (.inl (D.succEdge (D.strand (c, !l)))) = D.strand (c', !l) :=
    (oldSegment_succ_arcSegment hc 0).trans (by rw [h₂])
  have hlower : ∀ b, D.succEdge.SameCycle (oldSegment A B l (.inl (D.strand (c, b))))
      (D.strand (c, !l)) := fun b => by
    by_cases hb : b = l
    · rw [hb, hin]
    · obtain rfl : b = !l := by cases b <;> cases l <;> simp_all
      rw [oldSegment_of_not (hnot _ rfl)]
  have hupper : ∀ b, D.succEdge.SameCycle (oldSegment A B l (.inl (D.succEdge (D.strand (c, b)))))
      (D.strand (c, l)) := fun b => by
    by_cases hb : b = l
    · rw [hb, oldSegment_of_not (by simpa using not_onSide_strand c)]
      exact Equiv.Perm.sameCycle_apply_left.2 (.refl _ _)
    · obtain rfl : b = !l := by cases b <;> cases l <;> simp_all
      rw [hout, ← h₁]
      exact D.sameCycle_arcEnd _
  fin_cases k
  exacts [hlower true, hlower false, hupper true, hupper false, .refl _ _, .refl _ _, .refl _ _,
    .refl _ _]

/-- **A hop stays in one component of the old diagram.** -/
theorem sameCycle_oldSegment {x : D.Piece} (hx : IsKept A B x) :
    D.succEdge.SameCycle (oldSegment A B l (startName A B l x))
      (oldSegment A B l (finishName A B l x)) := by
  rcases x with e | ⟨c, i⟩
  · simp only [startName, finishName, Sum.elim_inl]
    by_cases hm : .inl e ∈ D.bigonPieces l true A B
    · obtain ⟨c, hc, k, rfl⟩ := inl_mem_pieces_iff.1 hm
      rw [if_pos hm, if_pos hm]
      have h₁ := oldSegment_succ_arcSegment (l := l) hc ⟨k.val, by omega⟩
      have h₂ := oldSegment_succ_arcSegment (l := l) hc ⟨k.val + 1, by omega⟩
      simp only [arcSegment] at h₁ h₂
      rw [h₂, Function.iterate_succ_apply', h₁]
    · rw [if_neg hm, if_neg hm, oldSegment_of_not, oldSegment_of_not]
      · exact Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
      · rw [Equiv.symm_apply_apply]
        intro ho
        rcases onSide_iff.1 ho with hm' | ⟨d, hd, hs⟩
        exacts [hm hm', hx d _ hd hs.symm]
      · intro ho
        rcases h.onSide_iff_succEdge.1 ho with hm' | ⟨d, hd, hs⟩
        · exact hm (D.succEdge.apply_symm_apply e ▸ hm')
        · exact hx d _ hd (hs.trans (D.succEdge.apply_symm_apply e)).symm
  · refine ((h.sameCycle_oldSegment_nodeName hx.1 (startIndex l i)).trans ?_).trans
      (h.sameCycle_oldSegment_nodeName hx.1 (finishIndex l i)).symm
    rw [decide_eq_decide.2 (row_table l i hx.2.1 hx.2.2)]

/-- A segment leads on to the next where its finish is the start of that. -/
theorem follows_straightened_iff (i j : Fin h.straightened.numEdges) :
    h.straightened.Follows i j ↔
      startName A B l (keptAt A B j).1 = finishName A B l (keptAt A B i).1 :=
  ⟨fun hf => namedPoint_injOn (isVertexName_startName (keptAt A B j).2)
      (isVertexName_finishName (keptAt A B i).2) hf,
    fun he => congrArg D.namedPoint he⟩

/-- A segment starts at each point. -/
theorem exists_start {n : Fin D.numEdges ⊕ Fin D.numCrossings × Fin 8} (hn : IsVertexName A B n) :
    ∃ i : Fin h.straightened.numEdges, startName A B l (keptAt A B i).1 = n := by
  obtain ⟨x, hx⟩ := h.startName_bijective.2 ⟨n, hn⟩
  exact ⟨(keptAt A B).symm x, by simpa using congrArg Subtype.val hx⟩

/-- One segment starts at a point. -/
theorem eq_of_start {i j : Fin h.straightened.numEdges}
    (he : startName A B l (keptAt A B i).1 = startName A B l (keptAt A B j).1) : i = j :=
  (keptAt A B).injective (h.startName_bijective.1 (Subtype.ext he))

/-- A chain is a row of plain segments of the straightened diagram. -/
theorem reflTransGen_of_leads {n n' : Fin D.numEdges ⊕ Fin D.numCrossings × Fin 8}
    (hc : Leads A B l n n') :
    ∀ i j : Fin h.straightened.numEdges, startName A B l (keptAt A B i).1 = n →
      startName A B l (keptAt A B j).1 = n' → Relation.ReflTransGen
        (fun a b => h.straightened.IsPlain a ∧ h.straightened.Follows a b) i j := by
  induction hc using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro i j hi hj
    rw [h.eq_of_start (hi.trans hj.symm)]
  | head hop _ ih =>
    intro i j hi hj
    obtain ⟨x, hk, hp, hs, hf⟩ := hop
    obtain ⟨i', hi'⟩ := h.exists_start (isVertexName_finishName (l := l) hk)
    have hx : (keptAt A B i).1 = x := h.startName_injective (keptAt A B i).2 hk (hi.trans hs.symm)
    refine .head ⟨(h.isPlain_straightened_iff i).2 (hx ▸ hp), ?_⟩ (ih i' j (hi'.trans hf) hj)
    rw [h.follows_straightened_iff, hi', hx]

/-- The same, as following segments. -/
theorem follows_of_leads {n n' : Fin D.numEdges ⊕ Fin D.numCrossings × Fin 8}
    (hc : Leads A B l n n') {i j : Fin h.straightened.numEdges}
    (hi : startName A B l (keptAt A B i).1 = n) (hj : startName A B l (keptAt A B j).1 = n') :
    Relation.ReflTransGen h.straightened.Follows i j :=
  Relation.ReflTransGen.mono (fun _ _ hab => hab.2) _ _ (h.reflTransGen_of_leads hc i j hi hj)

/-- Following segments stay in one component of the old diagram. -/
theorem sameCycle_of_follows {i j : Fin h.straightened.numEdges}
    (hf : Relation.ReflTransGen h.straightened.Follows i j) :
    D.succEdge.SameCycle (oldSegment A B l (startName A B l (keptAt A B i).1))
      (oldSegment A B l (startName A B l (keptAt A B j).1)) := by
  induction hf with
  | refl => exact .refl _ _
  | @tail a b _ hab ih =>
    rw [(h.follows_straightened_iff a b).1 hab]
    exact ih.trans (h.sameCycle_oldSegment (keptAt A B a).2)

/-- The segment of another crossing starts at the old one. -/
theorem start_strand (y : Fin h.straightened.numCrossings × Bool) :
    startName A B l (keptAt A B (h.straightened.strand y)).1 =
        .inl (D.strand ((otherAt A B y.1).1, y.2)) ∧
      finishName A B l (keptAt A B (h.straightened.strand y)).1 =
        .inl (D.succEdge (D.strand ((otherAt A B y.1).1, y.2))) := by
  rw [h.keptAt_strand]
  simp [startName, finishName, inl_strand_not_mem]

/-- **An arc of the straightened diagram is a row of old arcs through the bigon.** -/
theorem arcEnd_straightened (x : Fin h.straightened.numCrossings × Bool) :
    ∃ n, D.arcEnd^[n + 1] ((otherAt A B x.1).1, x.2) =
        ((otherAt A B (h.straightened.arcEnd x).1).1, (h.straightened.arcEnd x).2) ∧
      ∀ j < n, (D.arcEnd^[j + 1] ((otherAt A B x.1).1, x.2)).1 ∈
        ({c | c = A ∨ c = B} : Set (Fin D.numCrossings)) := by
  classical
  set z := ((otherAt A B x.1).1, x.2) with hzdef
  have hz : ¬(z.1 = A ∨ z.1 = B) := (otherAt A B x.1).2
  have hex : ∃ n, ¬((D.arcEnd^[n + 1] z).1 = A ∨ (D.arcEnd^[n + 1] z).1 = B) := by
    obtain ⟨n, hn⟩ := D.exists_iterate_arcEnd z
    exact ⟨n, by rwa [hn]⟩
  have hout := Nat.find_spec hex
  have hin : ∀ j < Nat.find hex,
      (D.arcEnd^[j + 1] z).1 = A ∨ (D.arcEnd^[j + 1] z).1 = B :=
    fun j hj => not_not.1 (Nat.find_min hex hj)
  obtain ⟨y, hy⟩ : ∃ y : Fin h.straightened.numCrossings × Bool,
      ((otherAt A B y.1).1, y.2) = D.arcEnd^[Nat.find hex + 1] z :=
    ⟨((otherAt A B).symm ⟨_, hout⟩, (D.arcEnd^[Nat.find hex + 1] z).2), by
      exact Prod.ext (congrArg Subtype.val ((otherAt A B).apply_symm_apply _)) rfl⟩
  refine ⟨Nat.find hex, ?_, hin⟩
  suffices hyx : y = h.straightened.arcEnd x by rw [← hy, hyx]
  refine h.straightened.strand_injective ((h.straightened.arcTo_iff x _).1 ?_)
  obtain ⟨i, hi⟩ := h.exists_start
    (n := .inl (D.succEdge (D.strand z))) trivial
  refine ⟨h.straightened.not_isPlain_strand _, i, ?_,
    h.reflTransGen_of_leads (h.leads_row _ (fun hc => absurd hc hz) hout hin) _ _ hi ?_⟩
  · rw [h.follows_straightened_iff, hi, (h.start_strand x).2]
  · rw [(h.start_strand y).1, hy]

/-- A segment that stands for a component without crossings of the straightened diagram. -/
def IsLoopStart (A B : Fin D.numCrossings) (l : Bool) (e : Fin D.numEdges) : Prop :=
  ¬ OnSide A B l (D.succEdge.symm e) ∧
    ∀ y, D.succEdge.SameCycle e (D.strand y) → y.1 = A ∨ y.1 = B

/-- The component of such a segment has no crossing. -/
theorem exists_plainLoop {e : Fin D.numEdges} (he : IsLoopStart A B l e) :
    ∃ T : h.straightened.PlainLoop,
      ∃ i ∈ T.1, startName A B l (keptAt A B i).1 = .inl e := by
  obtain ⟨i, hi⟩ := h.exists_start (n := .inl e) trivial
  refine ⟨⟨_, i, rfl, fun j hj => ?_⟩, i, .refl, hi⟩
  by_contra hp
  obtain ⟨y, rfl⟩ := h.straightened.not_isPlain_iff.1 hp
  have hsc := h.sameCycle_of_follows hj
  have hy := (otherAt A B y.1).2
  rw [hi, (h.start_strand y).1, oldSegment_of_not he.1, oldSegment_of_not] at hsc
  · exact hy (he.2 _ hsc)
  · intro ho
    rcases h.onSide_iff_succEdge.1 ho with hm | ⟨d, hd, hs⟩
    · exact inl_strand_not_mem _ (D.succEdge.apply_symm_apply _ ▸ hm)
    · rw [Equiv.apply_symm_apply] at hs
      have hd' : d = (otherAt A B y.1).1 := congrArg Prod.fst (D.strand_injective hs)
      subst hd'
      exact hy hd

omit h in
/-- The segment of a component without crossings stands for one. -/
theorem isLoopStart_loopBase (T : D.PlainLoop) : IsLoopStart A B l (D.loopBase T) := by
  have hmem : D.loopBase T ∈ T.1 := (D.mem_loop_iff T _).2 ⟨0, rfl⟩
  have hno : ∀ y, ¬ D.succEdge.SameCycle (D.loopBase T) (D.strand y) := fun y hy => by
    obtain ⟨n, hn⟩ := hy.exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow] at hn
    exact D.not_isPlain_strand y (D.isPlain_of_mem_loop ((D.mem_loop_iff T _).2 ⟨n, hn⟩))
  refine ⟨fun ⟨c, _, k, hk⟩ => hno (c, !l) ?_, fun y hy => absurd hy (hno y)⟩
  have hsc : D.succEdge.SameCycle (D.strand (c, !l)) (D.succEdge.symm (D.loopBase T)) :=
    ⟨(k.val : ℕ), by rw [zpow_natCast, Equiv.Perm.coe_pow]; exact hk⟩
  exact (Equiv.Perm.sameCycle_apply_right.2 hsc |>.trans (by
    rw [Equiv.apply_symm_apply])).symm

/-- So does the strand into a cycle of arcs within the bigon. -/
theorem isLoopStart_cycle {c : Fin D.numCrossings}
    (hin : ∀ n, (D.arcEnd^[n] (c, !l)).1 = A ∨ (D.arcEnd^[n] (c, !l)).1 = B) :
    IsLoopStart A B l (D.strand (c, !l)) := by
  refine ⟨fun ho => ?_, fun y hy => ?_⟩
  · rcases h.onSide_iff_succEdge.1 ho with hm | ⟨d, -, hs⟩
    · exact inl_strand_not_mem _ (D.succEdge.apply_symm_apply _ ▸ hm)
    · rw [Equiv.apply_symm_apply] at hs
      simpa using congrArg Prod.snd (D.strand_injective hs)
  · obtain ⟨m, rfl⟩ := D.exists_arcEnd_iterate hy
    exact hin m

/-- Every point leads to the start of a segment that follows no side. -/
theorem exists_leads_forward {x : D.Piece} (hx : IsKept A B x) :
    ∃ f, ¬ OnSide A B l (D.succEdge.symm f) ∧ Leads A B l (startName A B l x) (.inl f) := by
  have hstrand : ∀ {c}, (c = A ∨ c = B) → ∀ {k}, k ≤ D.arcLength (c, !l) →
      Leads A B l (.inl (D.succEdge^[k + 1] (D.strand (c, !l))))
        (.inl (D.succEdge (D.strand (c, l)))) := fun hc _ hk =>
    (leads_back hc hk).trans (leads_through hc).2
  have hfin : ∀ c, ¬ OnSide A B l (D.succEdge.symm (D.succEdge (D.strand (c, l)))) := fun c => by
    simpa using not_onSide_strand c
  rcases x with e | ⟨c, i⟩
  · simp only [startName, Sum.elim_inl]
    by_cases hm : .inl e ∈ D.bigonPieces l true A B
    · rw [if_pos hm]
      obtain ⟨c, hc, k, rfl⟩ := inl_mem_pieces_iff.1 hm
      refine ⟨_, hfin c, ?_⟩
      rw [← Function.iterate_succ_apply' D.succEdge]
      exact hstrand hc k.2
    · rw [if_neg hm]
      refine ⟨e, fun ho => ?_, .refl⟩
      rcases h.onSide_iff_succEdge.1 ho with hm' | ⟨d, hd, hs⟩
      · exact hm (D.succEdge.apply_symm_apply e ▸ hm')
      · exact hx d _ hd (hs.trans (D.succEdge.apply_symm_apply e)).symm
  · obtain ⟨hc, hi⟩ := hx
    have hcorner : ∀ {j : Fin 8}, j ≠ 2 ∧ j ≠ 3 → finishIndex l j < 4 →
        ∃ f, ¬ OnSide A B l (D.succEdge.symm f) ∧
          Leads A B l (D.nodeName c (finishIndex l j)) (.inl f) := by
      intro j hj hlt
      obtain ⟨f, hf⟩ : ∃ f, D.nodeName c (finishIndex l j) = .inl f := by
        generalize finishIndex l j = k at hlt ⊢
        fin_cases k <;> simp [nodeName] at hlt ⊢
      rcases nodeName_finish hj hf with rfl | rfl
      · obtain ⟨c', hc', hend, -⟩ := h.exists_partner hc
        refine ⟨_, hfin c', ?_⟩
        rw [hf, ← hend, D.strand_arcEnd]
        exact hstrand hc' le_rfl
      · exact ⟨_, hfin c, hf ▸ .refl⟩
    have hop : ∀ {j : Fin 8}, j ≠ 2 ∧ j ≠ 3 →
        Hop A B l (D.nodeName c (startIndex l j)) (D.nodeName c (finishIndex l j)) :=
      fun hj => hop_piece hc hj
    rcases corner_table l i hi with hlt | ⟨j, j', hj, hj', hs, hlt | ⟨hs', hlt⟩⟩
    · obtain ⟨f, hf, hch⟩ := hcorner hi hlt
      exact ⟨f, hf, .head (hop hi) hch⟩
    · obtain ⟨f, hf, hch⟩ := hcorner hj hlt
      exact ⟨f, hf, .head (hop hi) (.head (hs ▸ hop hj) hch)⟩
    · obtain ⟨f, hf, hch⟩ := hcorner hj' hlt
      exact ⟨f, hf, .head (hop hi) (.head (hs ▸ hop hj) (.head (hs' ▸ hop hj') hch))⟩

/-- A cycle within the bigon is entered. -/
theorem exists_entry (O : cyclesWithin D.arcPerm {x | x.1 = A ∨ x.1 = B}) :
    ∃ c, (c, !l) ∈ O.1 := by
  obtain ⟨y, hO, hsub⟩ := O.2
  have hy : y ∈ O.1 := by rw [hO]; exact .refl _ _
  by_cases hy2 : y.2 = !l
  · exact ⟨y.1, by rw [← hy2]; exact hy⟩
  · have hz : (y.1 = A ∨ y.1 = B) → y.2 ≠ !l := fun _ => hy2
    have hy' : D.arcEnd y ∈ O.1 := by
      rw [hO]
      exact Equiv.Perm.sameCycle_apply_right.2 (.refl D.arcPerm y)
    exact ⟨_, h.arcEnd_snd hz (hsub hy') ▸ hy'⟩

/-- The segment that stands for an old component without crossings or for a cycle of arcs. -/
noncomputable def loopStart :
    D.PlainLoop ⊕ cyclesWithin D.arcPerm {x | x.1 = A ∨ x.1 = B} → Fin D.numEdges :=
  Sum.elim D.loopBase fun O => D.strand ((h.exists_entry O).choose, !l)

omit h in
/-- Its arcs stay within the bigon. -/
theorem iterate_mem {O : cyclesWithin D.arcPerm {x | x.1 = A ∨ x.1 = B}}
    {c : Fin D.numCrossings} (hc : (c, !l) ∈ O.1) (n : ℕ) :
    (D.arcEnd^[n] (c, !l)).1 = A ∨ (D.arcEnd^[n] (c, !l)).1 = B := by
  obtain ⟨y, hO, hsub⟩ := O.2
  refine hsub ?_
  rw [hO] at hc ⊢
  exact hc.trans ⟨(n : ℕ), by rw [zpow_natCast, Equiv.Perm.coe_pow]; rfl⟩

/-- It stands for a component without crossings. -/
theorem isLoopStart_loopStart (T : D.PlainLoop ⊕ cyclesWithin D.arcPerm {x | x.1 = A ∨ x.1 = B}) :
    IsLoopStart A B l (h.loopStart T) := by
  rcases T with T | O
  · exact isLoopStart_loopBase T
  · exact h.isLoopStart_cycle (iterate_mem (h.exists_entry O).choose_spec)

/-- Different components have their segments in different components. -/
theorem eq_of_sameCycle {T T' : D.PlainLoop ⊕ cyclesWithin D.arcPerm {x | x.1 = A ∨ x.1 = B}}
    (hTT : D.succEdge.SameCycle (h.loopStart T) (h.loopStart T')) : T = T' := by
  have hno : ∀ (L : D.PlainLoop) (y : Fin D.numCrossings × Bool),
      ¬ D.succEdge.SameCycle (D.loopBase L) (D.strand y) := fun L y hy => by
    obtain ⟨n, hn⟩ := hy.exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow] at hn
    exact D.not_isPlain_strand y (D.isPlain_of_mem_loop ((D.mem_loop_iff L _).2 ⟨n, hn⟩))
  rcases T with L | O <;> rcases T' with L' | O'
  · obtain ⟨n, hn⟩ := hTT.exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow] at hn
    exact congrArg Sum.inl (D.loop_ext ((D.mem_loop_iff L _).2 ⟨n, hn⟩)
      ((D.mem_loop_iff L' _).2 ⟨0, rfl⟩))
  · exact absurd hTT (hno L _)
  · exact absurd hTT.symm (hno L' _)
  · have hc := (h.exists_entry O).choose_spec
    have hc' := (h.exists_entry O').choose_spec
    set c := (h.exists_entry O).choose
    set c' := (h.exists_entry O').choose
    obtain ⟨m, hm⟩ := D.exists_arcEnd_iterate hTT
    have hcc : D.arcPerm.SameCycle (c, !l) (c', !l) :=
      ⟨(m : ℕ), by rw [zpow_natCast, Equiv.Perm.coe_pow]; exact hm⟩
    obtain ⟨y, hO, -⟩ := O.2
    obtain ⟨y', hO', -⟩ := O'.2
    rw [hO] at hc
    rw [hO'] at hc'
    refine congrArg Sum.inr (Subtype.ext ?_)
    rw [hO, hO']
    ext z
    exact ⟨fun hz => hc'.trans (hcc.symm.trans (hc.symm.trans hz)),
      fun hz => hc.trans (hcc.trans (hc'.symm.trans hz))⟩

/-- The component chosen for such a segment. -/
noncomputable def loopOf (T : D.PlainLoop ⊕ cyclesWithin D.arcPerm {x | x.1 = A ∨ x.1 = B}) :
    h.straightened.PlainLoop :=
  (h.exists_plainLoop (h.isLoopStart_loopStart T)).choose

/-- **The components without crossings.** -/
theorem loopOf_bijective : Function.Bijective h.loopOf := by
  classical
  have hspec : ∀ T, ∃ i ∈ (h.loopOf T).1,
      startName A B l (keptAt A B i).1 = .inl (h.loopStart T) := fun T =>
    (h.exists_plainLoop (h.isLoopStart_loopStart T)).choose_spec
  refine ⟨fun T T' he => ?_, fun U => ?_⟩
  · obtain ⟨i, hi, hi'⟩ := hspec T
    obtain ⟨j, hj, hj'⟩ := hspec T'
    rw [← he] at hj
    rw [(h.loopOf T).2.choose_spec.1] at hi hj
    have hsc := (h.sameCycle_of_follows hi).symm.trans (h.sameCycle_of_follows hj)
    rw [hi', hj', oldSegment_of_not (h.isLoopStart_loopStart T).1,
      oldSegment_of_not (h.isLoopStart_loopStart T').1] at hsc
    exact h.eq_of_sameCycle hsc
  -- segments reached by a chain from a segment of `U` are in `U`
  have hU : ∀ {n n'}, Leads A B l n n' → ∀ {i j}, startName A B l (keptAt A B i).1 = n →
      startName A B l (keptAt A B j).1 = n' → i ∈ U.1 → j ∈ U.1 := by
    intro n n' hc i j hi hj hiU
    have hb := U.2.choose_spec.1
    rw [hb] at hiU ⊢
    exact hiU.trans (h.follows_of_leads hc hi hj)
  have hno : ∀ {i}, i ∈ U.1 → ∀ {y : Fin D.numCrossings × Bool}, ¬(y.1 = A ∨ y.1 = B) →
      startName A B l (keptAt A B i).1 ≠ .inl (D.strand y) := by
    intro i hiU y hy he
    refine h.straightened.not_isPlain_strand ((otherAt A B).symm ⟨y.1, hy⟩, y.2) ?_
    convert h.straightened.isPlain_of_mem_loop hiU
    refine h.eq_of_start ((h.start_strand _).1.trans ?_)
    simp [he]
  set i₀ := h.straightened.loopBase U
  have hi₀ : i₀ ∈ U.1 := (h.straightened.mem_loop_iff U _).2 ⟨0, rfl⟩
  obtain ⟨f, hf, hch⟩ := h.exists_leads_forward (keptAt A B i₀).2
  obtain ⟨i₁, hi₁⟩ := h.exists_start (n := .inl f) trivial
  have hi₁U := hU hch rfl hi₁ hi₀
  -- along plain segments off the sides
  have hwalk : ∀ m, (∀ j < m, D.IsPlain (D.succEdge^[j] f)) →
      ¬ OnSide A B l (D.succEdge.symm (D.succEdge^[m] f)) ∧
        Leads A B l (.inl f) (.inl (D.succEdge^[m] f)) := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨hf, .refl⟩
    | succ m ih =>
      intro hp
      obtain ⟨hside, hc⟩ := ih fun j hj => hp j (by omega)
      have hm : .inl (D.succEdge^[m] f) ∉ D.bigonPieces l true A B := fun hm =>
        hside (h.onSide_iff_succEdge.2 (.inl (by rwa [Equiv.apply_symm_apply])))
      rw [Function.iterate_succ_apply', Equiv.symm_apply_apply]
      refine ⟨fun ho => ?_, hc.tail (hop_edge (hp m (by omega)) hm)⟩
      rcases onSide_iff.1 ho with hm' | ⟨d, -, hd⟩
      · exact hm hm'
      · exact D.not_isPlain_strand _ (hd ▸ hp m (by omega))
  suffices key : ∃ T, Leads A B l (.inl f) (.inl (h.loopStart T)) by
    obtain ⟨T, hT⟩ := key
    obtain ⟨i, hiT, hi⟩ := hspec T
    exact ⟨T, h.straightened.loop_ext hiT (hU hT hi₁ hi hi₁U)⟩
  by_cases hall : ∀ m, D.IsPlain (D.succEdge^[m] f)
  · let L : D.PlainLoop := ⟨_, f, rfl, fun x hx => by
      obtain ⟨m, rfl⟩ := D.reflTransGen_follows_iff.1 hx
      exact hall m⟩
    have hmem : D.loopBase L ∈ L.1 := (D.mem_loop_iff L _).2 ⟨0, rfl⟩
    obtain ⟨m, hm⟩ := D.reflTransGen_follows_iff.1 hmem
    exact ⟨.inl L, by
      show Leads A B l (.inl f) (.inl (D.loopBase L))
      rw [← hm]
      exact (hwalk m fun j _ => hall j).2⟩
  · simp only [not_forall] at hall
    obtain ⟨hside, hchm⟩ := hwalk (Nat.find hall) fun j hj => not_not.1 (Nat.find_min hall hj)
    obtain ⟨⟨c, b⟩, hy⟩ := D.not_isPlain_iff.1 (Nat.find_spec hall)
    rw [← hy] at hside hchm
    obtain ⟨i₂, hi₂⟩ := h.exists_start (n := .inl (D.strand (c, b))) trivial
    have hi₂U := hU hchm hi₁ hi₂ hi₁U
    have hc : c = A ∨ c = B := by_contra fun hc => hno hi₂U (y := (c, b)) hc hi₂
    obtain rfl : b = !l := by
      by_contra hb
      obtain rfl : b = l := by cases b <;> cases l <;> simp_all
      exact hside (h.onSide_iff_succEdge.2 (.inr ⟨c, hc, (D.succEdge.apply_symm_apply _).symm⟩))
    have hin : ∀ n, (D.arcEnd^[n] (c, !l)).1 = A ∨ (D.arcEnd^[n] (c, !l)).1 = B := by
      by_contra hne
      simp only [not_forall] at hne
      obtain ⟨c', hc', hend, hd⟩ := h.leads_detour hc
      have h1 : 2 ≤ Nat.find hne := by
        by_contra hlt
        have := Nat.find_spec hne
        interval_cases hn : Nat.find hne
        · exact this hc
        · rw [Function.iterate_one, hend] at this
          exact this hc'
      obtain ⟨k, hk⟩ : ∃ k, Nat.find hne = k + 2 := ⟨Nat.find hne - 2, by omega⟩
      have hshift : ∀ j, D.arcEnd^[j + 1] (c', l) = D.arcEnd^[j + 2] (c, !l) := fun j => by
        rw [show j + 2 = j + 1 + 1 by omega, Function.iterate_add_apply _ (j + 1) 1,
          Function.iterate_one, hend]
      have hout : ¬((D.arcEnd^[k + 1] (c', l)).1 = A ∨ (D.arcEnd^[k + 1] (c', l)).1 = B) := by
        rw [hshift, ← hk]
        exact Nat.find_spec hne
      have hrow := hd.trans (h.leads_row k (fun _ => by simp) hout fun j hj => by
        rw [hshift]
        exact not_not.1 (Nat.find_min hne (by omega)))
      obtain ⟨i₃, hi₃⟩ := h.exists_start
        (n := .inl (D.strand (D.arcEnd^[k + 1] (c', l)))) trivial
      exact hno (hU hrow hi₂ hi₃ hi₂U) hout hi₃
    let O : cyclesWithin D.arcPerm {x | x.1 = A ∨ x.1 = B} :=
      ⟨{z | D.arcPerm.SameCycle (c, !l) z}, (c, !l), rfl, fun z hz => by
        obtain ⟨n, rfl⟩ := hz.exists_nat_pow_eq
        rw [Equiv.Perm.coe_pow]
        exact hin n⟩
    have hdO := (h.exists_entry O).choose_spec
    set d := (h.exists_entry O).choose
    obtain ⟨m, hm⟩ := (show D.arcPerm.SameCycle (c, !l) (d, !l) from hdO).exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow] at hm
    exact ⟨.inr O, hchm.trans (h.leads_cycle m hc (fun j _ => hin j) hm)⟩

/-- **The two crossings are erased.** -/
noncomputable def erasureMatch_straightened :
    ErasureMatch h.straightened D {c | c = A ∨ c = B} where
  crossing := otherAt A B
  positive_iff := h.isPositive_straightened
  arcEnd_map := h.arcEnd_straightened
  loop := (Equiv.ofBijective h.loopOf h.loopOf_bijective).symm

end IsAntiBigon

/-- Two diagrams that are a third without the same crossings correspond. -/
theorem ErasureMatch.exists_codeMatch {D E D' : DrawnDiagram} {S : Set (Fin D'.numCrossings)}
    (m : ErasureMatch D D' S) (m' : ErasureMatch E D' S) : Nonempty (CodeMatch D E) := by
  refine ⟨⟨m.crossing.trans m'.crossing.symm, fun c => ?_, fun x => ?_,
    m.loop.trans m'.loop.symm⟩⟩
  · rw [← m'.positive_iff, ← m.positive_iff]
    simp
  · obtain ⟨n, hn, hn'⟩ := m.arcEnd_map x
    obtain ⟨n', he, he'⟩ := m'.arcEnd_map (Prod.map (m.crossing.trans m'.crossing.symm) id x)
    simp only [Prod.map_fst, Prod.map_snd, Equiv.trans_apply, Equiv.apply_symm_apply, id] at he he'
    obtain rfl : n = n' := by
      rcases Nat.lt_trichotomy n n' with hlt | rfl | hlt
      · have := he' n hlt
        rw [hn] at this
        exact absurd this (m.crossing _).2
      · rfl
      · have := hn' n' hlt
        rw [he] at this
        exact absurd this (m'.crossing _).2
    rw [hn] at he
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 he
    refine Prod.ext ?_ h₂.symm
    show _ = m'.crossing.symm (m.crossing _)
    rw [Equiv.eq_symm_apply]
    exact Subtype.ext h₁.symm

/-- **The diagram without the bigon has the code of the bigon pulled straight.** -/
theorem SecondAntiMatch.exists_codeMatch {D D' : DrawnDiagram} (m : SecondAntiMatch D D') :
    Nonempty (CodeMatch D m.bigon.straightened) :=
  m.erasure.exists_codeMatch m.bigon.erasureMatch_straightened

end DrawnDiagram

end GlFoam
