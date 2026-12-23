/-
The vertices of the patch of a plaquette read in the lattice.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.LocalConfig
import Canon.Lemmas.HigherFusion.WalkerWang.LatticeEnds

/-!
# The vertices of the patch of a plaquette

In every lattice the vertex of the patch that stands for a visit has the ends of the node of the
visit as its slots, with the directions and the cyclic order of the lattice.  So the labels that
a state at the root of this vertex must have are those that admissibility at the node asks for.

## Main results

* `HigherFusion.WalkerWang.leaves_visit_back`: the edge into a visit is directed as at the visit
  before it.
* `HigherFusion.WalkerWang.isCounterclockwise_slotEnd`: the slots follow each other as the ends.
* `HigherFusion.WalkerWang.dartLabel_patchConfig`: the label of a slot.
* `HigherFusion.WalkerWang.isAdmissibleAt_iff_stateLabels`: admissibility at the node of a visit
  in terms of the labels at the root of the vertex of the patch.
-/

namespace HigherFusion.WalkerWang

open CombinatorialMapB FusionTheory

variable {M : Type} [Fintype M] [DecidableEq M] {S : HalfSpaceLattice} {T : FusionTheory M}

/-- The negative of an end: the cubic edge on the other side, or the other piece of the segment. -/
def End.reverse : End → End
  | Sum.inl d => Sum.inl (d.1, !d.2)
  | Sum.inr s => Sum.inr (!s)

/-- Two ends joined by an edge are each other's negatives. -/
theorem reverse_of_joins {v w : Visit} (h : Joins v w) :
    w.back = End.reverse v.forth := by
  obtain ⟨he, hs⟩ := h
  rcases hv : v.forth with ⟨i, s⟩ | s <;> rcases hw : w.back with ⟨j, t⟩ | t <;>
    rw [hv, hw] at he hs <;> simp [endEdge, End.sense] at he hs
  · obtain ⟨-, rfl⟩ := he
    subst hs
    simp [End.reverse]
  · subst hs
    simp [End.reverse]

/-- A negative end leaves exactly when the end does not. -/
theorem leaves_reverse (e : End) : S.leaves (End.reverse e) = !S.leaves e := by
  rcases e with ⟨i, s⟩ | s
  · have h := S.f_ne_zero i
    simp only [End.reverse, HalfSpaceLattice.leaves, HalfSpaceLattice.endVec_inl_dot]
    rcases lt_or_gt_of_ne h with h | h <;> cases s <;> simp [h, h.le]
  · simp [End.reverse, HalfSpaceLattice.leaves_inr]

/-- The edge into the next visit leaves it exactly when it does not leave this one. -/
theorem leaves_visit_back (P : Plaquette) (i : Fin (loopLength S P)) :
    S.leaves (visit S P i).back = !visitFwd S P ((finRotate _).symm i) := by
  have h := joins_visit (S := S) P ((finRotate _).symm i)
  rw [Equiv.apply_symm_apply] at h
  rw [visitFwd, reverse_of_joins h, leaves_reverse]

/-- The end of a visit in a slot of its vertex of the patch: back, forth, leg. -/
noncomputable def slotEnd (S : HalfSpaceLattice) (P : Plaquette) (i : Fin (loopLength S P)) :
    Fin 3 → End :=
  ![(visit S P i).back, (visit S P i).forth, S.leg (visit S P i)]

/-- The slots hold ends at the node. -/
theorem slotEnd_mem (P : Plaquette) (i : Fin (loopLength S P)) (j : Fin 3) :
    slotEnd S P i j ∈ S.ends (visit S P i).node := by
  obtain ⟨hb, hf, -⟩ := visit_mem_ends (S := S) P i
  obtain ⟨hl, -, -⟩ := (S.leg_iff P i _).1 rfl
  fin_cases j
  exacts [hb, hf, hl]

/-- Every end at the node is in a slot. -/
theorem exists_slotEnd (P : Plaquette) (i : Fin (loopLength S P)) {e : End}
    (he : e ∈ S.ends (visit S P i).node) : ∃ j, slotEnd S P i j = e := by
  by_cases hb : e = (visit S P i).back
  · exact ⟨0, hb.symm⟩
  by_cases hf : e = (visit S P i).forth
  · exact ⟨1, hf.symm⟩
  exact ⟨2, ((S.leg_iff P i e).2 ⟨he, hb, hf⟩).symm⟩

/-- The leg leaves the loop in the patch exactly when it leaves its node. -/
theorem visitOut_eq_leaves (P : Plaquette) (i : Fin (loopLength S P)) :
    visitOut S P i = S.leaves (S.leg (visit S P i)) := by
  rw [visitOut]
  split_ifs with h
  · rfl
  · have hb := leaves_visit_back (S := S) P i
    have hf : S.leaves (visit S P i).forth = visitFwd S P i := rfl
    have hbf : S.leaves (visit S P i).back = visitFwd S P i := by
      rw [hb]
      revert h
      cases visitFwd S P ((finRotate _).symm i) <;> cases visitFwd S P i <;> decide
    obtain ⟨r, a, b, hends, -, hra, -⟩ := S.exists_odd_end (visit S P i).node
    by_contra hl
    have hall : ∀ e ∈ S.ends (visit S P i).node, S.leaves e = visitFwd S P i := fun e he => by
      obtain ⟨j, rfl⟩ := exists_slotEnd P i he
      fin_cases j
      · exact hbf
      · exact hf
      · exact (show ∀ x y : Bool, ¬((!x) = y) → y = x by decide) _ _ hl
    exact hra ((hall r (by simp [hends])).trans (hall a (by simp [hends])).symm)

/-- The patch directs a slot away from its vertex exactly when its end leaves the node. -/
theorem patchBranching_slot (P : Plaquette) (i : Fin (loopLength S P)) (j : Fin 3) :
    (patchBranching S P).1 ((Patch.prism (visitOri S P)).edge (false, i, j)) = (false, i, j) ↔
      S.leaves (slotEnd S P i j) = true := by
  fin_cases j
  · simp [-finRotate_apply, -finRotate_symm_apply, patchBranching, Patch.prismBranching,
      Patch.prism, Patch.edgeOf, Patch.tail, slotEnd, leaves_visit_back]
  · cases hf : S.leaves (visit S P i).forth <;>
      simp [-finRotate_apply, -finRotate_symm_apply, patchBranching, Patch.prismBranching,
        Patch.prism, Patch.edgeOf, Patch.tail, slotEnd, visitFwd, hf]
  · simp [-finRotate_apply, -finRotate_symm_apply, patchBranching, Patch.prismBranching,
      Patch.prism, Patch.edgeOf, Patch.tail, slotEnd, visitOut_eq_leaves]

/-- Turning three directions keeps their order. -/
theorem isCounterclockwise_rotate {x y z : Fin 3 → ℝ} (h : S.IsCounterclockwise x y z) :
    S.IsCounterclockwise y z x := by
  rcases h with h | h | h
  exacts [Or.inr (Or.inr h), Or.inl h, Or.inr (Or.inl h)]

/-- The three slots follow each other round the vertex as their ends do round the node. -/
theorem isCounterclockwise_slotEnd (P : Plaquette) (i : Fin (loopLength S P)) (j : Fin 3) :
    S.IsCounterclockwise (S.endVec (slotEnd S P i j))
      (S.endVec (slotEnd S P i (Patch.succSlot (visitOri S P i) j)))
      (S.endVec (slotEnd S P i (Patch.succSlot (visitOri S P i)
        (Patch.succSlot (visitOri S P i) j)))) := by
  have hori : visitOri S P i = true ↔ S.IsCounterclockwise (S.endVec (slotEnd S P i 0))
      (S.endVec (slotEnd S P i 1)) (S.endVec (slotEnd S P i 2)) := by
    simp [visitOri, slotEnd]
  obtain ⟨⟨r, a, b⟩, ⟨hr, ha, hb, hccw, hab, hra⟩, -⟩ :=
    S.existsUnique_odd_end (visit S P i).node
  simp only at hr ha hb hccw hab hra
  have hra' : r ≠ a := fun e => hra (congrArg S.leaves e)
  have hrb : r ≠ b := fun e => hra ((congrArg S.leaves e).trans hab.symm)
  have hne : a ≠ b := by
    rintro rfl
    have h0 : det3 (S.endVec a) (S.endVec a) (-S.n) = 0 := by unfold det3; ring
    have h1 : det3 (S.endVec a) (S.endVec r) (-S.n) =
        -det3 (S.endVec r) (S.endVec a) (-S.n) := by unfold det3; ring
    rcases hccw with h | h | h <;> simp only [h0, h1] at h <;> linarith [h.1, h.2]
  -- one of the two cyclic orders of the slots is that of the lattice
  have key : ∀ (g : Fin 3 → End) (p q t : Fin 3), p ≠ q → q ≠ t → p ≠ t →
      S.IsCounterclockwise (S.endVec (g p)) (S.endVec (g q)) (S.endVec (g t)) →
      S.IsCounterclockwise (S.endVec (g 0)) (S.endVec (g 1)) (S.endVec (g 2)) ∨
        S.IsCounterclockwise (S.endVec (g 0)) (S.endVec (g 2)) (S.endVec (g 1)) := by
    intro g p q t h₁ h₂ h₃ h
    have h' := isCounterclockwise_rotate h
    have h'' := isCounterclockwise_rotate h'
    fin_cases p <;> fin_cases q <;> fin_cases t <;>
      first
      | exact absurd rfl h₁
      | exact absurd rfl h₂
      | exact absurd rfl h₃
      | exact Or.inl h
      | exact Or.inl h'
      | exact Or.inl h''
      | exact Or.inr h
      | exact Or.inr h'
      | exact Or.inr h''
  obtain ⟨p, hp⟩ := exists_slotEnd P i hr
  obtain ⟨q, hq⟩ := exists_slotEnd P i ha
  obtain ⟨t, ht⟩ := exists_slotEnd P i hb
  have htot := key (slotEnd S P i) p q t (fun e => hra' (by rw [← hp, e, hq]))
    (fun e => hne (by rw [← hq, e, ht])) (fun e => hrb (by rw [← hp, e, ht]))
    (by rw [hp, hq, ht]; exact hccw)
  cases hi : visitOri S P i
  · have h₀ := htot.resolve_left fun h => by
      rw [hori.2 h] at hi
      exact Bool.noConfusion hi
    have h₁ := isCounterclockwise_rotate h₀
    have h₂ := isCounterclockwise_rotate h₁
    revert h₀ h₁ h₂
    generalize slotEnd S P i = g
    intro h₀ h₁ h₂
    fin_cases j <;> assumption
  · have h₀ := hori.1 hi
    have h₁ := isCounterclockwise_rotate h₀
    have h₂ := isCounterclockwise_rotate h₁
    revert h₀ h₁ h₂
    generalize slotEnd S P i = g
    intro h₀ h₁ h₂
    fin_cases j <;> assumption

/-- Each vertex of the loop in the patch has one root, in one of its slots, and admissibility asks
only for a state there. -/
theorem exists_root_slot (P : Plaquette) (i : Fin (loopLength S P)) :
    ∃ j, (Patch.prism (visitOri S P)).IsRoot (patchBranching S P).1 (false, i, j) ∧
      ∀ r, (Patch.prism (visitOri S P)).vert r = (false, i) →
        ((Patch.prism (visitOri S P)).IsRoot (patchBranching S P).1 r ∨
          ∀ r', (Patch.prism (visitOri S P)).vert r' = (false, i) →
            ¬(Patch.prism (visitOri S P)).IsRoot (patchBranching S P).1 r') →
        r = (false, i, j) := by
  obtain ⟨⟨s, k, j⟩, ⟨hv, hroot⟩, huniq⟩ :=
    IsBranching.existsUnique_isRoot (patchBranching S P).2 (plaquetteLoop S P).trivalent (false, i)
  obtain ⟨rfl, rfl⟩ : s = false ∧ k = i := Prod.ext_iff.1 hv
  exact ⟨j, hroot, fun r hr h => huniq r ⟨hr, h.resolve_right fun hn => hn _ hv hroot⟩⟩

/-- The label of a slot of the patch, read away from its vertex. -/
theorem dartLabel_patchConfig (P : Plaquette) (c : ∀ x : plaquetteSites S P, Fin (localDim T x))
    (i : Fin (loopLength S P)) (j : Fin 3) :
    T.dartLabel (Patch.prism (visitOri S P)) (patchConfig S T P c) (false, i, j) =
      if S.leaves (slotEnd S P i j) then
        flowLabel S T c (endEdge (visit S P i).node (slotEnd S P i j))
      else T.dual (flowLabel S T c (endEdge (visit S P i).node (slotEnd S P i j))) := by
  have hlab : patchLabel S T P c ((Patch.prism (visitOri S P)).edge (false, i, j)) =
      flowLabel S T c (endEdge (visit S P i).node (slotEnd S P i j)) := by
    fin_cases j
    · have hj := (joins_visit (S := S) P ((finRotate _).symm i)).1
      rw [Equiv.apply_symm_apply] at hj
      simp only [Patch.prism, Patch.edgeOf, slotEnd]
      simp [-finRotate_apply, -finRotate_symm_apply, patchLabel]
      exact congrArg _ hj
    · simp [-finRotate_apply, -finRotate_symm_apply, Patch.prism, Patch.edgeOf, patchLabel,
        slotEnd]
    · simp [-finRotate_apply, -finRotate_symm_apply, Patch.prism, Patch.edgeOf, patchLabel,
        slotEnd]
  simp only [FusionTheory.dartLabel, patchConfig]
  rw [hlab]
  exact if_congr (eq_comm.trans (patchBranching_slot P i j)) rfl rfl

/-- **Admissibility at a node of the loop, read on the patch**: the node holds a splitting of the
labels that a state at the root of its vertex of the patch has. -/
theorem isAdmissibleAt_iff_stateLabels (P : Plaquette)
    (c : ∀ x : plaquetteSites S P, Fin (localDim T x)) (i : Fin (loopLength S P)) {j : Fin 3}
    (hj : (Patch.prism (visitOri S P)).IsRoot (patchBranching S P).1 (false, i, j)) :
    IsAdmissibleAt S T c (visit S P i).node ↔
      ∃ s, nodeState T c (visit S P i).node = some s ∧
        (s.1, s.2.1, s.2.2.1) = T.stateLabels (Patch.prism (visitOri S P))
          (patchBranching S P).1 (patchConfig S T P c) (false, i, j) := by
  set ori := visitOri S P
  have hrot : ∀ j, (Patch.prism ori).rot (false, i, j) =
      (false, i, Patch.succSlot (ori i) j) := fun _ => rfl
  set r := slotEnd S P i j with hr
  set a := slotEnd S P i (Patch.succSlot (ori i) j) with ha
  set b := slotEnd S P i (Patch.succSlot (ori i) (Patch.succSlot (ori i) j)) with hb
  obtain ⟨h₁, h₂⟩ := hj
  rw [ne_eq, hrot, patchBranching_slot, patchBranching_slot] at h₁
  rw [ne_eq, hrot, hrot, patchBranching_slot, patchBranching_slot] at h₂
  rw [Bool.not_eq_true] at h₁ h₂
  have hra : S.leaves r ≠ S.leaves a := fun e => by
    cases hx : S.leaves r
    · have := mt h₁.2 (by rw [← hr, hx]; decide)
      rw [← ha, ← e, hx] at this
      exact this rfl
    · have := h₁.1 hx
      rw [← ha, ← e, hx] at this
      exact Bool.noConfusion this
  have hrb : S.leaves r ≠ S.leaves b := fun e => by
    cases hx : S.leaves r
    · have := mt h₂.2 (by rw [← hr, hx]; decide)
      rw [← hb, ← e, hx] at this
      exact this rfl
    · have := h₂.1 hx
      rw [← hb, ← e, hx] at this
      exact Bool.noConfusion this
  have hab : S.leaves a = S.leaves b := by
    revert hra hrb
    cases S.leaves r <;> cases S.leaves a <;> cases S.leaves b <;> decide
  have hlabels : T.stateLabels (Patch.prism ori) (patchBranching S P).1
      (patchConfig S T P c) (false, i, j) =
        if S.leaves r then (flowLabel S T c (endEdge (visit S P i).node a),
          flowLabel S T c (endEdge (visit S P i).node b),
          flowLabel S T c (endEdge (visit S P i).node r))
        else (flowLabel S T c (endEdge (visit S P i).node b),
          flowLabel S T c (endEdge (visit S P i).node a),
          flowLabel S T c (endEdge (visit S P i).node r)) := by
    rw [FusionTheory.stateLabels, hrot, hrot, dartLabel_patchConfig, dartLabel_patchConfig,
      dartLabel_patchConfig, ← hr, ← ha, ← hb]
    cases hx : S.leaves r
    · have hy : S.leaves a = true := by revert hra; rw [hx]; cases S.leaves a <;> decide
      rw [if_neg fun hh => Bool.noConfusion (hx.symm.trans ((patchBranching_slot P i j).1 hh.2))]
      simp [← hab, hy, FusionTheory.dual_dual]
    · have hy : S.leaves a = false := by revert hra; rw [hx]; cases S.leaves a <;> decide
      rw [if_pos ⟨⟨by rw [ne_eq, hrot, patchBranching_slot, patchBranching_slot,
        Bool.not_eq_true]; exact h₁, by rw [ne_eq, hrot, hrot, patchBranching_slot,
        patchBranching_slot, Bool.not_eq_true]; exact h₂⟩, (patchBranching_slot P i j).2 hx⟩]
      simp [← hab, hy, FusionTheory.dual_dual]
  obtain ⟨t, -, huniq⟩ := S.existsUnique_odd_end (visit S P i).node
  have ht : (r, a, b) = t := huniq _ ⟨slotEnd_mem P i _, slotEnd_mem P i _, slotEnd_mem P i _,
    isCounterclockwise_slotEnd P i j, hab, hra⟩
  rw [hlabels]
  constructor
  · rintro ⟨s, hs, h⟩
    exact ⟨s, hs, h r a b (slotEnd_mem P i _) (slotEnd_mem P i _) (slotEnd_mem P i _)
      (isCounterclockwise_slotEnd P i j) hab hra⟩
  · rintro ⟨s, hs, h⟩
    refine ⟨s, hs, fun r' a' b' hr' ha' hb' h₁' h₂' h₃' => ?_⟩
    have he := (huniq (r', a', b') ⟨hr', ha', hb', h₁', h₂', h₃'⟩).trans ht.symm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact h

end HigherFusion.WalkerWang
