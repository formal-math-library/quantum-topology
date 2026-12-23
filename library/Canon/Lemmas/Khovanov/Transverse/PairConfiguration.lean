/-
A free cancellation in Lee's position of the second Reidemeister move.
-/
import Canon.Lemmas.Braid.ClosureDiagram.Letter
import Canon.Lemmas.Braid.ClosureDiagram.Moves
import Canon.Lemmas.Diagram.LoopsAmong
import Canon.Lemmas.Diagram.MoveForms
import Canon.Lemmas.Diagram.ResolveAt
import Canon.Lemmas.Khovanov.Transverse.MoveImages
import Canon.Lemmas.Khovanov.Transverse.Renumber

/-!
# A free cancellation as a second move at the first two crossings

Let `W = w ++ [(i, t), (i, !t)]`.  The closure diagram of `W`, with its crossings renumbered so
that the negative one of the two new crossings is `0`, the positive one `1` and the others keep
their order, satisfies the hypotheses of Lee's second move: the smoothing `1` of the first and `0`
of the second crossing gives the closure diagram of `w`.

## Main definitions and results

* `Braid.pairShift`, `Braid.pairDiagram`, `Braid.pairOrientation`: the renumbered diagram.
* `Braid.pairNeg`, `Braid.pairPos`, `Braid.pairOver`, `Braid.pairUnder`: its two new crossings
  and the two ends at the face between them.
* `Braid.resolve_resolve_pairDiagram`: the two smoothings give the closure diagram of `w`.
* `Braid.isOrientedMove_pairDiagram`, `Braid.loopsAmong_pairDiagram`: the move.
-/

namespace Braid

open Diagram

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) (t : Bool)

/-- The numbering of the letters of `w ++ [(i, t), (i, !t)]` that puts the inverse of the
generator first, the generator second and keeps the order of the others. -/
noncomputable def pairShift : Equiv.Perm (Fin (w ++ [(i, t), (i, !t)]).length) :=
  Equiv.ofBijective
    (fun k => ⟨if k.val < w.length then k.val + 2
        else if (k.val = w.length) = (t = true) then 1 else 0,
      by
        have := k.isLt
        simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
        split_ifs <;> omega⟩)
    ((Finite.injective_iff_bijective).1 fun k k' h => by
      have hk := k.isLt
      have hk' := k'.isLt
      simp only [List.length_append, List.length_cons, List.length_nil] at hk hk'
      have h' := congrArg Fin.val h
      simp only at h'
      cases t <;> simp at h' <;> split_ifs at h' <;> apply Fin.ext <;> omega)

/-- The closure diagram of `w ++ [(i, t), (i, !t)]` with the two new crossings first. -/
noncomputable def pairDiagram : PD :=
  (closureDiagram (w ++ [(i, t), (i, !t)])).renumber (pairShift w i t)

/-- The directions of the strands down the braid. -/
noncomputable def pairOrientation : (pairDiagram w i t).Orientation :=
  (closureDiagram (w ++ [(i, t), (i, !t)])).renumberOrientation (pairShift w i t)
    (closureOrientation _)

/-- The letter of the inverse of the generator among the two last letters. -/
def negLetter : Fin (w ++ [(i, t), (i, !t)]).length :=
  if t then Cancel.lower w i t else Cancel.upper w i t

/-- The letter of the generator among the two last letters. -/
def posLetter : Fin (w ++ [(i, t), (i, !t)]).length :=
  if t then Cancel.upper w i t else Cancel.lower w i t

/-- The negative one of the two new crossings, the first crossing. -/
noncomputable def pairNeg : (pairDiagram w i t).Crossing :=
  pairShift w i t (negLetter w i t)

/-- The positive one of the two new crossings, the second crossing. -/
noncomputable def pairPos : (pairDiagram w i t).Crossing :=
  pairShift w i t (posLetter w i t)

/-- The end on the over strand of the face between the two crossings. -/
noncomputable def pairOver : (pairDiagram w i t).Dart :=
  (pairPos w i t, if t then 3 else 1)

/-- The end on the under strand of the face between the two crossings. -/
noncomputable def pairUnder : (pairDiagram w i t).Dart :=
  (pairNeg w i t, if t then 1 else 3)

theorem pairNeg_val : (pairNeg w i t : ℕ) = 0 := by
  cases t <;> simp [pairNeg, negLetter, pairShift, Cancel.upper_val, Cancel.lower_val]

theorem pairPos_val : (pairPos w i t : ℕ) = 1 := by
  cases t <;> simp [pairPos, posLetter, pairShift, Cancel.upper_val, Cancel.lower_val]

theorem edge_pairOver :
    (pairDiagram w i t).edge ((pairDiagram w i t).rot (pairOver w i t)) = pairUnder w i t := by
  cases t
  · exact ((closureDiagram _).edge_renumber _ _ _).trans
      (congrArg (fun d : Fin _ × ZMod 4 => (pairShift w i false d.1, d.2))
        (Cancel.edge_lower_two w i false))
  · exact ((closureDiagram _).edge_renumber _ _ _).trans
      (congrArg (fun d : Fin _ × ZMod 4 => (pairShift w i true d.1, d.2))
        (Cancel.edge_upper_zero w i true))

theorem edge_pairUnder :
    (pairDiagram w i t).edge ((pairDiagram w i t).rot (pairUnder w i t)) = pairOver w i t := by
  cases t
  · exact ((closureDiagram _).edge_renumber _ _ _).trans
      (congrArg (fun d : Fin _ × ZMod 4 => (pairShift w i false d.1, d.2))
        (Cancel.edge_upper_zero w i false))
  · exact ((closureDiagram _).edge_renumber _ _ _).trans
      (congrArg (fun d : Fin _ × ZMod 4 => (pairShift w i true d.1, d.2))
        (Cancel.edge_lower_two w i true))

theorem isOver_pairOver : (pairDiagram w i t).isOver (pairOver w i t) = true := by
  cases t
  · exact ((closureDiagram _).isOver_renumber _ _ _).trans (Cancel.isOver_lower_one w i false)
  · exact ((closureDiagram _).isOver_renumber _ _ _).trans (Cancel.isOver_upper_three w i true)

theorem isOver_pairUnder : (pairDiagram w i t).isOver (pairUnder w i t) = false := by
  cases t
  · exact ((closureDiagram _).isOver_renumber _ _ _).trans (Cancel.isOver_upper_three w i false)
  · exact ((closureDiagram _).isOver_renumber _ _ _).trans (Cancel.isOver_lower_one w i true)

theorem get_negLetter : (w ++ [(i, t), (i, !t)]).get (negLetter w i t) = (i, false) := by
  cases t
  · exact Cancel.get_upper w i false
  · exact Cancel.get_lower w i true

theorem get_posLetter : (w ++ [(i, t), (i, !t)]).get (posLetter w i t) = (i, true) := by
  cases t
  · exact Cancel.get_lower w i false
  · exact Cancel.get_upper w i true

theorem sign_pairNeg : (pairDiagram w i t).sign (pairOrientation w i t) (pairNeg w i t) = -1 := by
  refine ((closureDiagram _).sign_renumber _ _ _).trans ((sign_closureOrientation _ _).trans ?_)
  rw [get_negLetter]
  rfl

theorem sign_pairPos : (pairDiagram w i t).sign (pairOrientation w i t) (pairPos w i t) = 1 := by
  refine ((closureDiagram _).sign_renumber _ _ _).trans ((sign_closureOrientation _ _).trans ?_)
  rw [get_posLetter]
  rfl

/-- Smoothing the negative crossing by `1` leaves the closure of `w ++ [(i, true)]`. -/
theorem resolve_negLetter :
    (closureDiagram (w ++ [(i, t), (i, !t)])).resolve (negLetter w i t) true =
      closureDiagram (w ++ [(i, true)]) := by
  have h := isIsoVia_resolve_of (W := w ++ [(i, t), (i, !t)]) (W' := w ++ [(i, true)])
    (negLetter w i t) (by simp) (fun m => ?_)
  · rw [get_negLetter] at h
    exact PD.eq_of_isIsoVia_finCongr _ h
  · have hm := m.isLt
    simp only [List.length_append, List.length_cons, List.length_nil] at hm
    show (w ++ [(i, true)])[m.val] = (w ++ [(i, t), (i, !t)])[(PD.skip (negLetter w i t) m).val]
    have hv := PD.skip_val (negLetter w i t) m
    by_cases hlt : m.val < w.length
    · rw [if_pos (by cases t <;> simp [negLetter, Cancel.upper_val, Cancel.lower_val] <;> omega)]
        at hv
      simp [hv, hlt]
    · have he : m.val = w.length := by omega
      cases t
      · have hv' : (PD.skip (negLetter w i false) m).val = w.length + 1 := by
          rw [hv, if_neg (by simp [negLetter, Cancel.upper_val]; omega), he]
        simp [hv', he]
      · have hv' : (PD.skip (negLetter w i true) m).val = w.length := by
          rw [hv, if_pos (by simp [negLetter, Cancel.lower_val]; omega), he]
        simp [hv', he]

/-- The place of the generator left by smoothing the negative crossing. -/
def lastLetter : Fin (w ++ [(i, true)]).length := ⟨w.length, by simp⟩

/-- Smoothing the crossing left by `0` gives the closure of `w`. -/
theorem resolve_lastLetter :
    (closureDiagram (w ++ [(i, true)])).resolve (lastLetter w i) false = closureDiagram w := by
  have h := isIsoVia_resolve_of (W := w ++ [(i, true)]) (W' := w) (lastLetter w i) (by simp)
    (fun m => ?_)
  · have hg : (w ++ [(i, true)]).get (lastLetter w i) = (i, true) := by simp [lastLetter]
    rw [hg] at h
    exact PD.eq_of_isIsoVia_finCongr _ h
  · have hm : m.val < w.length := by
      have := m.isLt
      simp at this
      exact this
    show w[m.val] = (w ++ [(i, true)])[(PD.skip (lastLetter w i) m).val]
    have hv := (PD.skip_val (lastLetter w i) m).trans (if_pos hm)
    simp [hv, hm]

/-- Smoothing the first crossing by `1` and then the next by `0` gives the closure of `w`. -/
theorem resolve_resolve_pairDiagram (a' : ((pairDiagram w i t).resolve (pairNeg w i t) true).Crossing)
    (ha' : (a' : ℕ) = 0) :
    ((pairDiagram w i t).resolve (pairNeg w i t) true).resolve a' false = closureDiagram w := by
  have hv := (closureDiagram (w ++ [(i, t), (i, !t)])).isIsoVia_renumber (pairShift w i t)
  have h1 := hv.resolve (negLetter w i t) true
  set c : ((closureDiagram (w ++ [(i, t), (i, !t)])).resolve (negLetter w i t) true).Crossing :=
    ⟨w.length, by simp [PD.resolve, closureDiagram]⟩ with hc
  have hskip : PD.skip (negLetter w i t) c = posLetter w i t := by
    apply Fin.ext
    refine (PD.skip_val (negLetter w i t) c).trans ?_
    cases t <;> simp [negLetter, posLetter, hc, Cancel.upper_val, Cancel.lower_val]
  have hca : PD.skipEquiv (pairShift w i t) (negLetter w i t) c = a' := by
    refine PD.skip_injective (pairNeg w i t) ?_
    refine (PD.skip_skipEquiv (pairShift w i t) (negLetter w i t) c).trans ?_
    rw [hskip]
    refine Fin.ext ?_
    refine (pairPos_val w i t).trans (Eq.symm ?_)
    refine (PD.skip_val (pairNeg w i t) a').trans ?_
    rw [pairNeg_val, if_neg (by omega), ha']
  subst hca
  have h2 := h1.resolve c false
  have e1 : ((closureDiagram (w ++ [(i, t), (i, !t)])).resolve (negLetter w i t) true).resolve c
      false = closureDiagram w := by
    have key : ∀ (P : PD), (closureDiagram (w ++ [(i, t), (i, !t)])).resolve (negLetter w i t)
        true = P → ∀ k : P.Crossing, (k : ℕ) = w.length →
        ((closureDiagram (w ++ [(i, t), (i, !t)])).resolve (negLetter w i t) true).resolve c
          false = P.resolve k false := by
      rintro _ rfl k hk
      exact congrArg (fun c => PD.resolve _ c false) (Fin.ext hk.symm)
    exact (key _ (resolve_negLetter w i t) (lastLetter w i) rfl).trans (resolve_lastLetter w i)
  refine Eq.trans (Eq.symm ?_) e1
  have he : PD.skipEquiv (PD.skipEquiv (pairShift w i t) (negLetter w i t)) c =
      finCongr rfl := by
    refine Equiv.ext fun k => Fin.ext ?_
    show _ = k.val
    have hk : k.val < w.length := by
      have := k.isLt
      simp at this
      exact this
    have hk1 : (PD.skip c k).val = k.val := (PD.skip_val c k).trans (if_pos hk)
    have hneg : w.length ≤ (negLetter w i t).val := by
      cases t <;> simp [negLetter, Cancel.upper_val, Cancel.lower_val]
    have hk2 : (PD.skip (negLetter w i t) (PD.skip c k)).val = k.val :=
      (PD.skip_val (negLetter w i t) (PD.skip c k)).trans ((if_pos (hk1 ▸ by omega)).trans hk1)
    have key := congrArg Fin.val (congrArg (fun z => PD.skip (pairNeg w i t) z)
      (PD.skip_skipEquiv (PD.skipEquiv (pairShift w i t) (negLetter w i t)) c k))
    have key2 := key.trans (congrArg Fin.val
      (PD.skip_skipEquiv (pairShift w i t) (negLetter w i t) (PD.skip c k)))
    have hR : (pairShift w i t (PD.skip (negLetter w i t) (PD.skip c k))).val = k.val + 2 := by
      show (if _ then _ else _) = _
      rw [hk2, if_pos hk]
    set x := PD.skipEquiv (PD.skipEquiv (pairShift w i t) (negLetter w i t)) c k
    have hx1 : (PD.skip (PD.skipEquiv (pairShift w i t) (negLetter w i t) c) x).val = x.val + 1 :=
      (PD.skip_val _ x).trans (if_neg (by omega))
    have hx2 : (PD.skip (pairNeg w i t)
        (PD.skip (PD.skipEquiv (pairShift w i t) (negLetter w i t) c) x)).val = x.val + 2 :=
      ((PD.skip_val _ _).trans (if_neg (by rw [pairNeg_val]; omega))).trans
        (congrArg (· + 1) hx1)
    have h3 := (hx2.symm.trans key2).trans hR
    exact Nat.add_right_cancel h3
  have h4 : ∀ {P Q : PD} (h : P.numCrossings = Q.numCrossings) {τ : P.Crossing ≃ Q.Crossing},
      τ = finCongr h → P.IsIsoVia Q τ (fun _ => 0) → P = Q :=
    fun {P Q} h {τ} hτ hh => PD.eq_of_isIsoVia_finCongr h (hτ ▸ hh)
  exact h4 _ he h2

/-- The move from the closure of `w`: a strand is pushed over a parallel one. -/
theorem isOrientedMove_pairDiagram :
    PD.IsOrientedMove (.inr (.inl (true, t))) ⟨closureDiagram w, closureOrientation w⟩
      ⟨pairDiagram w i t, pairOrientation w i t⟩ := by
  refine ⟨⟨pairOver w i t, pairUnder w i t, ?_, edge_pairOver w i t, edge_pairUnder w i t,
    isOver_pairOver w i t, isOver_pairUnder w i t, ?_, ?_, ?_⟩, PD.sameGenus _ _⟩
  · intro h
    have h' := congrArg Fin.val h
    simp [pairOver, pairUnder, pairPos_val, pairNeg_val] at h'
  · simp only [true_iff]
    have h13 : (1 : ZMod 4) ≠ 0 ∧ (1 : ZMod 4) ≠ 3 := by decide
    cases t <;> simp [pairOver, pairUnder, pairOrientation, PD.renumberOrientation, pairPos,
      pairNeg, closureOrientation, h13.1, h13.2]
  · cases t
    · refine iff_of_false Bool.false_ne_true ?_
      rw [show (pairOrientation w i false).out (pairOver w i false) = false from rfl]
      simp [pairUnder, sign_pairNeg]
    · refine iff_of_true rfl ?_
      rw [show (pairOrientation w i true).out (pairOver w i true) = true from rfl]
      simp [pairOver, sign_pairPos]
  · have hdir : ∀ (x : Fin w.length) (j : ZMod 4),
        (pairOrientation w i t).out
          (pairShift w i t ((Cancel.isWordPrefix w i t).head x), j + 0) =
          (closureOrientation w).out (x, j) := by
      intro x j
      refine ((closureDiagram _).out_renumberOrientation _ _ _ _).trans ?_
      change decide (j + 0 = 0 ∨ j + 0 = 3) = decide (j = 0 ∨ j = 3)
      rw [add_zero]
    cases t
    · exact ⟨_, fun _ => 0, (Cancel.erasesVia_lower_upper w i false).renumber _, hdir⟩
    · exact ⟨_, fun _ => 0, (Cancel.erasesVia_upper_lower w i true).renumber _, hdir⟩

/-- The components without crossings keep their directions. -/
theorem loopsAmong_pairDiagram :
    PD.LoopsAmong ⟨pairDiagram w i t, pairOrientation w i t⟩
      ⟨closureDiagram w, closureOrientation w⟩ := by
  have h : (pairDiagram w i t).loops ≤ (closureDiagram w).loops := by
    show (closureDiagram _).loops ≤ _
    rw [(Cancel.erasesVia_upper_lower w i t).1]
    exact Nat.le_add_right _ _
  exact PD.loopsAmong_of_injective (Fin.castLE h) (Fin.castLE_injective h) fun _ => rfl

/-- The move in the form that Lee's statement takes, at the first two crossings. -/
theorem isOrientedReidemeisterMove_pairDiagram :
    PD.IsOrientedReidemeisterMove (.inr (.inl (true, t)))
      ⟨closureDiagram w, closureOrientation w⟩ ⟨pairDiagram w i t, pairOrientation w i t⟩ :=
  Or.inl ⟨isOrientedMove_pairDiagram w i t, loopsAmong_pairDiagram w i t⟩

end Braid
