/-
The slice-Bennequin inequality for Rasmussen's invariant.
-/
import Canon.Lemmas.Braid.ClosureDiagram.SeifertCircles
import Canon.Lemmas.Braid.ClosureDiagram.Components
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Lee.GradingBounds
import Canon.Lemmas.Lee.Positive

/-!
# The slice-Bennequin inequality for Rasmussen's invariant

Lee's canonical cycle of an orientation lives on the oriented smoothing, so its `q`-gradings are
at least the writhe minus the number of Seifert circles, and its class has the least grading
`s_min`.  For a diagram of a knot this gives `w - O + 1 ≤ s`; for the closure of a braid word on
`n` strands the writhe is the exponent sum and `O = n`.

## Main results

* `KhovanovB.writhe_sub_numCircles_add_one_le_rasmussenS`: the inequality for a diagram.
* `KhovanovB.exponent_sub_add_one_le_rasmussenS_closureDiagram`: the inequality for a braid word.
-/

namespace KhovanovB

open Diagram FilteredComplex

variable {D : PD}

/-- The idempotent of an enhanced state is supported on the state of that enhanced state. -/
theorem leeCanonicalCycle_eq_zero_of_state_ne {x y : EnhancedState D} (h : y.state ≠ x.state) :
    leeCanonicalCycle x y = 0 := by
  show LeeCube.charInv _ (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D y) = 0
  exact Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm h)

/-- The degree of an enhanced state is at least its height minus its number of circles. -/
theorem height_sub_numCircles_le_qDegree (x : EnhancedState D) :
    x.height - (D.numCircles x.state : ℤ) ≤ x.qDegree := by
  have h1 : (Finset.univ.filter fun C => x.label C = true).card ≤ Fintype.card (D.Circle x.state) :=
    Finset.card_le_univ _
  rw [D.card_circle] at h1
  unfold EnhancedState.qDegree
  omega

/-- **The slice-Bennequin inequality.**  For a planar diagram of a knot, Rasmussen's invariant is
at least the writhe minus the number of Seifert circles, plus one. -/
theorem writhe_sub_numCircles_add_one_le_rasmussenS (o : D.Orientation) (h : D.IsPlanar)
    (h1 : D.numComponentsB = 1) :
    ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) -
        (Finset.univ.filter fun c => D.sign o c = -1).card -
        (D.numCircles (D.orientedState o) : ℕ) + 1 ≤ rasmussenS D o := by
  obtain ⟨x, hx, hs⟩ := h.exists_isAlternating_state_eq o
  have hg := hasGrading_leeCanonical o h h1 ⟨x, hx⟩
  rw [leeCanonical_eq_mk] at hg
  set N : ℤ := ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) -
      (Finset.univ.filter fun c => D.sign o c = -1).card -
      (D.numCircles (D.orientedState o) : ℕ) with hN
  have hmem : leeCanonicalCycle x ∈ qFiltration D o N := by
    rw [mem_qFiltration_iff]
    intro y hy
    have hys : y.state = D.orientedState o :=
      hs ▸ not_imp_comm.1 leeCanonicalCycle_eq_zero_of_state_ne hy
    have hheight : y.height = ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) := by
      unfold EnhancedState.height
      rw [hys]
      simp [PD.orientedState_eq_decide_sign]
    have h2 := height_sub_numCircles_le_qDegree y
    rw [hys, hheight] at h2
    rw [hN]
    omega
  have hle := (hg.mem_iff (leeFiltration_antitone o)).1
    (mk_mem_inducedFiltration (leeDifferential D) (qFiltration D o)
      ⟨_, LinearMap.mem_ker.2 (leeDifferential_leeCanonicalCycle h hx)⟩ hmem)
  have hS := (rasmussen_of_isPlanar o h h1).2.2.2.2.1
  rw [hS]
  omega

/-- **The slice-Bennequin inequality for a closed braid.**  If the closure diagram of a braid
word on `n` strands has one component, its invariant is at least the exponent sum minus `n`,
plus one. -/
theorem exponent_sub_add_one_le_rasmussenS_closureDiagram {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (h1 : (Braid.closureDiagram w).numComponentsB = 1) :
    (w.countP (fun a => a.2) : ℤ) - (w.countP fun a => !a.2) - n + 1 ≤
      rasmussenS (Braid.closureDiagram w) (Braid.closureOrientation w) := by
  have key := writhe_sub_numCircles_add_one_le_rasmussenS (Braid.closureOrientation w)
    (Braid.isPlanar_closureDiagram w) h1
  have hstate : (Braid.closureDiagram w).orientedState (Braid.closureOrientation w) =
      fun j : Fin w.length => !(w.get j).2 := by
    funext c
    refine (PD.orientedState_eq_decide_sign _ _ c).trans ?_
    rw [show (Braid.closureDiagram w).sign (Braid.closureOrientation w) c =
      if (w.get c).2 then 1 else -1 from Braid.sign_closureOrientation w c]
    cases (w.get c).2 <;> simp
  have hcount : ∀ (l : List (Fin (n - 1) × Bool)) (p : Fin (n - 1) × Bool → Bool),
      (Finset.univ.filter fun j : Fin l.length => p (l.get j) = true).card = l.countP p := by
    intro l p
    induction l with
    | nil => rfl
    | cons a l ih =>
      change (Finset.univ.filter fun j : Fin (l.length + 1) => p ((a :: l).get j) = true).card = _
      rw [Fin.card_filter_univ_succ', List.countP_cons, ← ih]
      simp [add_comm]
  have hp : (Finset.univ.filter fun c => (Braid.closureDiagram w).sign
      (Braid.closureOrientation w) c = 1).card = w.countP fun a => a.2 := by
    rw [← hcount w fun a => a.2]
    refine congrArg Finset.card (Finset.filter_congr fun c _ => ?_)
    rw [show (Braid.closureDiagram w).sign (Braid.closureOrientation w) c =
      if (w.get c).2 then 1 else -1 from Braid.sign_closureOrientation w c]
    cases (w.get c).2 <;> simp
  have hm : (Finset.univ.filter fun c => (Braid.closureDiagram w).sign
      (Braid.closureOrientation w) c = -1).card = w.countP fun a => !a.2 := by
    rw [← hcount w fun a => !a.2]
    refine congrArg Finset.card (Finset.filter_congr fun c _ => ?_)
    rw [show (Braid.closureDiagram w).sign (Braid.closureOrientation w) c =
      if (w.get c).2 then 1 else -1 from Braid.sign_closureOrientation w c]
    cases (w.get c).2 <;> simp
  have hO : (Braid.closureDiagram w).numCircles
      ((Braid.closureDiagram w).orientedState (Braid.closureOrientation w)) = n :=
    (congrArg _ hstate).trans (Braid.numCircles_closureDiagram_not w)
  rw [hp, hm, hO] at key
  exact key

end KhovanovB
