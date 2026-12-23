/-
Framed Reidemeister moves between plane diagrams with some components reversed.
-/
import Canon.Diagram.PlaneMoves
import Canon.Lemmas.Diagram.MoveReorient
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants

/-!
# Framed moves between diagrams with reversed components

Two diagrams that differ by a framed first Reidemeister move differ by one again when the same
components of both are reversed, and framed Reidemeister equivalence is kept when corresponding
components of the two diagrams are reversed.

## Main results

* `Published3.PlaneDiagram.AddsTwoCurls.exists_reorient`: the framed first move.
* `Published3.PlaneDiagram.FramedReidemeisterEquivalent.exists_reorient`: the equivalence relation.
-/

namespace Published3

namespace PlaneDiagram

open Diagram Diagram.PlaneDiagram

variable {n : ℕ} (ε : Fin n → Bool) {D D' : Diagram.PlaneDiagram n}

/-- The determinant of the tangents at the two parameters of a curl, when the component of the curl
is reversed: the parameters change places and the tangents change their signs. -/
theorem planeDet_deriv_reorient {i : Fin n} (hi : ε i = true) (s t : ℝ) :
    planeDet (deriv (D.reorient ε i) (-t)) (deriv (D.reorient ε i) (-s)) =
      -planeDet (deriv (D i) s) (deriv (D i) t) := by
  have e : ∀ u, deriv (D.reorient ε i) (-u) = -deriv (D i) u := fun u => by
    have h := deriv_comp_flipParam (D i) (ε i) (-u)
    rw [hi] at h
    simp only [flipParam, cond_true, neg_neg, neg_smul, one_smul] at h
    rw [← h]
    show deriv (fun t => D i (flipParam (ε i) t)) (-u) = _
    rw [hi]
    rfl
  rw [e, e]
  simp only [planeDet, PiLp.neg_apply]
  ring

/-- **A framed first move** between diagrams with the same components reversed. -/
theorem AddsTwoCurls.exists_reorient {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i : Fin n} {a b : ℝ}
    {p q : ℝ × ℝ} (h : AddsTwoCurls D D' c r i a b p q) :
    ∃ a₁ b₁ p₁ q₁, AddsTwoCurls (D.reorient ε) (D'.reorient ε) c r i a₁ b₁ p₁ q₁ := by
  obtain ⟨hC, h1, h2, h3, h4, h5⟩ := h
  have hp : p ∈ D'.arcSelfMeet i a b := h2 ▸ Set.mem_insert _ _
  have hq : q ∈ D'.arcSelfMeet i a b := h2 ▸ Set.mem_insert_of_mem _ rfl
  have hab := lt_add_two_pi_of_arcSelfMeet_eq_empty h1
  have hnp : ¬ SameParam i i p.1 p.2 := fun h => hp.2.2.1.ne
    (eq_of_sameParam_of_mem_Icc hab hp.1 hp.2.1 h)
  have hnq : ¬ SameParam i i q.1 q.2 := fun h => hq.2.2.1.ne
    (eq_of_sameParam_of_mem_Icc hab hq.1 hq.2.1 h)
  have hdp := D'.planeDet_deriv_ne_zero hp.2.2.2 hnp
  have hdq := D'.planeDet_deriv_ne_zero hq.2.2.2 hnq
  have hwp := D'.localWrithe_reorient_self ε hp.2.2.2 hnp
  have hwq := D'.localWrithe_reorient_self ε hq.2.2.2 hnq
  have hC' := hC.reorient ε (onArc_reorient_iff ε i a b) (inArc_reorient_iff ε i a b)
  cases hi : ε i
  · have e : ∀ E : Diagram.PlaneDiagram n, E.reorient ε i = E i := fun E => by
      funext t
      show E i (flipParam (ε i) t) = E i t
      rw [hi]
      rfl
    refine ⟨_, _, p, q, hC', arcSelfMeet_reorient_eq_empty ε h1, ?_, h3, ?_, ?_⟩
    · ext x
      rw [mem_arcSelfMeet_reorient_cond_iff, hi, h2]
      rfl
    · rw [e]
      exact h4
    · rw [e, hwp, hwq]
      exact h5
  · have e : ∀ t, D'.reorient ε i (-t) = D' i t := fun t => by
      show D' i (flipParam (ε i) (-t)) = D' i t
      rw [hi]
      simp [flipParam]
    refine ⟨_, _, (-q.2, -q.1), (-p.2, -p.1), hC', arcSelfMeet_reorient_eq_empty ε h1, ?_, ?_, ?_,
      ?_⟩
    · ext x
      rw [mem_arcSelfMeet_reorient_cond_iff, hi, h2]
      simp only [cond_true, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff]
      constructor
      · rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
      · rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
    · exact neg_lt_neg h3
    · rw [planeDet_deriv_reorient ε hi, planeDet_deriv_reorient ε hi, neg_lt_zero, neg_lt_zero]
      constructor
      · intro h
        by_contra hn
        exact absurd (h4.1 (lt_of_le_of_ne (not_lt.1 hn) hdp)) (not_lt.2 h.le)
      · intro h
        by_contra hn
        exact absurd (h4.2 (lt_of_le_of_ne (not_lt.1 hn) hdq)) (not_lt.2 h.le)
    · rw [e, e, ← hp.2.2.2, ← hq.2.2.2, hwp, hwq, add_comm]
      exact h5

/-- A framed first move, a second move or a third move between diagrams with the same components
reversed. -/
theorem framedMove_reorient (h : D.IsFOmega1 D' ∨ D.IsOmega2 D' ∨ D.IsOmega3 D') :
    (D.reorient ε).IsFOmega1 (D'.reorient ε) ∨ (D.reorient ε).IsOmega2 (D'.reorient ε) ∨
      (D.reorient ε).IsOmega3 (D'.reorient ε) := by
  rcases h with (⟨c, r, i, a, b, p, q, h⟩ | ⟨c, r, i, a, b, p, q, h⟩) |
    (⟨c, r, i, j, a, b, a', b', p, q, h⟩ | ⟨c, r, i, j, a, b, a', b', p, q, h⟩) |
    ⟨c, r, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩
  · obtain ⟨_, _, _, _, h⟩ := AddsTwoCurls.exists_reorient ε h
    exact Or.inl (Or.inl ⟨_, _, _, _, _, _, _, h⟩)
  · obtain ⟨_, _, _, _, h⟩ := AddsTwoCurls.exists_reorient ε h
    exact Or.inl (Or.inr ⟨_, _, _, _, _, _, _, h⟩)
  · obtain ⟨_, _, _, _, _, _, h⟩ := h.exists_reorient ε
    exact Or.inr (Or.inl (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, h⟩))
  · obtain ⟨_, _, _, _, _, _, h⟩ := h.exists_reorient ε
    exact Or.inr (Or.inl (Or.inr ⟨_, _, _, _, _, _, _, _, _, _, h⟩))
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h.exists_reorient ε
    exact Or.inr (Or.inr ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩)

/-- **Framed Reidemeister equivalence is kept by the reversal of corresponding components**: for
every choice of components of one diagram there is a choice of components of the other such that
the diagrams with these components reversed are framed Reidemeister equivalent. -/
theorem FramedReidemeisterEquivalent.exists_reorient (h : D.FramedReidemeisterEquivalent D') :
    (∀ ε, ∃ ε', (D.reorient ε').FramedReidemeisterEquivalent (D'.reorient ε)) ∧
      ∀ ε, ∃ ε', (D.reorient ε).FramedReidemeisterEquivalent (D'.reorient ε') := by
  induction h with
  | rel E E' h =>
    rcases h with h | h
    · refine ⟨fun ε => ?_, fun ε => ?_⟩
      · obtain ⟨ε', h'⟩ := h.exists_reorient ε
        exact ⟨ε', Relation.EqvGen.rel _ _ (Or.inl h')⟩
      · obtain ⟨ε', h'⟩ := h.symm.exists_reorient ε
        exact ⟨ε', Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl h'))⟩
    · exact ⟨fun ε => ⟨ε, Relation.EqvGen.rel _ _ (Or.inr (framedMove_reorient ε h))⟩,
        fun ε => ⟨ε, Relation.EqvGen.rel _ _ (Or.inr (framedMove_reorient ε h))⟩⟩
  | refl E => exact ⟨fun ε => ⟨ε, Relation.EqvGen.refl _⟩, fun ε => ⟨ε, Relation.EqvGen.refl _⟩⟩
  | symm E E' _ ih =>
    refine ⟨fun ε => ?_, fun ε => ?_⟩
    · obtain ⟨ε', h'⟩ := ih.2 ε
      exact ⟨ε', Relation.EqvGen.symm _ _ h'⟩
    · obtain ⟨ε', h'⟩ := ih.1 ε
      exact ⟨ε', Relation.EqvGen.symm _ _ h'⟩
  | trans E E' E'' _ _ ih ih' =>
    refine ⟨fun ε => ?_, fun ε => ?_⟩
    · obtain ⟨ε', h'⟩ := ih'.1 ε
      obtain ⟨ε'', h''⟩ := ih.1 ε'
      exact ⟨ε'', Relation.EqvGen.trans _ _ _ h'' h'⟩
    · obtain ⟨ε', h'⟩ := ih.2 ε
      obtain ⟨ε'', h''⟩ := ih'.2 ε'
      exact ⟨ε'', Relation.EqvGen.trans _ _ _ h' h''⟩

end PlaneDiagram

end Published3
