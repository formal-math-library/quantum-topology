import Canon.Lemmas.SharedLemmasB.Proofs.PlaneDiagram.Triangle
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.Diagram.PresentsMoves

/-!
# The framed first Reidemeister move on the two kinds of plane diagrams

The framed first move adds two curls of opposite signs on one side of a strand.  It is defined
twice: for the official plane diagrams, whose components keep their numbers, and for the diagrams
of period one, where a move may renumber them.  Up to this renumbering the moves are the same.

## Main results

* `Published3.Links.PlaneDiagram.isFramedOmega1_toPeriodOne_iff`: the framed first moves agree.
-/

noncomputable section

open Set Real
open SharedLemmasB.PlaneDiagram
open Diagram (planeDet)

namespace Published3.Links.PlaneDiagram

variable {n : ℕ} {D D' : Diagram.PlaneDiagram n}

/-- The turning sense of two branches is the same for both periods. -/
theorem planeCross_toPeriodOne_pos_iff (i j : Fin n) (s t : ℝ) :
    0 < Canon.Link.planeCross (deriv ((toPeriodOne D).curve i) s)
        (deriv ((toPeriodOne D).curve j) t) ↔
      0 < planeDet (deriv (D i) (2 * π * s)) (deriv (D j) (2 * π * t)) := by
  have h (i : Fin n) (t : ℝ) : deriv ((toPeriodOne D).curve i) t = _ := deriv_coordPair_comp D i t
  rw [h, h, coordPair_eq, coordPair_eq, Diagram.planeCross_smul_coordPairL]
  exact mul_pos_iff_of_pos_left (by positivity)

/-- Two double points of an arc are described alike: the strand turns the same way at both and the
crossings have opposite signs exactly when it turns the same way at both and enters one of them
above and the other below. -/
theorem curls_iff {i : Fin n} {a b : ℝ} (hab : b < a + 2 * π) {p q : ℝ × ℝ}
    (hp : p ∈ D.arcSelfMeet i a b) (hq : q ∈ D.arcSelfMeet i a b) :
    (planeDet (deriv (D i) p.1) (deriv (D i) p.2) < 0 ↔
        planeDet (deriv (D i) q.1) (deriv (D i) q.2) < 0) ∧
          D.localWrithe (D i p.1) + D.localWrithe (D i q.1) = 0 ↔
      (0 < planeDet (deriv (D i) p.1) (deriv (D i) p.2) ↔
        0 < planeDet (deriv (D i) q.1) (deriv (D i) q.2)) ∧
          (D.IsOver i p.1 ↔ ¬ D.IsOver i q.1) := by
  classical
  have hne {p : ℝ × ℝ} (hp : p ∈ D.arcSelfMeet i a b) : ¬ Diagram.SameParam i i p.1 p.2 := fun hs =>
    hp.2.2.1.ne (Diagram.PlaneDiagram.eq_of_sameParam_of_mem_Icc hab hp.1 hp.2.1 hs)
  have hdet {p : ℝ × ℝ} (hp : p ∈ D.arcSelfMeet i a b) :
      planeDet (deriv (D i) p.1) (deriv (D i) p.2) < 0 ↔
        ¬ 0 < planeDet (deriv (D i) p.1) (deriv (D i) p.2) := by
    rw [not_lt, le_iff_lt_or_eq, or_iff_left (D.planeDet_deriv_ne_zero hp.2.2.2 (hne hp))]
  rw [D.localWrithe_eq_ite hp.2.2.2 (hne hp), D.localWrithe_eq_ite hq.2.2.2 (hne hq), hdet hp,
    hdet hq]
  split_ifs <;> norm_num [-not_lt] <;> tauto

/-- Adding two curls of opposite signs on one side of a strand agrees. -/
theorem addsCurlPair_toPeriodOne_iff :
    (toPeriodOne D).AddsCurlPair (toPeriodOne D') ↔
      ∃ (e : Equiv.Perm (Fin n)) (c : _) (r : _) (i : _) (a b : _) (p q : _),
        D.AddsTwoCurls (D'.reindex e) c r i a b p q := by
  constructor
  · rintro ⟨e, α, hloc, h0, s₁, t₁, s₂, t₂, hlt, hself, hdet, hover⟩
    obtain ⟨c, r, h, h', hch⟩ := isLocalChange_toPeriodOne_iff.1 hloc
    simp only [Unique.exists_iff] at hch
    have h1 := (arcSelfMeet_eq_image h 0).trans ((congrArg (scale '' ·) h0).trans (image_empty _))
    have h2 := (arcSelfMeet_eq_image h' 0).trans
      ((congrArg (scale '' ·) hself).trans (image_pair ..))
    refine ⟨e, c, r, _, _, _, _, _, hch, h1, h2, mul_lt_mul_of_pos_left hlt (by positivity), ?_⟩
    refine (curls_iff (Diagram.PlaneDiagram.lt_add_two_pi_of_arcSelfMeet_eq_empty h1)
      (h2.ge (.inl rfl)) (h2.ge (.inr rfl))).2 ⟨?_, hover⟩
    exact (planeCross_toPeriodOne_pos_iff ..).symm.trans
      (hdet.trans (planeCross_toPeriodOne_pos_iff ..))
  · rintro ⟨e, c, r, i, a, b, p, q, h⟩
    obtain ⟨hap, hp, hpq, hq, hqb⟩ := h.parameters
    obtain ⟨β, rfl, rfl, rfl⟩ := exists_arc i (by linarith) h.lt_add_two_pi
    have hends {t : ℝ} (ht : t ∈ Icc β.start β.finish) :
        D β.component (2 * π * t) ∉ D.crossings :=
      h.1.2.1.notMem_crossings h.2.1 ((h.1.2.1.1 _ _).2
        ⟨rfl, 0, by simpa using two_pi_mul_mem_Icc_iff.2 ht⟩)
    obtain ⟨hloc, h1, h2⟩ := isLocalChange_of_changedInDisc (α := fun _ : Fin 1 => β)
      (Metric.pos_of_mem_ball h.apply_mem_ball.1)
      (by simp only [exists_const]; exact h.1) (fun m m' _ _ _ _ => Subsingleton.elim m m')
      fun _ => ⟨hends ⟨le_rfl, β.start_lt.le⟩, hends ⟨β.start_lt.le, le_rfl⟩⟩
    obtain ⟨p, rfl⟩ := scale_surjective p
    obtain ⟨q, rfl⟩ := scale_surjective q
    refine ⟨e, _, hloc, image_eq_empty.1 ((arcSelfMeet_eq_image h1 0).symm.trans h.2.1),
      p.1, p.2, q.1, q.2, lt_of_mul_lt_mul_left hpq (by positivity), ?_, ?_⟩
    · refine scale_injective.image_injective ((arcSelfMeet_eq_image h2 0).symm.trans ?_)
      exact h.2.2.1.trans (image_pair ..).symm
    · have h3 := (curls_iff h.lt_add_two_pi h.fst_mem_arcSelfMeet h.snd_mem_arcSelfMeet).1 h.2.2.2.2
      exact ⟨(planeCross_toPeriodOne_pos_iff ..).trans
        (h3.1.trans (planeCross_toPeriodOne_pos_iff ..).symm), h3.2⟩

/-- Two curls added to a diagram are two curls added to the renumbered diagram. -/
theorem addsTwoCurls_reindex {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i : Fin n} {a b : ℝ}
    {p q : ℝ × ℝ} (h : D.AddsTwoCurls D' c r i a b p q) (σ : Equiv.Perm (Fin n)) :
    (D.reindex σ).AddsTwoCurls (D'.reindex σ) c r (σ.symm i) a b p q := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have h1' := h1.reindex σ
  simp only [← Diagram.PlaneDiagram.onArc_symm_apply, ← Diagram.PlaneDiagram.inArc_symm_apply]
    at h1'
  refine ⟨h1', ?_, ?_, h4, ?_, ?_⟩
  · rwa [Diagram.PlaneDiagram.arcSelfMeet_reindex]
  · rwa [Diagram.PlaneDiagram.arcSelfMeet_reindex]
  · rwa [Diagram.PlaneDiagram.reindex_symm_apply]
  · rwa [Diagram.PlaneDiagram.reindex_symm_apply, D'.localWrithe_reindex, D'.localWrithe_reindex]

/-- **The framed first moves agree**, up to a renumbering of the components: two official diagrams,
read with period one, differ by a framed first move exactly when the first differs by an official
one from the second with its components renumbered. -/
theorem isFramedOmega1_toPeriodOne_iff :
    (toPeriodOne D).IsFramedOmega1 (toPeriodOne D') ↔ ∃ σ, D.IsFOmega1 (D'.reindex σ) := by
  rw [Canon.PlaneDiagram.IsFramedOmega1, addsCurlPair_toPeriodOne_iff,
    addsCurlPair_toPeriodOne_iff]
  constructor
  · rintro (⟨σ, h⟩ | ⟨σ, c, r, i, a, b, p, q, h⟩)
    · exact ⟨σ, .inl h⟩
    · have := addsTwoCurls_reindex h σ.symm
      rw [reindex_reindex_symm] at this
      exact ⟨σ.symm, .inr ⟨_, _, _, _, _, _, _, this⟩⟩
  · rintro ⟨σ, h | ⟨c, r, i, a, b, p, q, h⟩⟩
    · exact .inl ⟨σ, h⟩
    · have := addsTwoCurls_reindex h σ.symm
      rw [reindex_reindex_symm] at this
      exact .inr ⟨σ.symm, _, _, _, _, _, _, _, this⟩

end Published3.Links.PlaneDiagram
