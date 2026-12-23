/-
The first Reidemeister move and the framed first move of the proofs are the official ones.
-/
import Canon.Lemmas.Diagram.PlaneReindex
import Canon.Lemmas.Links2.Proofs.PlaneDiagram.LocalChange

/-!
# The first Reidemeister move and the framed first move

For official diagrams `D` and `D'`, read with period one, the first move of the proofs and their
framed first move lead from `D` to `D'` exactly when the official ones lead from `D` to `D'` with
its curves renumbered in some way.

## Main results

* `Published2.Links.PlaneDiagram.addsCurl_iff`,
  `Published2.Links.PlaneDiagram.addsCurl_iff_isOmega1`: adding a curl.
* `Published2.Links.PlaneDiagram.isOmega1_iff`: the first move.
* `Published2.Links.PlaneDiagram.addsCurlPair_iff`: adding two curls of opposite signs.
* `Published2.Links.PlaneDiagram.isFramedOmega1_iff`: the framed first move.
-/

noncomputable section

open scoped Real
open Diagram.PlaneDiagram (OnArc InArc ChangedInDisc AddsKink AddsTwoCurls)

namespace Published2.Links.PlaneDiagram

variable {n : ℕ} {D D' : Diagram.PlaneDiagram n}

/-- A change inside a disc that meets the diagrams in one arc. -/
theorem isLocalChange_one_iff (e : Equiv.Perm (Fin n)) {arc : Fin 1 → Canon.DiagramArc n} :
    Canon.PlaneDiagram.IsLocalChange (toPeriodOne D) (toPeriodOne D') e arc ↔
      (∃ c r, 0 < r ∧ ChangedInDisc D (D'.reindex e) c r
        (OnArc (arc 0).component (arcStart (arc 0)) (arcFinish (arc 0)))
        (InArc (arc 0).component (arcStart (arc 0)) (arcFinish (arc 0)))) ∧
      EndsClear D arc ∧ EndsClear (D'.reindex e) arc := by
  rw [isLocalChange_iff]
  simp only [Fin.exists_fin_one]
  exact and_congr_right fun _ => and_iff_right fun a b _ _ _ => Subsingleton.elim a b

/-- If a change inside a disc meets the first diagram in one arc without double points, the ends of
the arc are crossings of neither diagram. -/
theorem endsClear_of_arcSelfMeet_eq_empty {E : Diagram.PlaneDiagram n}
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {α : Canon.DiagramArc n}
    (h : ChangedInDisc D E c r (OnArc α.component (arcStart α) (arcFinish α))
      (InArc α.component (arcStart α) (arcFinish α)))
    (h0 : D.arcSelfMeet α.component (arcStart α) (arcFinish α) = ∅) :
    EndsClear D (fun _ : Fin 1 => α) ∧ EndsClear E (fun _ : Fin 1 => α) := by
  have hD : EndsClear D (fun _ : Fin 1 => α) := fun _ =>
    ⟨h.2.1.notMem_crossings h0 ((h.2.1.1 _ _).2 (Diagram.PlaneDiagram.onArc_of_mem
      (Set.left_mem_Icc.2 (arcStart_lt α).le))),
    h.2.1.notMem_crossings h0 ((h.2.1.1 _ _).2 (Diagram.PlaneDiagram.onArc_of_mem
      (Set.right_mem_Icc.2 (arcStart_lt α).le)))⟩
  refine ⟨hD, hD.of_changedInDisc (fun a b _ _ _ => Subsingleton.elim a b) (c := c) (r := r) ?_⟩
  simpa only [Fin.exists_fin_one] using h

/-- **Adding a curl** in the proofs is adding a kink, up to a renumbering of the curves. -/
theorem addsCurl_iff : Canon.PlaneDiagram.AddsCurl (toPeriodOne D) (toPeriodOne D') ↔
    ∃ (σ : Equiv.Perm (Fin n)) (c : _) (r : ℝ) (i : Fin n) (a b s t : ℝ),
      AddsKink D (D'.reindex σ) c r i a b s t := by
  constructor
  · rintro ⟨e, arc, h, h0, h1⟩
    change Fin 1 → Canon.DiagramArc n at arc
    change Equiv.Perm (Fin n) at e
    obtain ⟨⟨c, r, -, hc⟩, hD, hD'⟩ := (isLocalChange_one_iff e).1 h
    obtain ⟨x, hx⟩ := Set.encard_eq_one.1 h1
    refine ⟨e, c, r, _, _, _, (scalePair x).1, (scalePair x).2, hc, ?_, ?_⟩
    · rw [arcSelfMeet_eq_image (hD 0).1 (hD 0).2]
      exact (congrArg (scalePair '' ·) h0).trans (Set.image_empty _)
    · rw [arcSelfMeet_eq_image (hD' 0).1 (hD' 0).2]
      exact (congrArg (scalePair '' ·) hx).trans (Set.image_singleton ..)
  · rintro ⟨σ, c, r, i, a, b, s, t, h⟩
    let α := arcOf i a b h.left_lt_right h.lt_add_two_pi
    have hr := h.radius_pos
    have hs : arcStart α = a := arcStart_arcOf ..
    have hf : arcFinish α = b := arcFinish_arcOf ..
    have hi : α.component = i := rfl
    obtain ⟨hc, h0, h1⟩ := h
    rw [← hs, ← hf, ← hi] at hc h0 h1
    obtain ⟨hD, hD'⟩ := endsClear_of_arcSelfMeet_eq_empty hc h0
    refine ⟨σ, fun _ => α, (isLocalChange_one_iff σ).2 ⟨⟨c, r, hr, hc⟩, hD, hD'⟩, ?_, ?_⟩
    · rw [arcSelfMeet_eq_image (hD 0).1 (hD 0).2] at h0
      exact Set.image_eq_empty.1 h0
    · rw [arcSelfMeet_eq_image (hD' 0).1 (hD' 0).2] at h1
      have h2 := congrArg Set.encard h1
      rw [scalePair.injective.encard_image, Set.encard_singleton] at h2
      exact h2

/-- Renumbering the second diagram and renumbering the first one back. -/
theorem reindex_symm_reindex (D : Diagram.PlaneDiagram n) (σ : Equiv.Perm (Fin n)) :
    (D.reindex σ).reindex σ.symm = D := by
  rw [D.reindex_reindex, ← Equiv.Perm.inv_def, mul_inv_cancel, D.reindex_one]

/-- **The first Reidemeister move** of the proofs is the official one, up to a renumbering of the
curves. -/
theorem isOmega1_iff : Canon.PlaneDiagram.IsOmega1 (toPeriodOne D) (toPeriodOne D') ↔
    ∃ σ : Equiv.Perm (Fin n), D.IsOmega1 (D'.reindex σ) := by
  constructor
  · rintro (h | h)
    · obtain ⟨σ, h⟩ := addsCurl_iff.1 h
      exact ⟨σ, .inl h⟩
    · obtain ⟨σ, c, r, i, a, b, s, t, h⟩ := addsCurl_iff.1 h
      have h₁ := h.reindex σ.symm
      rw [reindex_symm_reindex] at h₁
      exact ⟨σ.symm, .inr ⟨c, r, _, a, b, s, t, h₁⟩⟩
  · rintro ⟨σ, h | ⟨c, r, i, a, b, s, t, h⟩⟩
    · exact .inl (addsCurl_iff.2 ⟨σ, h⟩)
    · have h₁ := h.reindex σ.symm
      rw [reindex_symm_reindex] at h₁
      exact .inr (addsCurl_iff.2 ⟨σ.symm, c, r, _, a, b, s, t, h₁⟩)

/-- **Adding a curl** in the proofs is the official first Reidemeister move that raises the number
of crossings, up to a renumbering of the curves. -/
theorem addsCurl_iff_isOmega1 : Canon.PlaneDiagram.AddsCurl (toPeriodOne D) (toPeriodOne D') ↔
    (∃ σ : Equiv.Perm (Fin n), D.IsOmega1 (D'.reindex σ)) ∧
      D.crossingNumber < D'.crossingNumber := by
  constructor
  · intro h
    obtain ⟨σ, h⟩ := addsCurl_iff.1 h
    refine ⟨⟨σ, .inl h⟩, ?_⟩
    obtain ⟨c, r, i, a, b, s, t, h⟩ := h
    have h₁ := h.crossingNumber_eq
    rw [D'.crossingNumber_reindex] at h₁
    omega
  · rintro ⟨⟨σ, h | ⟨c, r, i, a, b, s, t, h⟩⟩, hlt⟩
    · exact addsCurl_iff.2 ⟨σ, h⟩
    · have h₁ := h.crossingNumber_eq
      rw [D'.crossingNumber_reindex] at h₁
      omega

/-- The velocities of a diagram read with period one turn the same way. -/
theorem planeCross_deriv_pos_iff (D : Diagram.PlaneDiagram n) (i j : Fin n) (s t : ℝ) :
    0 < Canon.Link.planeCross (deriv ((toPeriodOne D).curve i) s)
        (deriv ((toPeriodOne D).curve j) t) ↔
      0 < Diagram.planeDet (deriv (D i) (2 * π * s)) (deriv (D j) (2 * π * t)) := by
  have h : ∀ (l : Fin n) (u : ℝ), deriv ((toPeriodOne D).curve l) u =
      planeCoord ((2 * π) • deriv (D l) (2 * π * u)) := fun l u => by
    rw [map_smul]
    exact deriv_planeCoord_comp u
  have h' : Diagram.planeDet ((2 * π) • deriv (D i) (2 * π * s))
      ((2 * π) • deriv (D j) (2 * π * t)) = (2 * π) * (2 * π) *
        Diagram.planeDet (deriv (D i) (2 * π * s)) (deriv (D j) (2 * π * t)) := by
    simp only [Diagram.planeDet, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [h, h, planeCross_planeCoord, h']
  exact mul_pos_iff_of_pos_left (by positivity)

/-- The sign of a crossing in terms of the branch through one of its parameters. -/
theorem localWrithe_eq_ite {D : Diagram.PlaneDiagram n} {i j : Fin n} {s t : ℝ}
    (h : D i s = D j t) (hne : ¬ Diagram.SameParam i j s t) : open Classical in
    D.localWrithe (D i s) =
      if (D.IsOver i s ↔ 0 < Diagram.planeDet (deriv (D i) s) (deriv (D j) t)) then 1 else -1 := by
  have hd := D.planeDet_deriv_ne_zero h hne
  by_cases ho : D.IsOver i s
  · rw [D.localWrithe_of_over h hne ho]
    simp only [ho, true_iff]
  · have ho' : D.IsOver j t := not_not.1 fun hu => ho ((D.isOver_xor h hne).2 hu)
    rw [h, D.localWrithe_of_over h.symm (fun hs => hne hs.symm) ho', Diagram.planeDet_swap]
    simp only [ho, false_iff, not_lt, Left.neg_pos_iff]
    by_cases hpos : 0 < Diagram.planeDet (deriv (D i) s) (deriv (D j) t)
    · rw [if_neg (not_lt.2 hpos.le), if_neg (not_le.2 hpos)]
    · have hneg := lt_of_le_of_ne (not_lt.1 hpos) hd
      rw [if_pos hneg, if_pos hneg.le]

/-- Two curls that turn the same way have opposite signs exactly when their first branches are one
over and one under. -/
theorem localWrithe_add_eq_zero_iff {D : Diagram.PlaneDiagram n} {i : Fin n} {s t u v : ℝ}
    (h : D i s = D i t) (hne : ¬ Diagram.SameParam i i s t) (h' : D i u = D i v)
    (hne' : ¬ Diagram.SameParam i i u v)
    (hturn : 0 < Diagram.planeDet (deriv (D i) s) (deriv (D i) t) ↔
      0 < Diagram.planeDet (deriv (D i) u) (deriv (D i) v)) :
    D.localWrithe (D i s) + D.localWrithe (D i u) = 0 ↔ (D.IsOver i s ↔ ¬ D.IsOver i u) := by
  rw [localWrithe_eq_ite h hne, localWrithe_eq_ite h' hne']
  by_cases h₃ : 0 < Diagram.planeDet (deriv (D i) u) (deriv (D i) v)
  · have h₄ := hturn.2 h₃
    by_cases h₁ : D.IsOver i s <;> by_cases h₂ : D.IsOver i u <;> simp [h₁, h₂, h₃, h₄]
  · have h₄ := mt hturn.1 h₃
    by_cases h₁ : D.IsOver i s <;> by_cases h₂ : D.IsOver i u <;> simp [h₁, h₂, h₃, h₄]

/-- Two non-zero numbers are positive together exactly when they are negative together. -/
theorem pos_iff_pos_iff_neg_iff_neg {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (0 < x ↔ 0 < y) ↔ (x < 0 ↔ y < 0) := by
  rcases lt_or_gt_of_ne hx with h | h <;> rcases lt_or_gt_of_ne hy with h' | h' <;>
    simp [h, h', h.le, h'.le, not_lt.2]

/-- **Adding two curls** of opposite signs on the same side in the proofs is the official framed
first move in the direction that adds crossings, up to a renumbering of the curves. -/
theorem addsCurlPair_iff : Canon.PlaneDiagram.AddsCurlPair (toPeriodOne D) (toPeriodOne D') ↔
    ∃ (σ : Equiv.Perm (Fin n)) (c : _) (r : ℝ) (i : Fin n) (a b : ℝ) (p q : ℝ × ℝ),
      AddsTwoCurls D (D'.reindex σ) c r i a b p q := by
  have h0 : 0 < 2 * π := by positivity
  constructor
  · rintro ⟨e, arc, h, h0, s₁, t₁, s₂, t₂, h12, hx, hturn, hover⟩
    change Fin 1 → Canon.DiagramArc n at arc
    change Equiv.Perm (Fin n) at e
    obtain ⟨⟨c, r, -, hc⟩, hD, hD'⟩ := (isLocalChange_one_iff e).1 h
    have hmeet : (D'.reindex e).arcSelfMeet (arc 0).component (arcStart (arc 0))
        (arcFinish (arc 0)) = {(2 * π * s₁, 2 * π * t₁), (2 * π * s₂, 2 * π * t₂)} := by
      rw [arcSelfMeet_eq_image (hD' 0).1 (hD' 0).2]
      exact (congrArg (scalePair '' ·) hx).trans (Set.image_pair ..)
    have hmem : ∀ p ∈ (D'.reindex e).arcSelfMeet (arc 0).component (arcStart (arc 0))
        (arcFinish (arc 0)), (D'.reindex e) (arc 0).component p.1 =
          (D'.reindex e) (arc 0).component p.2 ∧
        ¬ Diagram.SameParam (arc 0).component (arc 0).component p.1 p.2 := fun p hp =>
      ⟨hp.2.2.2, fun h => hp.2.2.1.ne
        (Diagram.PlaneDiagram.eq_of_sameParam_of_mem_Icc (arcFinish_lt _) hp.1 hp.2.1 h)⟩
    obtain ⟨e₁, n₁⟩ := hmem (2 * π * s₁, 2 * π * t₁) (by rw [hmeet]; simp)
    obtain ⟨e₂, n₂⟩ := hmem (2 * π * s₂, 2 * π * t₂) (by rw [hmeet]; simp)
    have hturn' := ((planeCross_deriv_pos_iff D' _ _ _ _).symm.trans hturn).trans
      (planeCross_deriv_pos_iff D' _ _ _ _)
    refine ⟨e, c, r, _, _, _, _, _, hc, ?_, hmeet, mul_lt_mul_of_pos_left h12 (by positivity),
      (pos_iff_pos_iff_neg_iff_neg ((D'.reindex e).planeDet_deriv_ne_zero e₁ n₁)
        ((D'.reindex e).planeDet_deriv_ne_zero e₂ n₂)).1 hturn',
      (localWrithe_add_eq_zero_iff e₁ n₁ e₂ n₂ hturn').2 hover⟩
    rw [arcSelfMeet_eq_image (hD 0).1 (hD 0).2]
    exact (congrArg (scalePair '' ·) h0).trans (Set.image_empty _)
  · rintro ⟨σ, c, r, i, a, b, p, q, h⟩
    have hr := Metric.pos_of_mem_ball h.apply_mem_ball.1
    have hab : a < b := by
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h.parameters
      linarith
    let α := arcOf i a b hab h.lt_add_two_pi
    have hs : arcStart α = a := arcStart_arcOf ..
    have hf : arcFinish α = b := arcFinish_arcOf ..
    have hi : α.component = i := rfl
    obtain ⟨hc, h0', h1, h12, hturn, hsum⟩ := h
    rw [← hs, ← hf, ← hi] at hc h0' h1
    obtain ⟨hD, hD'⟩ := endsClear_of_arcSelfMeet_eq_empty hc h0'
    have hmem : ∀ p ∈ (D'.reindex σ).arcSelfMeet α.component (arcStart α) (arcFinish α),
        (D'.reindex σ) i p.1 = (D'.reindex σ) i p.2 ∧ ¬ Diagram.SameParam i i p.1 p.2 :=
      fun p hp => ⟨hp.2.2.2, fun h => hp.2.2.1.ne
        (Diagram.PlaneDiagram.eq_of_sameParam_of_mem_Icc (arcFinish_lt _) hp.1 hp.2.1 h)⟩
    obtain ⟨e₁, n₁⟩ := hmem p (by rw [h1]; simp)
    obtain ⟨e₂, n₂⟩ := hmem q (by rw [h1]; simp)
    have hturn' := (pos_iff_pos_iff_neg_iff_neg ((D'.reindex σ).planeDet_deriv_ne_zero e₁ n₁)
      ((D'.reindex σ).planeDet_deriv_ne_zero e₂ n₂)).2 hturn
    have hover := (localWrithe_add_eq_zero_iff e₁ n₁ e₂ n₂ hturn').1 hsum
    obtain ⟨⟨s₁, t₁⟩, rfl⟩ := scalePair.surjective p
    obtain ⟨⟨s₂, t₂⟩, rfl⟩ := scalePair.surjective q
    refine ⟨σ, fun _ => α, (isLocalChange_one_iff σ).2 ⟨⟨c, r, hr, hc⟩, hD, hD'⟩, ?_,
      s₁, t₁, s₂, t₂, lt_of_mul_lt_mul_left h12 h0.le, ?_, ?_, hover⟩
    · rw [arcSelfMeet_eq_image (hD 0).1 (hD 0).2] at h0'
      exact Set.image_eq_empty.1 h0'
    · rw [arcSelfMeet_eq_image (hD' 0).1 (hD' 0).2, ← Set.image_pair] at h1
      exact scalePair.injective.image_injective h1
    · exact ((planeCross_deriv_pos_iff D' _ _ _ _).trans hturn').trans
        (planeCross_deriv_pos_iff D' _ _ _ _).symm

/-- Two curls added to a diagram are two curls added to the renumbered diagram. -/
theorem addsTwoCurls_reindex {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i : Fin n} {a b : ℝ}
    {p q : ℝ × ℝ} (h : AddsTwoCurls D D' c r i a b p q) (σ : Equiv.Perm (Fin n)) :
    AddsTwoCurls (D.reindex σ) (D'.reindex σ) c r (σ.symm i) a b p q := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, h4, ?_, ?_⟩
  · have h := h1.reindex σ
    simp only [← Diagram.PlaneDiagram.onArc_symm_apply,
      ← Diagram.PlaneDiagram.inArc_symm_apply] at h
    exact h
  · rwa [Diagram.PlaneDiagram.arcSelfMeet_reindex]
  · rwa [Diagram.PlaneDiagram.arcSelfMeet_reindex]
  · rwa [Diagram.PlaneDiagram.reindex_symm_apply]
  · rwa [Diagram.PlaneDiagram.reindex_symm_apply, Diagram.PlaneDiagram.localWrithe_reindex,
      Diagram.PlaneDiagram.localWrithe_reindex]

/-- **The framed first Reidemeister move** of the proofs is the official one, up to a renumbering
of the curves. -/
theorem isFramedOmega1_iff : Canon.PlaneDiagram.IsFramedOmega1 (toPeriodOne D) (toPeriodOne D') ↔
    ∃ σ : Equiv.Perm (Fin n), D.IsFOmega1 (D'.reindex σ) := by
  constructor
  · rintro (h | h)
    · obtain ⟨σ, h⟩ := addsCurlPair_iff.1 h
      exact ⟨σ, .inl h⟩
    · obtain ⟨σ, c, r, i, a, b, p, q, h⟩ := addsCurlPair_iff.1 h
      have h₁ := addsTwoCurls_reindex h σ.symm
      rw [reindex_symm_reindex] at h₁
      exact ⟨σ.symm, .inr ⟨c, r, _, a, b, p, q, h₁⟩⟩
  · rintro ⟨σ, h | ⟨c, r, i, a, b, p, q, h⟩⟩
    · exact .inl (addsCurlPair_iff.2 ⟨σ, h⟩)
    · have h₁ := addsTwoCurls_reindex h σ.symm
      rw [reindex_symm_reindex] at h₁
      exact .inr (addsCurlPair_iff.2 ⟨σ.symm, c, r, _, a, b, p, q, h₁⟩)

end Published2.Links.PlaneDiagram
