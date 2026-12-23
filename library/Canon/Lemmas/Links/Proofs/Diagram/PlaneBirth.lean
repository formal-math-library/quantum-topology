import Canon.Lemmas.Diagram.ConsKnot
import Canon.Lemmas.Diagram.PlaneMovie
import Canon.Lemmas.Links.Proofs.Diagram.PlanePicture

/-!
# The birth of a circle in a plane diagram, in two forms

At a birth `Diagram.PlaneDiagram.IsBirthIn` the second diagram consists of the parametrized curves
of the first, in their order, and of one new curve inside a disc. At a birth
`Published.LinkMovie.IsBirthIn` the two diagrams are compared as pictures, so that the curves of the
second diagram may have any numbers and parameters. This is the only difference.

## Main results

* `Published.Links.PlaneBirth.planeDiagram_isBirthIn_iff`: the first form is the second one for
  diagrams with the same parametrized curves, in the same order.
* `Published.Links.PlaneBirth.isBirthIn_iff`: the second form is the first up to the numbers and the
  parameters of the curves of the second diagram.
-/

open Set Metric Diagram Diagram.PlaneDiagram

namespace Published.Links.PlaneBirth

variable {n m k : ℕ} {D : PlaneDiagram n} {D' : PlaneDiagram m} {D'' : PlaneDiagram k}
  {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- A curve of a diagram that passes through no crossing has no double point. -/
theorem sameParam_of_eq {i : Fin m} (hi : ∀ t, D' i t ∉ D'.crossings) {s t : ℝ}
    (h : D' i s = D' i t) : SameParam i i s t := by
  by_contra hne
  exact hi s (D'.mem_crossings h hne)

/-- A curve of a diagram that passes through no crossing, as a diagram of its own. -/
def simpleCurve (D' : PlaneDiagram m) (i : Fin m) (hi : ∀ t, D' i t ∉ D'.crossings) :
    PlaneDiagram 1 where
  toFun _ := D' i
  contDiff' _ := D'.contDiff i
  periodic' _ := D'.periodic i
  deriv_ne_zero' _ := D'.deriv_ne_zero i
  transversal' _ _ _ _ h hne := absurd ⟨Subsingleton.elim _ _, (sameParam_of_eq hi h).2⟩ hne
  no_triple' _ _ _ _ _ _ h _ := Or.inl ⟨Subsingleton.elim _ _, (sameParam_of_eq hi h).2⟩
  IsOver _ _ := False
  isOver_periodic' _ _ := Iff.rfl
  isOver_crossing' _ _ h := h.elim
  isOver_xor' _ _ _ _ h hne := absurd ⟨Subsingleton.elim _ _, (sameParam_of_eq hi h).2⟩ hne

/-- A diagram that runs along a second one, which runs along a third one, runs along the third. -/
theorem runsAlongOutside_trans (h : LinkMovie.RunsAlongOutside x r D D')
    (h' : LinkMovie.RunsAlongOutside x r D' D'') : LinkMovie.RunsAlongOutside x r D D'' := by
  intro i t ht
  obtain ⟨j, u, h1, h2, h3⟩ := h i t ht
  obtain ⟨l, v, h4, h5, h6⟩ := h' j u (h1 ▸ ht)
  exact ⟨l, v, h4.trans h1, h5.trans h2 fun h0 => absurd h0 (D'.deriv_ne_zero j u), h6.trans h3⟩

/-- Diagrams that are the same picture everywhere are the same picture off every disc. -/
theorem runsAlongOutside_of_zero (h : LinkMovie.RunsAlongOutside x 0 D D') :
    LinkMovie.RunsAlongOutside x r D D' :=
  fun i t _ => h i t (by simp)

/-- A birth `Diagram.PlaneDiagram.IsBirthIn` is a birth `Published.LinkMovie.IsBirthIn`. -/
theorem isBirthIn_of_isBirthIn {D' : PlaneDiagram (n + 1)} {j₀ : Fin (n + 1)}
    (h : D.IsBirthIn D' j₀ x r) : LinkMovie.IsBirthIn x r D D' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hball : ∀ j u, D' j u ∈ ball x r ↔ j = j₀ := by
    intro j u
    rcases Fin.eq_self_or_eq_succAbove j₀ j with rfl | ⟨i, rfl⟩
    · exact iff_of_true (h3 u) rfl
    · refine iff_of_false (fun h => h4 i u (ball_subset_closedBall (h1 i u ▸ h)))
        (Fin.succAbove_ne j₀ i)
  have hderiv : ∀ i, D' (j₀.succAbove i) = D i := fun i => funext (h1 i)
  refine ⟨h4, ⟨j₀, hball, ?_⟩, fun i t _ => ⟨j₀.succAbove i, t, h1 i t, ?_, h2 i t⟩,
    fun j u hju => ?_⟩
  · rintro u ⟨i, j, s, t, hs, ht, hne⟩
    obtain rfl := (hball i s).1 (hs ▸ h3 u)
    obtain rfl := (hball j t).1 (ht ▸ h3 u)
    exact hne ⟨rfl, h5 s t (hs.trans ht.symm)⟩
  · rw [hderiv]
  · rcases Fin.eq_self_or_eq_succAbove j₀ j with rfl | ⟨i, rfl⟩
    · exact absurd (h3 u) hju
    · exact ⟨i, u, (h1 i u).symm, by rw [hderiv], (h2 i u).symm⟩

/-- **The births with given curves.**  The diagram `D'` comes from `D` by a birth
`Diagram.PlaneDiagram.IsBirthIn` of the curve `j₀` exactly if it does so by a birth
`Published.LinkMovie.IsBirthIn` and its curves other than `j₀` are those of `D`, in their order and
with their parameters. -/
theorem planeDiagram_isBirthIn_iff {D' : PlaneDiagram (n + 1)} {j₀ : Fin (n + 1)} :
    D.IsBirthIn D' j₀ x r ↔
      LinkMovie.IsBirthIn x r D D' ∧ ∀ i t, D' (j₀.succAbove i) t = D i t := by
  refine ⟨fun h => ⟨isBirthIn_of_isBirthIn h, h.1⟩,
    fun ⟨⟨hoff, ⟨k, hball, hk⟩, hag, _⟩, hc⟩ => ?_⟩
  obtain rfl : j₀ = k := by
    rcases Fin.eq_self_or_eq_succAbove j₀ k with rfl | ⟨i, rfl⟩
    · rfl
    · exact absurd (ball_subset_closedBall (hc i 0 ▸ (hball _ 0).2 rfl)) (hoff i 0)
  refine ⟨hc, fun i t => ?_, fun t => (hball _ t).2 rfl, hoff,
    fun s t hst => (sameParam_of_eq hk hst).2⟩
  obtain ⟨j, u, h1, h2, h3⟩ := hag i t fun h => hoff i t (ball_subset_closedBall h)
  -- the curve of `D'` through this point in this direction is the one with the same number
  obtain ⟨rfl, l, hl⟩ : SameParam j (j₀.succAbove i) u t := by
    by_contra hne
    rw [← show D' (j₀.succAbove i) = D i from funext (hc i)] at h2
    exact sameRay_or_sameRay_neg_iff_not_linearIndependent.1 (Or.inl h2)
      (D'.transversal (h1.trans (hc i t).symm) hne)
  have hp : Function.Periodic (D'.IsOver (j₀.succAbove i)) (2 * Real.pi) := fun s =>
    propext (D'.isOver_periodic _ s)
  rw [← h3, sub_eq_iff_eq_add'.1 hl, hp.int_mul l t]

/-- A birth stays a birth when the curves of the second diagram are numbered and parametrized in
another way. -/
theorem isBirthIn_of_isRenumbered (h : LinkMovie.IsBirthIn x r D D')
    (h' : PlanePicture.IsRenumbered D' D'') : LinkMovie.IsBirthIn x r D D'' := by
  obtain ⟨hoff, ⟨i, hball, hi⟩, hag, hag'⟩ := h
  obtain ⟨hr, hr'⟩ := PlanePicture.agreeOutside_zero_iff (c := x).2 h'
  refine ⟨hoff, ?_, runsAlongOutside_trans hag (runsAlongOutside_of_zero hr),
    runsAlongOutside_trans (runsAlongOutside_of_zero hr') hag'⟩
  obtain ⟨σ, φ, hφ, hD⟩ := h'
  have hball' : ∀ j u, D'' j u ∈ ball x r ↔ j = σ.symm i := fun j u => by
    rw [(hD j u).1, hball, Equiv.eq_symm_apply]
  refine ⟨σ.symm i, hball', ?_⟩
  rintro u ⟨j, l, s, t, hs, ht, hne⟩
  have hu := (hball' _ u).2 rfl
  obtain rfl := (hball' j s).1 (hs ▸ hu)
  obtain rfl := (hball' l t).1 (ht ▸ hu)
  refine hne ((sameParam_reparam_iff hφ).1 ⟨rfl, ?_⟩)
  have h1 : D' i (φ (σ.symm i) s) = D' i (φ (σ.symm i) t) := by
    have h2 := hs.trans ht.symm
    rwa [(hD _ _).1, (hD _ _).1, Equiv.apply_symm_apply] at h2
  exact (sameParam_of_eq hi h1).2

/-- **The births of plane diagrams.**  The birth `Published.LinkMovie.IsBirthIn`, in which the
diagrams are compared as pictures, is the birth `Diagram.PlaneDiagram.IsBirthIn`, in which the
second diagram consists of the curves of the first and of the new circle, up to the numbers and the
parameters of the curves of the second diagram. -/
theorem isBirthIn_iff : LinkMovie.IsBirthIn x r D D' ↔
    ∃ (E : PlaneDiagram (n + 1)) (j₀ : Fin (n + 1)), D.IsBirthIn E j₀ x r ∧
      PlanePicture.IsRenumbered E D' := by
  refine ⟨fun h => ?_,
    fun ⟨E, j₀, h, h'⟩ => isBirthIn_of_isRenumbered (isBirthIn_of_isBirthIn h) h'⟩
  obtain ⟨hoff, ⟨i, hball, hi⟩, hag, hag'⟩ := h
  have hne : ∀ (a : Fin n) s t, simpleCurve D' i hi 0 s + 0 ≠ D a t := fun a s t hst =>
    hoff a t (hst ▸ ball_subset_closedBall ((add_zero (D' i s)).symm ▸ (hball i s).2 rfl))
  set E := (simpleCurve D' i hi).consKnot 0 D hne with hE
  have hE0 : E 0 = D' i := funext fun t => add_zero _
  have hEs : ∀ a : Fin n, E a.succ = D a := fun a => consKnot_succ _ _ _ _ a
  have hEo : ∀ (a : Fin n) t, E.IsOver a.succ t ↔ D.IsOver a t := fun a t =>
    consKnot_isOver_succ _ _ _ _ a t
  have hEo0 : ∀ t, ¬ E.IsOver 0 t := fun t h => h
  have hio : ∀ t, ¬ D'.IsOver i t := fun t ho => by
    obtain ⟨j, u, h1, h2⟩ := D'.isOver_crossing ho
    exact hi t (D'.mem_crossings h1 h2)
  refine ⟨E, 0, ⟨fun a t => ?_, fun a t => ?_, fun t => ?_, hoff, fun s t hst => ?_⟩,
    (PlanePicture.agreeOutside_zero_iff (c := x)).1 ⟨fun a t _ => ?_, fun j u _ => ?_⟩⟩
  · rw [Fin.succAbove_zero, hEs]
  · rw [Fin.succAbove_zero, hEo]
  · rw [hE0]
    exact (hball i t).2 rfl
  · rw [hE0] at hst
    exact (sameParam_of_eq hi hst).2
  · induction a using Fin.cases with
    | zero => exact ⟨i, t, by rw [hE0], by rw [hE0], iff_of_false (hio t) (hEo0 t)⟩
    | succ a =>
      obtain ⟨j, u, h1, h2, h3⟩ := hag a t fun h => hoff a t (ball_subset_closedBall h)
      exact ⟨j, u, by rw [h1, hEs], by rwa [hEs], h3.trans (hEo a t).symm⟩
  · by_cases hj : j = i
    · subst hj
      exact ⟨0, u, by rw [hE0], by rw [hE0], iff_of_false (hEo0 u) (hio u)⟩
    · obtain ⟨a, t, h1, h2, h3⟩ := hag' j u fun h => hj ((hball j u).1 h)
      exact ⟨a.succ, t, by rw [hEs, h1], by rwa [hEs], (hEo a t).trans h3⟩

end Published.Links.PlaneBirth
