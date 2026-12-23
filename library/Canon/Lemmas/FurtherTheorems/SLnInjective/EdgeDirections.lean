/-
The edges of an ideal triangulation can be directed so that no face is entered through all its
three sides or left through all of them.
-/
import Canon.Lemmas.RibbonGraph.Chains
import Canon.Surface.IdealTriangulation

/-!
# Balanced directions of the edges of an ideal triangulation

A direction of an edge across it says which of its two sides is left and which is entered.  Two
sides of every face are joined to a ribbon; the ribbons of all faces, joined along the edges, form
chains, and running along the chains gives directions for which each face is entered through one
of the two joined sides and left through the other.

## Main results

* `FurtherTheorems.SLnInjective.exists_endDirection`: the ends of ribbons can be divided into first
  and last ends so that the two ends of a ribbon differ and matched ends differ.
* `FurtherTheorems.SLnInjective.exists_edgeDirections`: balanced directions of the edges of an ideal
  triangulation.
-/

open RibbonGraphB RibbonGraphB.Chain

namespace FurtherTheorems.SLnInjective

/-- For a matching of the ends of finitely many ribbons, the ends can be divided into two kinds so
that the two ends of every ribbon are of different kinds, and so are any two matched ends. -/
theorem exists_endDirection {P : Type*} [Finite P] (M : Matching P) :
    ∃ δ : P × Bool → Bool, (∀ x, δ (turn x) = !δ x) ∧ ∀ x, M.mate x ≠ x → δ (M.mate x) = !δ x := by
  classical
  have key : ∀ x, (∃ R j, j < M.len R ∧ M.piece R j = x) ↔
      ¬∃ R j, j < M.len R ∧ M.piece R j = turn x := by
    intro x
    constructor
    · rintro ⟨R, j, hj, rfl⟩ ⟨R', j', hj', h⟩
      have hf : (M.piece R' j').1 = (M.piece R j).1 := by rw [h, turn_fst]
      obtain rfl := M.eq_of_piece_fst_eq hf
      obtain rfl := M.piece_fst_injective _ hj' hj hf
      exact turn_ne _ h.symm
    · intro h
      obtain ⟨j, hj, h' | h'⟩ := M.exists_piece x
      · exact ⟨_, j, hj, h'.symm⟩
      · exact absurd ⟨_, j, hj, (turn_turn _).symm.trans (congrArg turn h'.symm)⟩ h
  refine ⟨fun x => decide (∃ R j, j < M.len R ∧ M.piece R j = x), fun x => ?_, fun x hx => ?_⟩
  · have := key x
    by_cases h : ∃ R j, j < M.len R ∧ M.piece R j = x
    · simp only [h, this.1 h, decide_true, decide_false, Bool.not_true]
    · have h' : ∃ R j, j < M.len R ∧ M.piece R j = turn x := by
        by_contra h'
        exact h (this.2 h')
      simp only [h, h', decide_true, decide_false, Bool.not_false]
  · have main : ∀ x, M.mate x ≠ x → (∃ R j, j < M.len R ∧ M.piece R j = x) →
        ¬∃ R j, j < M.len R ∧ M.piece R j = M.mate x := by
      rintro x hx ⟨R, j, hj, rfl⟩
      rw [key, not_not]
      have hL := M.len_pos R
      rcases M.mate_piece_eq hx with ⟨h1, h2⟩ | ⟨-, rfl, h2⟩
      · exact ⟨R, j - 1, by omega, by rw [h2, turn_turn]⟩
      · exact ⟨R, M.len R - 1, by omega, by rw [h2, turn_turn]⟩
    have main' : ∀ x, M.mate x ≠ x → (¬∃ R j, j < M.len R ∧ M.piece R j = x) →
        ∃ R j, j < M.len R ∧ M.piece R j = M.mate x := by
      intro x hx h
      have h' : ∃ R j, j < M.len R ∧ M.piece R j = turn x := by
        by_contra h'
        exact h ((key x).2 h')
      obtain ⟨R, j, hj, hj'⟩ := h'
      have hx' : x = turn (M.piece R j) := by rw [hj', turn_turn]
      have hL := M.len_pos R
      rw [hx'] at hx ⊢
      rcases M.mate_turn_piece_eq hj hx with ⟨h1, h2⟩ | ⟨-, -, h2⟩
      · exact ⟨R, j + 1, h1, h2.symm⟩
      · exact ⟨R, 0, hL, h2.symm⟩
    by_cases h : ∃ R j, j < M.len R ∧ M.piece R j = x
    · simp only [h, main x hx h, decide_true, decide_false, Bool.not_true]
    · simp only [h, main' x hx h, decide_true, decide_false, Bool.not_false]

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- **Balanced directions.** The edges of an ideal triangulation can be directed, across
themselves, so that every face is entered through one of its sides `0` and `1` and left through
the other: `δ f k` says whether the face `f` is entered through its side `k`, and of two glued
sides one is entered and the other left. -/
theorem exists_edgeDirections (lam : Surface.IdealTriangulation S F E) :
    ∃ δ : F → Fin 3 → Bool,
      (∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l → δ g l = !δ f k) ∧
        ∀ f, δ f 1 = !δ f 0 := by
  classical
  have := lam.finite_faces
  -- the ends of the ribbons: two ribbons for each face, the second with one free end
  let e : (F × Bool) × Bool → Option (F × Fin 3) := fun x =>
    match x with
    | ((f, false), false) => some (f, 0)
    | ((f, false), true) => some (f, 1)
    | ((f, true), false) => some (f, 2)
    | ((_, true), true) => none
  let i : F × Fin 3 → (F × Bool) × Bool := fun p =>
    if p.2 = 0 then ((p.1, false), false) else if p.2 = 1 then ((p.1, false), true) else
      ((p.1, true), false)
  have hei : ∀ p, e (i p) = some p := by
    rintro ⟨f, k⟩
    fin_cases k <;> rfl
  have hie : ∀ x p, e x = some p → i p = x := by
    rintro ⟨⟨f, _ | _⟩, _ | _⟩ p h <;> simp only [e, Option.some.injEq, reduceCtorEq] at h <;>
      subst h <;> rfl
  -- the other side of an edge
  let μ : F × Fin 3 → F × Fin 3 := fun p =>
    if h : ∃ q, p ≠ q ∧ lam.side p.1 p.2 = lam.side q.1 q.2 then h.choose else p
  have hμ : ∀ p q, p ≠ q → lam.side p.1 p.2 = lam.side q.1 q.2 → μ p = q := by
    intro p q hpq h
    have h' : ∃ q, p ≠ q ∧ lam.side p.1 p.2 = lam.side q.1 q.2 := ⟨q, hpq, h⟩
    have h1 : μ p = h'.choose := dif_pos h'
    have h2 := h'.choose_spec
    rw [← h1] at h2
    rcases lam.side_le_two (μ p) p q h2.2.symm h with h3 | h3 | h3
    · exact absurd h3.symm h2.1
    · exact absurd h3 hpq
    · exact h3
  have hμμ : ∀ p, μ (μ p) = p := by
    intro p
    by_cases h' : ∃ q, p ≠ q ∧ lam.side p.1 p.2 = lam.side q.1 q.2
    · obtain ⟨q, h1, h2⟩ := h'
      rw [hμ p q h1 h2, hμ q p h1.symm h2.symm]
    · have h1 : μ p = p := dif_neg h'
      rw [h1, h1]
  let M : Matching (F × Bool) :=
    { mate := fun x => (e x).elim x fun p => i (μ p)
      mate_mate := fun x => by
        rcases h : e x with _ | p
        · simp [h]
        · simp [hei, hμμ, hie x p h] }
  obtain ⟨δ, h1, h2⟩ := exists_endDirection M
  refine ⟨fun f k => δ (i (f, k)), fun f k g l hne h => ?_, fun f => h1 ((f, false), false)⟩
  have h3 : M.mate (i (f, k)) = i (g, l) := by
    simp only [M, hei, Option.elim_some, hμ _ _ hne h]
  have h4 : M.mate (i (f, k)) ≠ i (f, k) := by
    rw [h3]
    intro h5
    exact hne (Option.some_injective _ ((hei _).symm.trans ((congrArg e h5.symm).trans (hei _))))
  exact (congrArg δ h3).symm.trans (h2 _ h4)

end FurtherTheorems.SLnInjective
