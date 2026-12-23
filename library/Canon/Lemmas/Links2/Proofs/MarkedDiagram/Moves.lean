import Canon.Lemmas.Diagram.ClaspKink
import Canon.Lemmas.Links2.Proofs.MarkedDiagram.ThirdMove
import Canon.Lemmas.Skein.MarkedReidemeister.Flip.Main

/-!
# The moves of marked diagrams

The moves of marked diagrams of the proofs are the official ones, up to the choice of one of two
opposite marked corners at each vertex, and the sequences of isotopies and moves are the same.

## Main results

* `Published2.Links.MarkedDiagram.isMoveTwo_iff`: the second move.
* `Published2.Links.MarkedDiagram.moveSequence_toPeriodOne_iff`: sequences of isotopies and moves.
-/

open Set Function
open scoped Real Manifold ContDiff

namespace Published2.Links.MarkedDiagram

open Diagram.PlaneDiagram (OnArc InArc)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {n n' : ℕ} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}

/-- Pushing one strand over another in a diagram does the same in the diagram with its components
renumbered. -/
theorem addsBigon_reindex {D X : Diagram.MarkedDiagram J F n'} {i j : Fin n} {a b a' b' : ℝ}
    {p q : ℝ × ℝ} {σ : Fin n ≃ Fin n'} (h : D.AddsBigon X e (σ i) (σ j) a b a' b' p q) :
    (D.reindex σ).AddsBigon (X.reindex σ) e i j a b a' b' p q := by
  have hon : ∀ {i k a b u}, OnArc (σ i) a b (σ k) u ↔ OnArc i a b k u := fun {i k a b u} =>
    and_congr_left fun _ => σ.injective.eq_iff
  have hin : ∀ {i k a b u}, InArc i a b k u ↔ InArc (σ i) a b (σ k) u := fun {i k a b u} =>
    and_congr_left fun _ => σ.injective.eq_iff.symm
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  exact ⟨h₁, fun k u hi hj => h₂ (σ k) u (hin.not.1 hi) (hin.not.1 hj),
    fun k u => (h₃ (σ k) u).trans (or_congr hon hon),
    fun k u => (h₄ (σ k) u).trans (or_congr hon hon), h₅⟩

open Diagram.MarkedDiagram (reindex_reindex' reindex_refl' isotopicVia_reindex' MoveEquivalentVia)

/-- Renumbering the components of a diagram and back. -/
theorem reindex_reindex_symm (G : Diagram.MarkedDiagram J F n') (σ : Fin n ≃ Fin n') :
    (G.reindex σ).reindex σ.symm = G := by
  rw [reindex_reindex', Equiv.symm_trans_self, reindex_refl']

variable [IsManifold J ∞ F] [T2Space F] {D : Diagram.MarkedDiagram J F n}
  {G : Diagram.MarkedDiagram J F n'} {σ : Fin n ≃ Fin n'}

/-- **The official second move**, to a diagram with its components renumbered, is the second move of
the proofs. -/
theorem isMoveTwo_of_isMove2 (h : D.IsMove2 (G.reindex σ)) :
    (toPeriodOne D).IsMoveTwo (toPeriodOne G) σ := by
  rcases h with ⟨e, i, j, a, b, a', b', p, q, h⟩ | ⟨e, i, j, a, b, a', b', p, q, h⟩
  · exact .inl (addsBigon_of_official h)
  · have h' := addsBigon_reindex (σ := σ.symm) (i := σ i) (j := σ j) (by simpa using h)
    rw [reindex_reindex_symm] at h'
    exact .inr (addsBigon_of_official h')

/-- **The second move of the proofs** is the official second move, up to opposite marked corners. -/
theorem exists_isMove2_of_isMoveTwo (h : (toPeriodOne D).IsMoveTwo (toPeriodOne G) σ) :
    ∃ X Y, D.FlipEquivalent X ∧ G.FlipEquivalent Y ∧ X.IsMove2 (Y.reindex σ) := by
  have hrefl : ∀ {n} {X : Diagram.MarkedDiagram J F n}, X.FlipEquivalent X := fun {_ _} =>
    toPeriodOne_eq_iff.1 rfl
  rcases h with h | h
  · obtain ⟨X, hX, h⟩ := exists_addsBigon h
    have hX' := flipEquivalent_reindex hX σ.symm
    rw [reindex_reindex_symm] at hX'
    exact ⟨D, X.reindex σ.symm, hrefl, hX', .inl ((reindex_reindex_symm X σ.symm).symm ▸ h)⟩
  · obtain ⟨Y, hY, e, i, j, a, b, a', b', p, q, h⟩ := exists_addsBigon h
    have hY' := reindex_reindex_symm D σ.symm ▸ flipEquivalent_reindex hY σ
    exact ⟨Y.reindex σ, G, hY', hrefl, .inr ⟨e, σ.symm i, σ.symm j, a, b, a', b', p, q,
      addsBigon_reindex (by simpa using h)⟩⟩

/-- **The second moves of marked diagrams agree**: a second move of the proofs leads from one
diagram of the proofs to another, with a given correspondence of the components, exactly when an
official second move leads from an official diagram which gives the first to one which gives the
second, with its components renumbered by the correspondence. -/
theorem isMoveTwo_iff {C C' : Canon.MarkedDiagram J F}
    {σ : Fin C.numComponents ≃ Fin C'.numComponents} :
    C.IsMoveTwo C' σ ↔ ∃ (D : Diagram.MarkedDiagram J F C.numComponents)
      (D' : Diagram.MarkedDiagram J F C'.numComponents),
      toPeriodOne D = C ∧ toPeriodOne D' = C' ∧ D.IsMove2 (D'.reindex σ) := by
  constructor
  · obtain ⟨n, D, rfl⟩ : ∃ n, ∃ D : Diagram.MarkedDiagram J F n, toPeriodOne D = C :=
      ⟨_, exists_toPeriodOne_eq C⟩
    obtain ⟨n', D', rfl⟩ : ∃ n', ∃ D' : Diagram.MarkedDiagram J F n', toPeriodOne D' = C' :=
      ⟨_, exists_toPeriodOne_eq C'⟩
    intro h
    obtain ⟨X, Y, hX, hY, h'⟩ := exists_isMove2_of_isMoveTwo h
    exact ⟨X, Y, (toPeriodOne_eq_iff.2 hX).symm, (toPeriodOne_eq_iff.2 hY).symm, h'⟩
  · rintro ⟨D, D', hD, hD', h⟩
    have key : ∀ {n n'} {D : Diagram.MarkedDiagram J F n} {D' : Diagram.MarkedDiagram J F n'}
        {σ : Fin n ≃ Fin n'}, D.IsMove2 (D'.reindex σ) → ∀ {C C' : Canon.MarkedDiagram J F}
        {τ : Fin C.numComponents ≃ Fin C'.numComponents}, toPeriodOne D = C →
        toPeriodOne D' = C' → HEq σ τ → C.IsMoveTwo C' τ := by
      rintro n n' D D' σ h _ _ τ rfl rfl hσ
      obtain rfl := eq_of_heq hσ
      exact isMoveTwo_of_isMove2 h
    exact key h hD hD' HEq.rfl

/-- A step of the proofs between official diagrams is a sequence of official isotopies and moves. -/
theorem moveEquivalentVia_of_isMoveStep (h : (toPeriodOne D).IsMoveStep (toPeriodOne G) σ) :
    D.MoveEquivalentVia σ G := by
  have hto : ∀ {X : Diagram.MarkedDiagram J F n}, (G.reindex σ).FlipEquivalent X →
      X.MoveEquivalentVia σ G := fun hX =>
    (toPeriodOne_eq_iff.1 (toPeriodOne_eq_iff.2 hX).symm).moveEquivalentVia.isotopy
      (isotopicVia_reindex' G σ)
  have hfrom : ∀ {Y : Diagram.MarkedDiagram J F n'}, (D.reindex σ.symm).FlipEquivalent Y →
      D.MoveEquivalentVia σ Y := fun hY => by
    have h := isotopicVia_reindex' (D.reindex σ.symm) σ
    rw [show (D.reindex σ.symm).reindex σ = D from reindex_reindex_symm D σ.symm] at h
    exact (MoveEquivalentVia.refl.isotopy h).trans' hY.moveEquivalentVia
  rcases h with h | (h | h) | (h | h) | h
  · obtain ⟨X, hX, h⟩ := exists_isotopicVia_of_isIsotopicVia h
    exact (MoveEquivalentVia.refl.isotopy h).trans'
      (toPeriodOne_eq_iff.1 (toPeriodOne_eq_iff.2 hX).symm).moveEquivalentVia
  · obtain ⟨X, hX, h⟩ := exists_addsKink_of_addsCurl h
    exact (MoveEquivalentVia.refl.move1 (.inl h)).trans' (hto hX)
  · obtain ⟨Y, hY, h⟩ := exists_addsKink_of_addsCurl h
    exact (hfrom hY).move1 (.inr h)
  · obtain ⟨X, hX, h⟩ := exists_addsBigon h
    exact (MoveEquivalentVia.refl.move2 (.inl h)).trans' (hto hX)
  · obtain ⟨Y, hY, h⟩ := exists_addsBigon h
    exact (hfrom hY).move2 (.inr h)
  · obtain ⟨X, hX, h⟩ := exists_isMove3_of_isMoveThree h
    exact (MoveEquivalentVia.refl.move3 h).trans' (hto hX)

/-- A sequence of official isotopies and moves is one of the proofs. -/
theorem moveSequence_of_moveEquivalentVia (h : D.MoveEquivalentVia σ G) :
    (toPeriodOne D).MoveSequence (toPeriodOne G) σ := by
  have step : ∀ {n'} {σ : Fin n ≃ Fin n'} {X Y : Diagram.MarkedDiagram J F n'},
      (toPeriodOne D).MoveSequence (toPeriodOne X) σ →
      (toPeriodOne X).IsMoveStep (toPeriodOne Y) (Equiv.refl (Fin n')) →
      (toPeriodOne D).MoveSequence (toPeriodOne Y) σ := fun h h' => h.step h'
  induction h with
  | refl => exact .refl _
  | isotopy _ h ih =>
    exact ih.step (.inl (isIsotopicVia_of_isotopicVia (toPeriodOne_eq_iff.1 rfl) h))
  | move1 _ h ih =>
    refine step ih (.inr (.inl ?_))
    rcases h with ⟨e, i, a, b, s, t, h⟩ | ⟨e, i, a, b, s, t, h⟩
    exacts [.inl (addsCurl_of_addsKink (σ := Equiv.refl _) h),
      .inr (addsCurl_of_addsKink (σ := Equiv.refl _) h)]
  | move2 _ h ih => exact step ih (.inr (.inr (.inl (isMoveTwo_of_isMove2 h))))
  | move3 _ h ih => exact step ih (.inr (.inr (.inr (isMoveThree_of_isMove3 h))))

/-- A sequence of isotopies and moves of the proofs is an official one, for the diagrams of the
proofs given by official diagrams. -/
private theorem moveEquivalentVia_of_moveSequence {C C' : Canon.MarkedDiagram J F}
    {τ : Fin C.numComponents ≃ Fin C'.numComponents} (h : C.MoveSequence C' τ) :
    ∀ {n n'} {D : Diagram.MarkedDiagram J F n} {G : Diagram.MarkedDiagram J F n'}
      {σ : Fin n ≃ Fin n'}, toPeriodOne D = C → toPeriodOne G = C' → HEq σ τ →
      D.MoveEquivalentVia σ G := by
  induction h with
  | refl =>
    rintro n n' D G σ rfl hG hσ
    obtain rfl : n' = n := congrArg Canon.MarkedDiagram.numComponents hG
    obtain rfl := eq_of_heq hσ
    exact (toPeriodOne_eq_iff.1 hG.symm).moveEquivalentVia
  | @step X C' _ _ h hs ih =>
    rintro n n' D G σ rfl rfl hσ
    obtain rfl := eq_of_heq hσ
    obtain ⟨m, X, rfl⟩ : ∃ m, ∃ Y : Diagram.MarkedDiagram J F m, toPeriodOne Y = X :=
      ⟨_, exists_toPeriodOne_eq _⟩
    exact (ih rfl rfl HEq.rfl).trans' (moveEquivalentVia_of_isMoveStep hs)

/-- **The sequences of isotopies and moves of marked diagrams agree**: a sequence of isotopies and
moves of the proofs leads from one official diagram to another, with a given correspondence of the
components, exactly when an official one does. Every diagram of the proofs is given by an official
one, by `Published2.Links.MarkedDiagram.exists_toPeriodOne_eq`. -/
theorem moveSequence_toPeriodOne_iff :
    (toPeriodOne D).MoveSequence (toPeriodOne G) σ ↔ D.MoveEquivalentVia σ G :=
  ⟨fun h => moveEquivalentVia_of_moveSequence h rfl rfl HEq.rfl, moveSequence_of_moveEquivalentVia⟩

end Published2.Links.MarkedDiagram
