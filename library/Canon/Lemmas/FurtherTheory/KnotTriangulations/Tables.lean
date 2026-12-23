/-
The pairs glued from the H-triangulations of the knots 4₁ and 5₂.
-/
import Canon.FurtherTheory.KnotTriangulations
import Canon.Lemmas.FurtherTheory.KnotTriangulations.Realisation

/-!
# The pairs of the H-triangulations of the knots `4₁` and `5₂`

In the H-triangulations of the figure-eight knot and of the knot `5₂` the edge of the knot is alone
in its class, and there is one vertex.  So a space homeomorphic to that of a table with the gluings
of one of them and the knot as marked edge is glued from the triangulation.

## Main results

* `FurtherTheory.TriangulationSigns.isGluedPair_figureEightHTriangulation`
* `FurtherTheory.TriangulationSigns.isGluedPair_fiveTwoHTriangulation`
-/

noncomputable section

open TuraevViro QuantumTeichmuller

namespace FurtherTheory.TriangulationSigns

/-- If every element but one is joined by a step to one of smaller rank, any two are equivalent. -/
theorem eqvGen_of_rank {α : Type*} {r : α → α → Prop} (x₀ : α) (parent : α → α) (rank : α → ℕ)
    (h : ∀ x, x = x₀ ∨ rank (parent x) < rank x ∧ r (parent x) x) (x y : α) :
    Relation.EqvGen r x y := by
  have key : ∀ x, Relation.EqvGen r x₀ x := fun x => by
    induction hn : rank x using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      rcases h x with rfl | ⟨hlt, hr⟩
      · exact .refl _
      · exact .trans _ _ _ (ih _ (hn ▸ hlt) _ rfl) (.rel _ _ hr)
  exact .trans _ _ _ (.symm _ _ (key x)) (key y)

variable {X : OrderedTriangulation}

/-- The gluings do not join the edge `s₀` of the tetrahedron `t₀` to another edge of a
tetrahedron. -/
def IsAlone (t₀ : X.Tet) (s₀ : Finset (Fin 4)) : Prop :=
  ∀ (t : X.Tet) (i : Fin 4) (j k : Fin 3),
    (t = t₀ ∧ ({i.succAbove j, i.succAbove k} : Finset (Fin 4)) = s₀) ↔
      ((X.partner (t, i)).1 = t₀ ∧
        ({(X.partner (t, i)).2.succAbove j, (X.partner (t, i)).2.succAbove k} :
          Finset (Fin 4)) = s₀)

/-- An edge that is alone in its class. -/
theorem IsAlone.edge_eq_iff {t₀ : X.Tet} {s₀ : TetEdge} (h : IsAlone t₀ s₀.1) {t : X.Tet}
    {s : TetEdge} : X.edge t s = X.edge t₀ s₀ ↔ t = t₀ ∧ s = s₀ := by
  refine ⟨fun he => ?_, fun ⟨ht, hs⟩ => by rw [ht, hs]⟩
  let f : X.Edge → Prop := Quot.lift (fun x => x.1 = t₀ ∧ x.2 = s₀) <| by
    rintro ⟨t, s⟩ ⟨t', s'⟩ ⟨i, j, k, -, ht, hs, hs'⟩
    simp only [Subtype.ext_iff] at hs hs' ht ⊢
    rw [hs, hs', ht]
    exact propext (h t i j k)
  exact (congrArg f he : f (X.edge t s) = f (X.edge t₀ s₀)).mpr ⟨rfl, rfl⟩

/-- **The glued pair of a table with one marked edge**, which is alone in its class. -/
theorem isGluedPair_of_isAlone {n : ℕ} {ν : X.Tet ≃ Fin n} {G : MarkedGluing n} (hX : X.IsClosed)
    (h : ∀ x y : X.Tet × Fin 4, Relation.EqvGen (CornerStep X) x y) (hG : IsTable ν G)
    {t₀ : X.Tet} {s₀ : TetEdge} (h₀ : IsAlone t₀ s₀.1)
    (hm : ∀ t a b, G.mark (ν t) a b = true ↔ t = t₀ ∧ ({a, b} : Finset (Fin 4)) = s₀.1)
    {M : Type*} [TopologicalSpace M] (ψ : G.Space ≃ₜ M) :
    IsGluedPair X (ψ '' G.markedSet) (X.edge t₀ s₀) := by
  have : Nonempty X.Tet := ⟨t₀⟩
  refine isGluedPair_image hX h hG (fun t a b => (hm t a b).trans ⟨fun ⟨ht, hab⟩ =>
    ⟨s₀, hab.symm, h₀.edge_eq_iff.2 ⟨ht, rfl⟩⟩, ?_⟩) ψ
  rintro ⟨s, hs, he⟩
  obtain ⟨ht, rfl⟩ := h₀.edge_eq_iff.1 he
  exact ⟨ht, hs.symm⟩

/-- **The pair of the H-triangulation of the figure-eight knot.** A space homeomorphic to that of a
table with its gluings is glued from the triangulation, the image of the marked edge being the edge
of the knot. -/
theorem isGluedPair_figureEightHTriangulation {G : MarkedGluing 3}
    (hG : ∀ (t : Fin 3) (i : Fin 4),
      G.next t i = (figureEightHTriangulation.partner (t, i)).1 ∧
        G.perm t i i = (figureEightHTriangulation.partner (t, i)).2 ∧
        ∀ k, G.perm t i (i.succAbove k) =
          (figureEightHTriangulation.partner (t, i)).2.succAbove k)
    (hm : ∀ t a b, G.mark t a b = true ↔ t = 0 ∧ ({a, b} : Finset (Fin 4)) = {2, 3})
    {M : Type*} [TopologicalSpace M] (ψ : G.Space ≃ₜ M) :
    IsGluedPair figureEightHTriangulation (ψ '' G.markedSet)
      (figureEightHTriangulation.edge (0 : Fin 3) ⟨{2, 3}, rfl⟩) := by
  refine isGluedPair_of_isAlone (ν := (Equiv.refl (Fin 3) : figureEightHTriangulation.Tet ≃ Fin 3))
    (G := G) (fun s => ?_) ?_ (fun t i => hG t i) ?_ (fun t a b => hm t a b) ψ
  · revert s
    show ∀ s : Fin 3 × Fin 4, figureEightHTriangulation.partner s ≠ s
    unfold figureEightHTriangulation
    decide
  · exact eqvGen_of_rank (α := Fin 3 × Fin 4) (0, 3)
      (fun x => (![![(0, 1), (1, 2), (2, 2), (0, 3)], ![(2, 1), (2, 0), (2, 3), (0, 3)],
        ![(0, 0), (1, 2), (1, 1), (1, 3)]] : Fin 3 → Fin 4 → Fin 3 × Fin 4) x.1 x.2)
      (fun x => (![![5, 4, 9, 0], ![5, 7, 3, 1], ![6, 4, 8, 2]] : Fin 3 → Fin 4 → ℕ) x.1 x.2)
      (by unfold CornerStep figureEightHTriangulation; decide)
  · show ∀ (t : Fin 3) (i : Fin 4) (j k : Fin 3), _
    unfold figureEightHTriangulation
    decide

/-- **The pair of the H-triangulation of the knot `5₂`.** A space homeomorphic to that of a table
with its gluings is glued from the triangulation, the image of the marked edge being the edge of the
knot. -/
theorem isGluedPair_fiveTwoHTriangulation {G : MarkedGluing 4}
    (hG : ∀ (t : Fin 4) (i : Fin 4),
      G.next t i = (fiveTwoHTriangulation.partner (t, i)).1 ∧
        G.perm t i i = (fiveTwoHTriangulation.partner (t, i)).2 ∧
        ∀ k, G.perm t i (i.succAbove k) = (fiveTwoHTriangulation.partner (t, i)).2.succAbove k)
    (hm : ∀ t a b, G.mark t a b = true ↔ t = 0 ∧ ({a, b} : Finset (Fin 4)) = {2, 3})
    {M : Type*} [TopologicalSpace M] (ψ : G.Space ≃ₜ M) :
    IsGluedPair fiveTwoHTriangulation (ψ '' G.markedSet)
      (fiveTwoHTriangulation.edge (0 : Fin 4) ⟨{2, 3}, rfl⟩) := by
  refine isGluedPair_of_isAlone (ν := (Equiv.refl (Fin 4) : fiveTwoHTriangulation.Tet ≃ Fin 4))
    (G := G) (fun s => ?_) ?_ (fun t i => hG t i) ?_ (fun t a b => hm t a b) ψ
  · revert s
    show ∀ s : Fin 4 × Fin 4, fiveTwoHTriangulation.partner s ≠ s
    unfold fiveTwoHTriangulation
    decide
  · exact eqvGen_of_rank (α := Fin 4 × Fin 4) (0, 3)
      (fun x => (![![(0, 1), (2, 2), (1, 2), (0, 3)], ![(0, 0), (0, 1), (3, 1), (3, 3)],
        ![(1, 0), (3, 2), (1, 3), (0, 3)], ![(1, 1), (2, 0), (1, 3), (2, 3)]] :
          Fin 4 → Fin 4 → Fin 4 × Fin 4) x.1 x.2)
      (fun x => (![![6, 5, 11, 0], ![7, 6, 10, 3], ![8, 5, 4, 1], ![7, 9, 4, 2]] :
        Fin 4 → Fin 4 → ℕ) x.1 x.2)
      (by unfold CornerStep fiveTwoHTriangulation; decide)
  · show ∀ (t : Fin 4) (i : Fin 4) (j k : Fin 3), _
    unfold fiveTwoHTriangulation
    decide

end FurtherTheory.TriangulationSigns

end
