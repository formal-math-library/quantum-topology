import Canon.Lemmas.FurtherTheory.KnotTriangulations.Signs
import Canon.Lemmas.FurtherTheory.KnotTriangulations.Tables
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Tables

/-!
# Glued pairs of triangulations with numbered edges

If the edges of a triangulation are numbered, a table with its gluings and with the edges of one
number as marked edges gives glued pairs.

## Main results

* `FurtherProofs.HTriangulationLimit.isGluedPair_of_table`
* `FurtherProofs.HTriangulationLimit.isLinked_of_rank`
-/

open FurtherTheory FurtherTheory.TriangulationSigns QuantisationTheory.FiveTwo QuantumTeichmuller

namespace FurtherProofs.HTriangulationLimit

variable {X : OrderedTriangulation}

/-- If every tetrahedron but one has a glued side with a tetrahedron of smaller rank behind it, any
two are linked by glued sides. -/
theorem isLinked_of_rank (t₀ : X.Tet) (side : X.Tet → Fin 4) (rank : X.Tet → ℕ)
    (h : ∀ t, t = t₀ ∨ rank (X.partner (t, side t)).1 < rank t) : IsLinked X := by
  have key : ∀ t, Relation.ReflTransGen (fun a b => ∃ i, (X.partner (a, i)).1 = b) t t₀ ∧
      Relation.ReflTransGen (fun a b => ∃ i, (X.partner (a, i)).1 = b) t₀ t := fun t => by
    induction hn : rank t using Nat.strong_induction_on generalizing t with
    | _ n ih =>
      rcases h t with rfl | hlt
      · exact ⟨.refl, .refl⟩
      · obtain ⟨h1, h2⟩ := ih _ (hn ▸ hlt) _ rfl
        exact ⟨.head ⟨side t, rfl⟩ h1, .tail h2 ⟨(X.partner (t, side t)).2, by
          rw [Prod.mk.eta, X.partner_involutive]⟩⟩
  exact fun t t' => (key t).1.trans (key t').2

/-- **The glued pair of a table with numbered edges**, its marked edges being those with the number
`c`. -/
theorem isGluedPair_of_table {m l : ℕ} {τ : Fin m ≃ X.Tet} [Nonempty X.Tet] (hX : X.IsClosed)
    (h : ∀ x y : X.Tet × Fin 4, Relation.EqvGen (CornerStep X) x y) {G : MarkedGluing m}
    (hG : IsTable τ.symm G) {E : Fin l ≃ X.Edge} {lab : Fin m → Fin 6 → Fin l}
    (hE : ∀ k q, X.edge (τ k) (tetEdge q) = E (lab k q)) {c : Fin l}
    (hm : ∀ k a b, G.mark k a b = true ↔ ∃ q, (tetEdge q).1 = {a, b} ∧ lab k q = c)
    {M : Type*} [TopologicalSpace M] (ψ : G.Space ≃ₜ M) :
    IsGluedPair X (ψ '' G.markedSet) (E c) := by
  refine isGluedPair_image hX h hG (fun t a b => ?_) ψ
  obtain ⟨k, rfl⟩ := τ.surjective t
  rw [τ.symm_apply_apply, hm]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨tetEdge q, hq, hE k q⟩
  · rintro ⟨s, hs, he⟩
    obtain ⟨q, rfl⟩ := tetEdge_bijective.2 s
    exact ⟨q, hs, E.injective ((hE k q).symm.trans he)⟩

end FurtherProofs.HTriangulationLimit
