/-
Cuts in the same components.
-/
import Canon.Lemmas.Jacobi.EdgeSubstitution.Move

/-!
# Cuts in the same components

What a symmetric combination gives when it is glued at the cuts of a diagram depends only on the
number of cuts in each component.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram Diagram

variable {k : Type*} [Field k] [CharZero k] {S : Type} {κ : S → SiteKind} {n : ℕ}
  {D : TangleDiagram S} {c c' : Fin n → HalfEdge D.V D.L} {l : List (Fin n)}
  {z : TangleSpace k (colourKinds n)}
  (hz : ∀ σ : Equiv.Perm (Fin n), GaussianParts.recolourHom (k := k) σ z = z)
  {Λ : TangleSpace k (cutKinds κ n SiteKind.circledAsterisk) →ₗ[k] TangleSpace k κ}
  (hΛ : ∀ F : TangleDiagram (S ⊕ Colour n), Λ (of k _ F) = cutPairing k κ (of k _ F) z)

include hz hΛ

/-- A cut moved to another half-edge of its vertex. -/
theorem cutValue_update_of_vertexOf_eq (hl : l.Nodup) {i : Fin n} (hi : i ∈ l)
    {h : HalfEdge D.V D.L} (hh : vertexOf (c i) = vertexOf h) :
    cutValue k κ D (Function.update c i h) hl z = cutValue k κ D c hl z := by
  rcases hc : c i with ⟨v, a⟩ | m
  · rw [hc] at hh
    obtain ⟨w, b⟩ | m := h
    · obtain rfl : v = w := Sum.inl_injective hh
      exact cutValue_update_slot hz hΛ hl hi hc b
    · exact absurd hh Sum.inl_ne_inr
  · rw [hc] at hh
    obtain ⟨w, b⟩ | m' := h
    · exact absurd hh Sum.inr_ne_inl
    · obtain rfl : m = m' := Sum.inr_injective hh
      rw [← hc, Function.update_eq_self]

/-- A cut moved in its component. -/
theorem cutValue_update_of_linked (hl : l.Nodup) {i : Fin n} (hi : i ∈ l)
    {h : HalfEdge D.V D.L} (hh : D.graph.Linked (vertexOf (c i)) (vertexOf h)) :
    cutValue k κ D (Function.update c i h) hl z = cutValue k κ D c hl z := by
  generalize hb : vertexOf h = b at hh
  induction hh generalizing h with
  | refl => exact cutValue_update_of_vertexOf_eq hz hΛ hl hi hb.symm
  | tail _ hbc ih =>
    obtain ⟨x, hx, hx'⟩ := hbc
    have e : cutValue k κ D (Function.update c i (D.graph.pair x)) hl z =
        cutValue k κ D (Function.update c i x) hl z := by
      have := cutValue_update_pair (D := D) (κ := κ) (c := Function.update c i x) hz hl hi
      rwa [Function.update_idem, Function.update_self] at this
    have e' := cutValue_update_of_vertexOf_eq (D := D) (κ := κ)
      (c := Function.update c i (D.graph.pair x)) hz hΛ hl hi (h := h)
      (by rw [Function.update_self, hb, hx'])
    rw [Function.update_idem] at e'
    rw [e', e, ih hx]

/-- All cuts moved in their components. -/
theorem cutValue_congr_of_linked (hl : l.Nodup) (hl' : ∀ i, i ∈ l)
    (h : ∀ i, D.graph.Linked (vertexOf (c i)) (vertexOf (c' i))) :
    cutValue k κ D c' hl z = cutValue k κ D c hl z := by
  classical
  have key : ∀ s : Finset (Fin n),
      cutValue k κ D (fun i => if i ∈ s then c' i else c i) hl z = cutValue k κ D c hl z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [← ih]
      have e : (fun i => if i ∈ insert a s then c' i else c i) =
          Function.update (fun i => if i ∈ s then c' i else c i) a (c' a) := by
        funext i
        by_cases hi : i = a
        · subst hi
          simp
        · rw [Function.update_of_ne hi]
          simp [hi]
      rw [e]
      refine cutValue_update_of_linked hz hΛ hl (hl' a) ?_
      simpa [ha] using h a
  simpa using key Finset.univ

omit hz hΛ in
/-- Two families with equally many members in each component match up to their names. -/
theorem exists_perm_linked (h : ∀ a, Nat.card {i // D.graph.Linked a (vertexOf (c i))} =
      Nat.card {i // D.graph.Linked a (vertexOf (c' i))}) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, D.graph.Linked (vertexOf (c i)) (vertexOf (c' (σ i))) := by
  classical
  let r : Setoid (D.V ⊕ D.L) := ⟨D.graph.Linked, Linked.refl _, Linked.symm, Linked.trans⟩
  have e : ∀ q : Quotient r, Nonempty
      ({i // Quotient.mk r (vertexOf (c i)) = q} ≃ {i // Quotient.mk r (vertexOf (c' i)) = q}) := by
    intro q
    induction q using Quotient.inductionOn with
    | h a =>
      refine Finite.card_eq.mp ?_
      refine Eq.trans ?_ ((h a).trans ?_) <;>
        refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)
      · exact ⟨fun h => Linked.symm (Quotient.exact h), fun h => Quotient.sound (Linked.symm h)⟩
      · exact ⟨fun h => Quotient.sound (Linked.symm h), fun h => Linked.symm (Quotient.exact h)⟩
  refine ⟨Equiv.ofFiberEquiv fun q => (e q).some, fun i => ?_⟩
  exact Linked.symm (Quotient.exact (Equiv.ofFiberEquiv_map (fun q => (e q).some) i))

/-- Only the number of cuts in each component matters. -/
theorem cutValue_eq_of_card
    (h : ∀ a, Nat.card {i // D.graph.Linked a (vertexOf (c i))} =
      Nat.card {i // D.graph.Linked a (vertexOf (c' i))}) :
    cutValue k κ D c' (List.nodup_finRange n) z = cutValue k κ D c (List.nodup_finRange n) z := by
  obtain ⟨σ, hσ⟩ := exists_perm_linked h
  have hp : (List.finRange n).Perm ((List.finRange n).map σ) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_finRange n)
      ((List.nodup_finRange n).map σ.injective)).mpr fun i => ?_
    simp only [List.mem_finRange, List.mem_map, true_and, true_iff]
    exact ⟨σ.symm i, σ.apply_symm_apply i⟩
  have hl' := (List.nodup_finRange n).map σ.injective
  rw [← cutValue_perm hz (List.nodup_finRange n) hl' hp,
    cutValue_comp hz (List.nodup_finRange n) hl' σ rfl]
  exact cutValue_congr_of_linked hz hΛ _ List.mem_finRange hσ

end Jacobi

end
