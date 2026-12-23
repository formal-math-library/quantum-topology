/-
Lemmas only: pieces of a sampled chain.
-/
import Canon.Lemmas.FloerLinks.Detection.Tongue.Sampled

/-!
# Pieces

A piece of a chain of squares is a class under sharing an edge off the curve at which there are
just these two squares.  Tongues can cover all vertices only after owners are chosen so that every
piece owns evenly many.

## Main definitions

* `FloerLinks.Detection.IsPieceStep`
-/

open Grid.Cubical Relation

namespace FloerLinks.Detection

variable {ι : Type*} (S : Finset Vertex) (next : Equiv.Perm Vertex) (sq : ι → Square)
  (τ : ι → ℤˣ)

/-- Two squares are the only ones at an edge off the curve. -/
def IsPieceStep (t t' : ι) : Prop :=
  ∃ u v, curveChain S next u v = 0 ∧ edgeSign sq τ t u v ≠ 0 ∧ edgeSign sq τ t' u v ≠ 0 ∧
    ∀ r, edgeSign sq τ r u v ≠ 0 → r = t ∨ r = t'

/-- Piece steps go both ways. -/
theorem IsPieceStep.symm {t t' : ι} (h : IsPieceStep S next sq τ t t') :
    IsPieceStep S next sq τ t' t := by
  obtain ⟨u, v, hc, ht, ht', hr⟩ := h
  exact ⟨u, v, hc, ht', ht, fun r hr' => (hr r hr').symm⟩

/-- The squares in the piece of a square are reached both ways. -/
theorem reflTransGen_isPieceStep_symm {t t' : ι}
    (h : ReflTransGen (IsPieceStep S next sq τ) t t') :
    ReflTransGen (IsPieceStep S next sq τ) t' t :=
  ReflTransGen.mono (fun _ _ h => h.symm) _ _ h.swap

end FloerLinks.Detection
