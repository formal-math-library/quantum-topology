/-
Whether a twisted tilde complex vanishes depends only on the link with numbered components.
-/
import Canon.Lemmas.FloerLinks.Detection.Twist.Stabilization
import Canon.Lemmas.Grid.LabelledCromwell
import Canon.Lemmas.Grid.MoveInvariantGlue

/-!
# Invariance of vanishing of twisted tilde grid homology

Two grid diagrams of one link with numbered components have, for every system of pairings, exact
twisted tilde complexes at the same time.

## Main results

* `FloerLinks.Detection.twistedTildeVanishes_iff_of_presentsAt`.
-/

open scoped Manifold
open Grid Grid.Diagram

namespace FloerLinks.Detection

variable {k : Type*} [Field k] {l : ℕ}

/-- Agreement of vanishing for all pairings is invariant under the grid moves. -/
theorem isMoveInvariant_twistedTildeVanishes :
    IsMoveInvariant (l := l) ℤ (fun G G' _ _ e e' _ _ =>
      ∀ τ : Fin l → k, TwistedTildeVanishes G e τ ↔ TwistedTildeVanishes G' e' τ) where
  symm h τ := (h τ).symm
  trans h h' _ _ τ := (h τ).trans (h' τ)
  of_isSignFunction _ _ _ _ _ _ _ _ _ := Iff.rfl
  of_comp_eq _ _ _ _ _ _ _ _ _ := Iff.rfl
  of_transpose e e' eT eT' heT heT' _ _ _ _ _ _ _ _ _ _ h τ :=
    ((twistedTildeVanishes_transpose e eT heT τ).trans (h _)).trans
      (twistedTildeVanishes_transpose e' eT' heT' τ).symm
  of_finCycle a b hO hX _ e e' hee' _ _ _ _ _ τ :=
    twistedTildeVanishes_finCycle a b hO hX e e' hee' τ
  of_swap hij harc hO hX _ e e' hee' _ _ _ _ _ τ :=
    twistedTildeVanishes_swap hij harc hO hX e e' hee' τ
  of_stabilizationX hr hc hO hX hOp hXp _ e e' hee' _ _ _ _ _ τ :=
    (twistedTildeVanishes_stabilizationX (StabX.of_exists_column hr hc hO hX hOp hXp)
      e e' hee' τ).symm

/-- **Invariance of vanishing of twisted tilde grid homology.** -/
theorem twistedTildeVanishes_iff_of_presentsAt {n n' : ℕ}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l)
    (G : Grid.Diagram n) (G' : Grid.Diagram n') (start : Fin l → Fin n) (start' : Fin l → Fin n')
    (hG : G.PresentsAt start K) (hG' : G'.PresentsAt start' K)
    (e : G.Component ≃ Fin l) (he : ∀ i, e (G.comp (start i)) = i)
    (e' : G'.Component ≃ Fin l) (he' : ∀ i, e' (G'.comp (start' i)) = i) (τ : Fin l → k) :
    TwistedTildeVanishes G e τ ↔ TwistedTildeVanishes G' e' τ := by
  have h := lMoveEquiv_of_presentsAt K G G' start start' hG hG'
    (fun c => e (G.comp c)) (fun c => e' (G'.comp c))
    (fun c => by rw [G.comp_next]) he (fun c => by rw [G'.comp_next]) he'
  obtain ⟨S⟩ := nonempty_signAssignment n
  obtain ⟨S'⟩ := nonempty_signAssignment n'
  exact (isMoveInvariant_twistedTildeVanishes (k := k)).of_lMoveEquiv h e (fun _ => rfl) e'
    (fun _ => rfl) start he start' he' (S.isSignFunction ℤ) (S'.isSignFunction ℤ) τ

end FloerLinks.Detection
