/-
One grid diagram without vanishing twist gives twisted non-vanishing for the link.
-/
import Canon.Lemmas.FloerLinks.Detection.SplitOfFree
import Canon.Lemmas.FloerLinks.Detection.Twist.Invariant

/-!
# Twisted non-vanishing from one diagram

The pairings of a twist follow a renumbering of the components, and vanishing depends only on the
link with numbered components.  So one grid diagram of a link on which no twist vanishes shows
that none vanishes on any diagram of the link.

## Main results

* `FloerLinks.Detection.twistedNonvanishing_of_exists_presents`
-/

open scoped Manifold
open Finset Grid Metric

namespace FloerLinks.Detection

variable {k : Type*} [Field k] {n l : ℕ} {G : Grid.Diagram n}

/-- Renumbering the components renumbers the pairings. -/
theorem TwistedTildeVanishes.renumber {e : G.Component ≃ Fin l} {τ : Fin l → k}
    (h : TwistedTildeVanishes G e τ) (e' : G.Component ≃ Fin l) :
    TwistedTildeVanishes G e' fun i => τ (e (e'.symm i)) := by
  obtain ⟨S, w, hw, hτ, hex⟩ := h
  refine ⟨S, w, hw, fun i => (?_ : _ = τ (e (e'.symm i))), hex⟩
  rw [← hτ (e (e'.symm i)), twistPairing, twistPairing]
  refine prod_congr (Finset.ext fun c => ?_) fun _ _ => rfl
  simp [Equiv.eq_symm_apply]

/-- **One diagram of a link on which no twist vanishes gives twisted non-vanishing.** -/
theorem twistedNonvanishing_of_exists_presents {k : Type} [Field k]
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : 2 ≤ l → ¬ IsSplit L → ∃ (m : ℕ) (G₁ : Grid.Diagram m), G₁.Presents L ∧
      ∀ (e : G₁.Component ≃ Fin l) (τ : Fin l → k), ¬ TwistedTildeVanishes G₁ e τ) :
    TwistedNonvanishing k L := by
  intro hl hs n G hG e τ hv
  obtain ⟨m, G₁, hG₁, hnot⟩ := h hl hs
  obtain ⟨start, L₀, hgrid, hiso⟩ := hG
  obtain ⟨start₁, L₁, hgrid₁, hiso₁⟩ := hG₁
  have hv' := hv.renumber (Equiv.ofBijective _ hgrid.1).symm
  refine hnot (Equiv.ofBijective _ hgrid₁.1).symm _
    ((twistedTildeVanishes_iff_of_presentsAt L G G₁ start start₁ ⟨L₀, hgrid, hiso⟩
      ⟨L₁, hgrid₁, hiso₁⟩ _ (fun i => ?_) _ (fun i => ?_) _).1 hv')
  · exact Equiv.ofBijective_symm_apply_apply _ hgrid.1 i
  · exact Equiv.ofBijective_symm_apply_apply _ hgrid₁.1 i

end FloerLinks.Detection
