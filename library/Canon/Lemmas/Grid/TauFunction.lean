/-
The grid invariant τ as a function on knots.
-/
import Canon.Grid.HatTau
import Canon.Lemmas.Grid.HatTauExists
import Canon.Lemmas.Grid.LabelledCromwell
import Canon.Lemmas.Grid.PresentationExists

/-!
# The invariant `τ` as a function on knots

A diagram of a knot has an invariant `τ` (`Canon.Lemmas.Grid.HatTauExists`).  By Cromwell's
theorem two diagrams of one knot have classes in the same levels, so `τ` is a function on knots.

## Main results

* `Grid.Diagram.hasHatCycle_iff_of_presents`: diagrams of one knot have classes in the same levels.
* `Grid.exists_tauFunction`: a function on knots that every diagram computes.
-/

open scoped Manifold
open Finset MvPolynomial

namespace Grid

namespace Diagram

variable {n n' : ℕ}

/-- **Diagrams of one knot have classes in the same levels.** -/
theorem hasHatCycle_iff_of_presents {G : Diagram n} {G' : Diagram n'}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : G.Presents K) (h' : G'.Presents K) (i : Fin n) (i' : Fin n') (k : ℤ) :
    G.HasHatCycle i k ↔ G'.HasHatCycle i' k := by
  obtain ⟨start, hs⟩ := presents_iff_exists_presentsAt.1 h
  obtain ⟨start', hs'⟩ := presents_iff_exists_presentsAt.1 h'
  have hm := lMoveEquiv_of_presentsAt K G G' start start' hs hs' (fun _ => 0) (fun _ => 0)
    (fun _ => rfl) (fun a => Subsingleton.elim _ a) (fun _ => rfl) fun a => Subsingleton.elim _ a
  exact (hat_iff_of_lMoveEquiv hm h.comp_eq h'.comp_eq i i').1 k

end Diagram

/-- **The invariant `τ` is a function on knots**: one integer for every knot, computed by all of
its grid diagrams, and there is a diagram. -/
theorem exists_tauFunction :
    ∃ τ : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → ℤ,
      ∀ K, (∀ (n : ℕ) (G : Diagram n), G.Presents K → G.IsHatTau (τ K)) ∧
        ∃ (n : ℕ) (G : Diagram n), G.Presents K := by
  suffices h : ∀ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      ∃ t : ℤ, (∀ (n : ℕ) (G : Diagram n), G.Presents K → G.IsHatTau t) ∧
        ∃ (n : ℕ) (G : Diagram n), G.Presents K from ⟨_, fun K => Classical.choose_spec (h K)⟩
  intro K
  obtain ⟨n, G, -, hG⟩ := Diagram.exists_presents_of_smooth le_rfl K
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  obtain ⟨t, ht⟩ := G.exists_isHatTau hG.comp_eq
  refine ⟨t, fun n' G' hG' => ?_, _, G, hG⟩
  obtain ⟨m', rfl⟩ := hG'.exists_add_two
  rw [Diagram.isHatTau_iff_hasHatCycle] at ht ⊢
  rwa [Diagram.hasHatCycle_iff_of_presents hG' hG 0 0,
    Diagram.hasHatCycle_iff_of_presents hG' hG 0 0]

end Grid
