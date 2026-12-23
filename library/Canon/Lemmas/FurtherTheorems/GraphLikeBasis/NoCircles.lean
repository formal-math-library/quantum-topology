/-
Graph-like vectors without circles round the holes.
-/
import Canon.WRT.LollipopTree

/-!
# Colourings without circles

If each loop has half the colour of its stick, then no circle goes round a hole, and the sum over
the circles that are kept in a graph-like vector has one term.

## Main results

* `FurtherTheorems.GraphLikeBasis.halfStickColouring_eq_self`: such loops keep their colours.
* `FurtherTheorems.GraphLikeBasis.exists_sum_iff`: the sum without circles.
-/

open Skein WRT

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE g : ℕ} {G : StripGraph F nV nE} {loop : Fin g → Fin nE} {σ : Fin nE → ℕ}
  (h : ∀ i, stickColour G loop σ i = 2 * σ (loop i))
include h

/-- A loop with half the colour of its stick keeps it. -/
theorem halfStickColouring_eq_self : halfStickColouring G loop σ = σ := by
  funext e
  unfold halfStickColouring
  split_ifs with he
  · rw [h, Nat.mul_div_cancel_left _ two_pos, he.choose_spec]
  · rfl

/-- Such loops have no circles round their holes. -/
theorem loopExponent_eq_zero : loopExponent G loop σ = fun _ => 0 :=
  funext fun i => by rw [loopExponent, h, Nat.mul_div_cancel_left _ two_pos, Nat.sub_self]

/-- **The sum without circles.**  The sum of a graph-like vector over the diagrams on the edges and
the circles that are kept is one over the diagrams. -/
theorem exists_sum_iff {M : Type*} [AddCommGroup M] [Module ℂ M]
    (flat : ∀ σ' : Fin nE → ℕ, (∀ e, TemperleyLiebB.Diagram (σ' e) (σ' e)) →
      ∀ n : Fin g → ℕ, Finset (Σ i, Fin (n i)) → M → Prop) (a b δ : ℂ) (v : M) :
    (∃ w : (∀ e, TemperleyLiebB.Diagram (halfStickColouring G loop σ e)
          (halfStickColouring G loop σ e)) → Finset (Σ i, Fin (loopExponent G loop σ i)) → M,
        (∀ D s, flat (halfStickColouring G loop σ) D (loopExponent G loop σ) s (w D s)) ∧
        v = a • ∑ D, ∑ s, (b ^ (∑ i, loopExponent G loop σ i) * 2 ^ sᶜ.card *
          ∏ e, (TemperleyLiebB.TL.basis ℂ δ (halfStickColouring G loop σ e)).repr
            (TemperleyLiebB.jonesWenzl ℂ δ (halfStickColouring G loop σ e)) (D e)) • w D s) ↔
      ∃ w : (∀ e, TemperleyLiebB.Diagram (σ e) (σ e)) → M,
        (∀ D, flat σ D (fun _ => 0) ∅ (w D)) ∧
        v = a • ∑ D, (∏ e, (TemperleyLiebB.TL.basis ℂ δ (σ e)).repr
          (TemperleyLiebB.jonesWenzl ℂ δ (σ e)) (D e)) • w D := by
  rw [halfStickColouring_eq_self h, loopExponent_eq_zero h]
  have he : IsEmpty (Σ i : Fin g, Fin ((fun _ => 0 : Fin g → ℕ) i)) := ⟨fun q => q.2.elim0⟩
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨fun D => w D ∅, fun D => hw D ∅, ?_⟩
    simp only [Fintype.sum_subsingleton _ (∅ : Finset (Σ i, Fin ((fun _ => 0 : Fin g → ℕ) i)))]
    simp
  · rintro ⟨w, hw, rfl⟩
    refine ⟨fun D _ => w D, fun D s => Finset.eq_empty_of_isEmpty s ▸ hw D, ?_⟩
    simp only [Fintype.sum_subsingleton _ (∅ : Finset (Σ i, Fin ((fun _ => 0 : Fin g → ℕ) i)))]
    simp

end FurtherTheorems.GraphLikeBasis
