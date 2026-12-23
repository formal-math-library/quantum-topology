/-
Two-chains between the states of a grid diagram: two versions.
-/
import Canon.Lemmas.Grid.ConnectedSum.Product
import Canon.Published2.Grid.Domain
import Canon.Published3.Grid.Multiplicity
import Canon.Published3.Grid.StateDomain

/-!
# Domains between grid states

The official domains between two grid states are the two-chains whose boundary has the right
corners.  A proof works with the two-chains that differ from the count of the points to the lower
left by a combination of whole rows and columns.

## Main results

* `Published3.Links.StateDomain.joinsStates_iff`: the two notions agree.
* `Published3.Links.StateDomain.vertexSum_eq`: the sum around the points of a state is four times
  the point measure.
* `Published3.Links.StateDomain.markExponent_eq`: the exponents at the `O`s are their
  multiplicities.
-/

namespace Published3.Links.StateDomain

open _root_.Grid (JoinsStates prevLine swCount val_prevLine)

variable {n : ℕ}

/-- A function of the circles that does not change from one circle to the next is constant. -/
private theorem eq_of_prevLine {f : Fin n → ℤ} (hf : ∀ i, f (prevLine i) = f i) (i j : Fin n) :
    f i = f j := by
  have key (m : ℕ) (hm : m < n) : f ⟨m, hm⟩ = f ⟨0, by omega⟩ := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← hf, ← ih (by omega)]
      exact congrArg f (Fin.ext (by simp [val_prevLine]))
  exact (key i i.isLt).trans (key j j.isLt).symm

/-- A two-chain joins the grid state `x` to the grid state `y` exactly when it is an official domain
from `x` to `y`. -/
theorem joinsStates_iff (x y : Equiv.Perm (Fin n)) (D : Fin n × Fin n → ℤ) :
    JoinsStates x y D ↔ Published3.Grid.IsDomain x y D := by
  refine ⟨fun h i j => ?_, fun h => ?_⟩
  · have := h.jump i j
    simp only [Published3.Grid.horizontalBoundary]
    simp only [prevLine] at this
    linarith
  · let E (c r : Fin n) : ℤ := D (c, r) - (swCount x c r - swCount y c r)
    have hE (c r : Fin n) : E c r - E (prevLine c) r = E c (prevLine r) -
        E (prevLine c) (prevLine r) := by
      have h1 := h c r
      have h2 := (JoinsStates.swCount_sub x y).jump c r
      simp only [Published3.Grid.horizontalBoundary] at h1
      simp only [E, prevLine] at h2 ⊢
      linarith
    have hconst (c₀ c r : Fin n) : E c r = E c c₀ + (E c₀ r - E c₀ c₀) := by
      have h1 (c : Fin n) : E c r - E (prevLine c) r = E c c₀ - E (prevLine c) c₀ :=
        eq_of_prevLine (f := fun r => E c r - E (prevLine c) r) (fun r => (hE c r).symm) r c₀
      have h2 : E c r - E c c₀ = E c₀ r - E c₀ c₀ :=
        eq_of_prevLine (f := fun c => E c r - E c c₀) (fun c => by linarith [h1 c]) c c₀
      linarith
    rcases n.eq_zero_or_pos with rfl | hn
    · exact ⟨0, 0, fun c => c.elim0⟩
    · exact ⟨fun c => E c ⟨0, hn⟩, fun r => E ⟨0, hn⟩ r - E ⟨0, hn⟩ ⟨0, hn⟩, fun c r => by
        linarith [hconst ⟨0, hn⟩ c r]⟩

/-- The sum of the values of a two-chain around the points of a grid state is four times the
official point measure. -/
theorem vertexSum_eq [NeZero n] (x : Equiv.Perm (Fin n)) (D : Fin n × Fin n → ℤ) :
    (_root_.Grid.vertexSum D x : ℚ) = 4 * Published2.GridDomain.pointMeasure D x := by
  rw [_root_.Grid.vertexSum, Published2.GridDomain.pointMeasure, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [_root_.Grid.aroundSum, prevLine, finRotate_symm_apply,
    Published2.GridDomain.localMultiplicity]
  push_cast
  ring

/-- The exponents of a two-chain at the `O`s of a grid diagram are the official multiplicities of
the `O`s, where a negative multiplicity counts as zero. -/
theorem markExponent_eq (G : Grid.Diagram n) (D : Fin n × Fin n → ℤ) (i : Fin n) :
    G.markExponent D i = (Published3.Grid.oMultiplicity G D i).toNat :=
  rfl

end Published3.Links.StateDomain
