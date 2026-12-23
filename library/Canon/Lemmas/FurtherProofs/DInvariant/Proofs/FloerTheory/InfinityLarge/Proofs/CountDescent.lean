import Canon.Lemmas.Bordism.Cospan
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Manifold3.RationalHomologySphere
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Data.Int.Star
import Mathlib.Tactic.Have

/-!
# Positive surgeries from large ones

Let a count of closed oriented 3-manifolds be a multiple of the order of the first homology and
let the surgeries with large coefficient `a` on a knot have at least `a - C` times the count of
the manifold `Y`, and `a` times as many classes.  Then they have at least `a` times the count, and
the inequality of surgery triangles carries this bound down to every positive coefficient.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityLarge.exists_mul_count_le`: the exact bound for
  large coefficients.
* `FurtherProofs.DInvariant.FloerTheory.InfinityLarge.mul_count_le`: the bound for every positive
  coefficient. -/

open scoped Manifold ContDiff

open Set Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.InfinityLarge

variable (n : BordismB.ClosedOrientedManifold 3 → ℤ) (Y : BordismB.ClosedOrientedManifold 3)
  {K : Knot.Link (𝓡 3) Y.carrier 1} {T : Knot.Tube K}

/-- **Large surgeries have at least as many times the count as the coefficient**, when it is
equally large in each class. -/
theorem exists_mul_count_le (hY : IsRationalHomologySphere (𝓡 3) Y.carrier)
    (hC : ∃ C : ℕ, ∀ a : ℕ, C ≤ a → ∀ N : BordismB.ClosedOrientedManifold 3,
      IsOrientedDehnSurgery Y.orientation T (fun _ => (a : ℤ)) (fun _ => 1) N.orientation →
      IsRationalHomologySphere (𝓡 3) N.carrier → ((a : ℤ) - C) * n Y ≤ n N)
    (hequal : ∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
      ∃ r : ℕ, n M = firstHomologyOrder M.carrier * r) :
    ∃ B : ℕ, ∀ a : ℕ, B ≤ a → ∀ N : BordismB.ClosedOrientedManifold 3,
      IsOrientedDehnSurgery Y.orientation T (fun _ => (a : ℤ)) (fun _ => 1) N.orientation →
      IsRationalHomologySphere (𝓡 3) N.carrier →
      firstHomologyOrder N.carrier = a * firstHomologyOrder Y.carrier →
      (a : ℤ) * n Y ≤ n N := by
  obtain ⟨C, hC⟩ := hC
  obtain ⟨s, hs⟩ := hequal Y hY
  have hY0 : (0 : ℤ) < firstHomologyOrder Y.carrier := by
    have := hY.2.2.2.2.2
    exact_mod_cast (Nat.card_pos : 0 < firstHomologyOrder Y.carrier)
  refine ⟨C + C * s + 1, fun a ha N hN hNq hord => ?_⟩
  obtain ⟨r, hr⟩ := hequal N hNq
  have h := hC a (by omega) N hN hNq
  rw [hr, hord, hs] at h ⊢
  push_cast at h ⊢
  rcases le_or_gt s r with hsr | hsr
  · have : (s : ℤ) ≤ r := by exact_mod_cast hsr
    nlinarith
  · exfalso
    have h₁ : (r : ℤ) + 1 ≤ s := by exact_mod_cast hsr
    have h₂ : ((C : ℤ) + C * s + 1) ≤ a := by exact_mod_cast ha
    have h₃ : ((a : ℤ) - C) * s ≤ a * r := le_of_mul_le_mul_left
      (by linarith [h] : (firstHomologyOrder Y.carrier : ℤ) * (((a : ℤ) - C) * s) ≤
        firstHomologyOrder Y.carrier * (a * r)) hY0
    nlinarith

/-- **Positive surgeries have at least as many times the count as the coefficient**: the bound of
the large ones comes down along the surgery triangles. -/
theorem mul_count_le (hY : IsRationalHomologySphere (𝓡 3) Y.carrier)
    (ho : T.PreservesOrientation Y.orientation)
    (hC : ∃ C : ℕ, ∀ a : ℕ, C ≤ a → ∀ N : BordismB.ClosedOrientedManifold 3,
      IsOrientedDehnSurgery Y.orientation T (fun _ => (a : ℤ)) (fun _ => 1) N.orientation →
      IsRationalHomologySphere (𝓡 3) N.carrier → ((a : ℤ) - C) * n Y ≤ n N)
    (hequal : ∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
      ∃ r : ℕ, n M = firstHomologyOrder M.carrier * r)
    (hord : ∀ a : ℕ, 0 < a → ∀ N : BordismB.ClosedOrientedManifold 3,
      IsOrientedDehnSurgery Y.orientation T (fun _ => (a : ℤ)) (fun _ => 1) N.orientation →
      IsRationalHomologySphere (𝓡 3) N.carrier ∧
        firstHomologyOrder N.carrier = a * firstHomologyOrder Y.carrier)
    (htri : ∀ (a : ℤ) (N N' : BordismB.ClosedOrientedManifold 3),
      IsRationalHomologySphere (𝓡 3) N.carrier → IsRationalHomologySphere (𝓡 3) N'.carrier →
      IsOrientedDehnSurgery Y.orientation T (fun _ => a) (fun _ => 1) N.orientation →
      IsOrientedDehnSurgery Y.orientation T (fun _ => a + 1) (fun _ => 1) N'.orientation →
      n N' ≤ n Y + n N)
    {c : ℕ} (hc : 0 < c) {N : BordismB.ClosedOrientedManifold 3}
    (hN : IsOrientedDehnSurgery Y.orientation T (fun _ => (c : ℤ)) (fun _ => 1) N.orientation) :
    (c : ℤ) * n Y ≤ n N := by
  have : ConnectedSpace Y.carrier := hY.2.2.2.2.1
  obtain ⟨B, hB⟩ := exists_mul_count_le n Y hY hC hequal
  suffices key : ∀ k c : ℕ, 0 < c → B ≤ c + k → ∀ N : BordismB.ClosedOrientedManifold 3,
      IsOrientedDehnSurgery Y.orientation T (fun _ => (c : ℤ)) (fun _ => 1) N.orientation →
        (c : ℤ) * n Y ≤ n N from
    key B c hc (Nat.le_add_left B c) N hN
  intro k
  induction k with
  | zero => exact fun c hc hB' N hN => hB c hB' N hN (hord c hc N hN).1 (hord c hc N hN).2
  | succ k ih =>
    intro c hc hB' N hN
    obtain ⟨N', hN'⟩ := exists_closed_isOrientedDehnSurgery Y T ho
      (p := fun _ => ((c + 1 : ℕ) : ℤ)) (q := fun _ => 1) fun _ => isCoprime_one_right
    have hNq' := (hord (c + 1) (Nat.succ_pos c) N' hN').1
    have h := ih (c + 1) (Nat.succ_pos c) (by omega) N' hN'
    push_cast at h hN'
    linarith [htri c N N' (hord c hc N hN).1 hNq' hN hN']

end FurtherProofs.DInvariant.FloerTheory.InfinityLarge

end
