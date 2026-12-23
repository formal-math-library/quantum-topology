/-
The label of a generator and the sum of the cut lifts at it.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.PolygonLabel
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.SurgeryLabel

/-!
# Labels and cut lifts

The sum of the cut lifts at a generator is a whole number of turns, the number that the triangle
identity compares.  Modulo `N` it is the label.

## Main results

* `FloerAnalysis.Surgery.exists_pointSum_eq_surgeryLabel`.
-/

open Set Function HeegaardFloer
open scoped Manifold Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open FurtherProofs.RationalSurgery

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S] {d : ℕ}
  {a c : Fin d → Circle → S} {f : C(S, Circle)} {H : Fin d → ℝ → ℝ} {n : Fin d → ℤ} {N : ℕ}

/-- At a generator the sum of the cut lifts is a whole number of turns whose residue modulo `N`
is the label. -/
theorem exists_pointSum_eq_surgeryLabel (hc : CurveFamily.IsCurveFamily c)
    (hfa : ∀ i u, f (a i u) = 1) (hH : ∀ j, IsCircleLift f (c j) (H j))
    (hn : ∀ j θ, H j (θ + 2 * π) = H j θ + n j * (2 * π)) (hN : ∀ j, (n j : ZMod N) = 0)
    (θ₀ : Fin d → ℝ) {x : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ c)) :
    ∃ k : ℤ, pointSum c (fun j => cutLift (H j) (n j) (θ₀ j)) x = k * (2 * π) ∧
      surgeryLabel N c H x = k := by
  obtain ⟨θ, rfl⟩ : ∃ θ : Fin d → ℝ,
      SymmetricProductSpace.mk (fun j => c j (Circle.exp (θ j))) = x :=
    ⟨fun j => Complex.arg (torusParam c x j),
      by simp only [Circle.exp_arg]; exact mk_torusParam hx.2⟩
  obtain ⟨e, he⟩ := mk_mem_torus_iff.1 hx.1
  choose s hs using he
  choose k hk using fun j =>
    (hH j).exists_eq_int_mul (θ := θ j) (by rw [← hs j]; exact hfa (e j) (s j))
  refine ⟨∑ j, (k j - n j * ⌊(θ j - θ₀ j) / (2 * π)⌋), ?_, ?_⟩
  · rw [pointSum_eq hc.injective hc.disjoint (fun j => periodic_cutLift (hn j) (θ₀ j)) rfl]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [cutLift, hk j]; ring
  · rw [surgeryLabel_eq_sum hc hn hN hk]
    push_cast
    simp only [hN, zero_mul, sub_zero]

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
