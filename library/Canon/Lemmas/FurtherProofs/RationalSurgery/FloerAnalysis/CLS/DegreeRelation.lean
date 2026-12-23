/-
The jumps of a domain weighted by the degrees of a map to the circle.
-/
import Canon.Lemmas.FloerAnalysis.CLS.SurfaceWindings
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.CircleLabel

/-!
# The degree relation of a domain

On a closed surface let an integer function be constant near the points off several families of
closed curves, two families meeting in finitely many points, and have one jump along each curve.
The curves taken as many times as the jumps are the boundary of a chain, so a map to the circle
turns in total zero times along them: the jumps weighted by the degrees of the map sum to zero.

## Main results

* `FloerAnalysis.sum_jump_mul_degree_eq_zero`: the relation.
-/

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open Set Filter Topology _root_.HeegaardFloer HeegaardFloer.CurveFamily Surgery
open scoped Manifold Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {m d : ℕ} {c : Fin m → Fin d → Circle → S}

/-- **The degree relation**: jumps weighted by the degrees of a map to the circle sum to zero. -/
theorem sum_jump_mul_degree_eq_zero (hc : ∀ i, IsCurveFamily (c i))
    (hfin : ∀ i j, i ≠ j → ∀ k l, (range (c i k) ∩ range (c j l)).Finite) {f : S → ℤ}
    (hf : ∀ p ∉ ⋃ i, ⋃ k, range (c i k), ∀ᶠ z in 𝓝 p, f z = f p) {A : Fin m → Fin d → ℤ}
    (hA : ∀ i k θ, c i k (Circle.exp θ) ∉ ⋃ j ∈ {j | j ≠ i}, ⋃ l, range (c j l) →
      HasJump f (c i k) θ (A i k))
    (u : C(S, Circle)) {H : Fin m → Fin d → ℝ → ℝ} (hH : ∀ i k, IsCircleLift u (c i k) (H i k))
    {n : Fin m → Fin d → ℤ} (hn : ∀ i k θ, H i k (θ + 2 * π) = H i k θ + n i k * (2 * π)) :
    ∑ i, ∑ k, A i k * n i k = 0 := by
  have hg : IsArrangement fun p : Fin m × Fin d => c p.1 p.2 := by
    refine ⟨fun p => (hc p.1).injective p.2, fun p => (hc p.1).contMDiff p.2,
      fun p => (hc p.1).velocity_ne_zero p.2, ?_⟩
    rintro ⟨i, k⟩ ⟨j, l⟩ hne
    by_cases hij : i = j
    · subst hij
      exact finite_empty.subset
        ((hc i).disjoint fun h => hne (Prod.ext rfl h)).inter_eq.subset
    · exact hfin i j hij k l
  have hcount : ∀ (θ : ℝ) (N : ℤ), crossCount θ 0 (2 * π * N) = N := by
    intro θ N
    rw [crossCount, show (2 * π * N - θ) / (2 * π) = (0 - θ) / (2 * π) + N by
      field_simp; ring, Int.floor_add_intCast]
    ring
  have hunion : (⋃ p : Fin m × Fin d, range (c p.1 p.2)) = ⋃ i, ⋃ k, range (c i k) :=
    iUnion_prod' fun p : Fin m × Fin d => range (c p.1 p.2)
  have h := hg.sum_curvePath_eq_zero (isPathInvariant_angleChange u) (f := f)
    (fun p hp => hf p (hunion ▸ hp)) isClosed_closure.isCompact (s := fun _ => 0)
    (t := fun p => 2 * π * A p.1 p.2) fun p θ hp _ _ => by
      rw [hcount]
      refine hA p.1 p.2 θ fun hm => ?_
      obtain ⟨j, hj, hl⟩ := mem_iUnion₂.1 hm
      obtain ⟨l, hl⟩ := mem_iUnion.1 hl
      exact hp (j, l) (fun e => hj (congrArg Prod.fst e)) hl
  have hone : ∀ p : Fin m × Fin d,
      angleChange u (curvePath (c p.1 p.2) (hg.continuous p) 0 (2 * π * A p.1 p.2)) =
        ((A p.1 p.2 * n p.1 p.2 : ℤ) : ℝ) * (2 * π) := fun p => by
    rw [(isPathInvariant_angleChange u).curvePath_two_pi_mul (hg.continuous p),
      angleChange_curvePath u (hg.continuous p) Real.two_pi_pos.le
        (hH p.1 p.2).1.continuousOn fun s _ => by
          rw [← (hH p.1 p.2).2 s, Circle.coe_exp]]
    have := hn p.1 p.2 0
    rw [zero_add] at this
    rw [this, zsmul_eq_mul]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun p _ => hone p, ← Finset.sum_mul, ← Int.cast_sum,
    mul_eq_zero, or_iff_left Real.two_pi_pos.ne', Int.cast_eq_zero, Fintype.sum_prod_type] at h
  exact h

end FurtherProofs.RationalSurgery.FloerAnalysis

end
