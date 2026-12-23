/-
The curvature of a symmetric connection for which a holomorphic two-form is parallel.
-/
import Canon.Lemmas.RozanskyWitten.Symmetry

/-!
# Total symmetry of the lowered curvature

Let a holomorphic two-form be parallel for a smooth symmetric connection of type `(1, 0)`.  The
(1,1)-part of the curvature of the connection, with its vector index lowered by the form, is then a
symmetric tensor in its three holomorphic slots.

## Main results

* `FurtherTheorems.HyperkahlerWeights.permTensor_thetaInChart`: the symmetry.
-/

open scoped Manifold ContDiff Topology
open Manifold RozanskyWitten

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.HyperkahlerWeights

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord m) X]
  [IsManifold 𝓘(ℂ, Coord m) ω X]
  {σ : (x : X) → TangentSpace 𝓘(ℂ, Coord m) x [⋀^Fin 2]→L[ℂ] ℂ}
  {Γ : X → Coord m →L[ℂ] Coord m →L[ℂ] Coord m}

omit [IsManifold 𝓘(ℂ, Coord m) ω X] in
/-- A point of a chart at `a` lies in the overlap with the chart at the point, where it is sent to
the centre. -/
theorem exists_mem_chartOverlap {a : X} {z : Coord m}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target) :
    ∃ x, z ∈ chartOverlap a x ∧ chartChange a x z = extChartAt 𝓘(ℂ, Coord m) x x :=
  ⟨(extChartAt 𝓘(ℂ, Coord m) a).symm z, mem_chartOverlap_self hz, rfl⟩

/-- The torsion of a symmetric connection is zero in every chart. -/
theorem torsionInChart_eq_zero (hsymm : ∀ x u v, Γ x u v = Γ x v u) {a : X} {z : Coord m}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target) : torsionInChart σ Γ a z = 0 := by
  obtain ⟨x, hax, hc⟩ := exists_mem_chartOverlap hz
  have e1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have e2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  have e0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  ext v
  rw [torsionInChart_eq_chartChange hax, hc, torsionInChart, christoffelInChart_self]
  simp only [sub_apply, permTensor_apply, lowerIndex_apply]
  rw [e0, e1, e2, hsymm, sub_self]
  rfl

/-- If the two-form is parallel for the connection, its covariant derivative is zero in every
chart. -/
theorem derivInChart_eq_zero (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hpar : ∀ (x : X) (w u v : Coord m),
      fderiv ℂ (twoFormInChart x σ) (extChartAt 𝓘(ℂ, Coord m) x x) w ![u, v] =
        twoFormInChart x σ (extChartAt 𝓘(ℂ, Coord m) x x) ![Γ x w u, v] +
          twoFormInChart x σ (extChartAt 𝓘(ℂ, Coord m) x x) ![u, Γ x w v]) {a : X} {z : Coord m}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target) : derivInChart σ Γ a z = 0 := by
  obtain ⟨x, hax, hc⟩ := exists_mem_chartOverlap hz
  have e1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have e2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  have e0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
  have hs : ∀ u v, twoFormInChart x σ (extChartAt 𝓘(ℂ, Coord m) x x) ![u, v] =
      -twoFormInChart x σ (extChartAt 𝓘(ℂ, Coord m) x x) ![v, u] := fun u v => by
    have h1 := (twoFormInChart x σ (extChartAt 𝓘(ℂ, Coord m) x x)).toAlternatingMap.map_swap
      ![v, u] (show (0 : Fin 2) ≠ 1 by decide)
    refine Eq.trans (congrArg _ ?_) h1
    funext i
    fin_cases i <;> simp
  ext v
  rw [derivInChart_eq_chartChange hσ hax, hc, derivInChart, christoffelInChart_self]
  simp only [add_apply, sub_apply, permTensor_apply, lowerIndex_apply, derivTensor_apply, hpar]
  rw [e0, e1, e2, hs (Γ x _ _) _]
  simp

/-- **The lowered curvature of a symmetric connection for which the two-form is parallel is
totally symmetric.** -/
theorem permTensor_thetaInChart (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) (hsymm : ∀ x u v, Γ x u v = Γ x v u)
    (hpar : ∀ (x : X) (w u v : Coord m),
      fderiv ℂ (twoFormInChart x σ) (extChartAt 𝓘(ℂ, Coord m) x x) w ![u, v] =
        twoFormInChart x σ (extChartAt 𝓘(ℂ, Coord m) x x) ![Γ x w u, v] +
          twoFormInChart x σ (extChartAt 𝓘(ℂ, Coord m) x x) ![u, Γ x w v]) (x : X) (u : Coord m)
    (p : Equiv.Perm (Fin 3)) :
    permTensor p (thetaInChart σ Γ x (extChartAt 𝓘(ℂ, Coord m) x x) u) =
      thetaInChart σ Γ x (extChartAt 𝓘(ℂ, Coord m) x x) u := by
  have hn := (isOpen_extChartAt_target (I := 𝓘(ℂ, Coord m)) x).mem_nhds (mem_extChartAt_target x)
  set θ := thetaInChart σ Γ x (extChartAt 𝓘(ℂ, Coord m) x x) u
  let L : Coord m → CovariantTensor (Coord m) 3 := fun y =>
    lowerIndex (twoFormInChart x σ y) (christoffelInChart Γ x y)
  have key : ∀ (q : Equiv.Perm (Fin 3)) (f : Coord m → CovariantTensor (Coord m) 3),
      DifferentiableAt ℂ f (extChartAt 𝓘(ℂ, Coord m) x x) →
      (∀ y ∈ (extChartAt 𝓘(ℂ, Coord m) x).target, permTensor q (L y) - L y = f y) →
      permTensor q θ = θ := fun q f hf h => by
    rw [← sub_eq_zero, ← dbarAt_perm_sub hσ hΓ _ (mem_extChartAt_target x),
      Filter.EventuallyEq.dbarAt_eq (Filter.eventually_of_mem hn h), dbarAt_eq_zero hf]
    rfl
  have h12 := key (Equiv.swap 1 2) (fun _ => 0) (differentiableAt_const _) fun y hy =>
    torsionInChart_eq_zero hsymm hy
  have h02 := key (Equiv.swap 0 2) (fun y => -derivTensor (fderiv ℂ (twoFormInChart x σ) y))
    ((contDiffAt_derivTensor hσ (mem_extChartAt_target x)).neg.differentiableAt (by simp))
    fun y hy => eq_neg_of_add_eq_zero_right (derivInChart_eq_zero hσ hpar hy)
  have cases : ∀ p : Equiv.Perm (Fin 3), p = Equiv.swap 1 2 * Equiv.swap 1 2 ∨
      p = Equiv.swap 1 2 ∨ p = Equiv.swap 0 2 ∨ p = Equiv.swap 1 2 * Equiv.swap 0 2 ∨
      p = Equiv.swap 0 2 * Equiv.swap 1 2 ∨
      p = Equiv.swap 1 2 * Equiv.swap 0 2 * Equiv.swap 1 2 := by decide
  have mul : ∀ {q r : Equiv.Perm (Fin 3)}, permTensor q θ = θ → permTensor r θ = θ →
      permTensor (q * r) θ = θ := fun {q r} hq hr =>
    (permTensor_mul q r θ).trans ((congrArg (permTensor q) hr).trans hq)
  rcases cases p with h | h | h | h | h | h <;> rw [h]
  exacts [mul h12 h12, h12, h02, mul h12 h02, mul h02 h12, mul (mul h12 h02) h12]

end FurtherTheorems.HyperkahlerWeights

end
