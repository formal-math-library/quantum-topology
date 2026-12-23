import Canon.Lemmas.Links3.Proofs.Knot.LinkingNumber
import Canon.Other.Proofs.Lemmas.Knot.Linking.Loop

/-!
# The linking number of continuous loops

The number `Canon.loopLinking` of two disjoint continuous loops, defined by running means, is the
linking number `Knot.lk` of the loops themselves where these are continuously differentiable, and
in general that of all continuously differentiable loops close enough to them.

## Main results

* `Published3.Links.loopLinking_eq_lk`: agreement on continuously differentiable loops.
* `Published3.Links.exists_loopLinking_eq_lk_of_near`: agreement on all continuous loops, by
  approximation.
-/

noncomputable section

open Function Real Set

namespace Published3.Links

/-- On disjoint continuously differentiable loops of period one the linking number of continuous
loops is the linking number `Knot.lk` of the same loops run with period `2π`. -/
theorem loopLinking_eq_lk {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)} (h : Canon.AreDisjointLoops γ δ) :
    Canon.loopLinking γ δ = Knot.lk (fun s => γ ((2 * π)⁻¹ * s)) (fun t => δ ((2 * π)⁻¹ * t)) := by
  rw [Canon.loopLinking_eq_linkingNumber h, linkingNumber_eq_lk]

/-- Every continuous loop of period one is uniformly near to continuously differentiable loops of
period `2π`. -/
theorem exists_contDiff_near {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Continuous γ)
    (pγ : Periodic γ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ 1 A ∧ Periodic A (2 * π) ∧
      ∀ s, dist (A (2 * π * s)) (γ s) < ε := by
  obtain ⟨N, hN, hN0⟩ := ((Canon.eventually_norm_runningMean_sub_lt (Γ := fun _ => γ)
    (hγ.comp continuous_snd) (fun _ => pγ) hε).and (Filter.eventually_ne_atTop 0)).exists
  have hp : (2 * π) ≠ 0 := by positivity
  refine ⟨fun s => Canon.runningMean N γ ((2 * π)⁻¹ * s),
    (Canon.contDiff_runningMean hN0 hγ).comp (by fun_prop), fun s => ?_, fun s => ?_⟩
  · simp only [mul_add, inv_mul_cancel₀ hp]
    exact Canon.periodic_runningMean pγ _
  · simp only [inv_mul_cancel_left₀ hp, dist_eq_norm]
    exact hN 0 (left_mem_Icc.2 zero_le_one) s

/-- The linking number of two disjoint continuous loops of period one is the linking number
`Knot.lk` of any two continuously differentiable loops of period `2π` that are close enough to
them; by `Published3.Links.exists_contDiff_near` there are such loops. -/
theorem exists_loopLinking_eq_lk_of_near {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Continuous γ)
    (hδ : Continuous δ) (pγ : Periodic γ 1) (pδ : Periodic δ 1) (h : ∀ s t, γ s ≠ δ t) :
    ∃ ε > 0, ∀ A B : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ 1 A → ContDiff ℝ 1 B →
      Periodic A (2 * π) → Periodic B (2 * π) → (∀ s, dist (A (2 * π * s)) (γ s) < ε) →
        (∀ t, dist (B (2 * π * t)) (δ t) < ε) → Canon.loopLinking γ δ = Knot.lk A B := by
  obtain ⟨c, hc0, hc⟩ : ∃ c > 0, ∀ s t, c ≤ dist (γ s) (δ t) := by
    obtain ⟨c, hc0, hc⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_forall_le' (a := 0)
      (f := fun z : ℝ × ℝ => dist (γ z.1) (δ z.2)) (by fun_prop) fun z _ => dist_pos.2 (h _ _)
    refine ⟨c, hc0, fun s t => ?_⟩
    have := hc (Int.fract s, Int.fract t) ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
      Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    rwa [show γ (Int.fract s) = γ s by simpa using pγ.sub_int_mul_eq ⌊s⌋ (x := s),
      show δ (Int.fract t) = δ t by simpa using pδ.sub_int_mul_eq ⌊t⌋ (x := t)] at this
  refine ⟨c / 2, half_pos hc0, fun A B hA hB pA pB hAγ hBδ => ?_⟩
  -- the straight line from the given loops to the smooth ones
  let Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u s => (1 - u) • γ s + u • A (2 * π * s)
  let Δ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u s => (1 - u) • δ s + u • B (2 * π * s)
  have near : ∀ {x y : EuclideanSpace ℝ (Fin 3)} {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → dist y x < c / 2 →
      dist ((1 - u) • x + u • y) x < c / 2 := fun {x y u} hu hxy =>
    convex_ball x (c / 2) (Metric.mem_ball_self (half_pos hc0)) hxy (by linarith [hu.2]) hu.1
      (by ring)
  have hdis : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, Γ u s ≠ Δ u t := fun u hu s t e => by
    have h1 := near hu (hAγ s)
    have h2 := near hu (hBδ t)
    have h3 := dist_triangle_left (γ s) (δ t) (Γ u s)
    rw [← show Γ u s = (1 - u) • δ t + u • B (2 * π * t) from e] at h2
    linarith [hc s t, h1]
  have pA' : Periodic (fun s => A (2 * π * s)) 1 := fun s => by
    simp only [mul_add, mul_one]
    exact pA _
  have pB' : Periodic (fun s => B (2 * π * s)) 1 := fun s => by
    simp only [mul_add, mul_one]
    exact pB _
  have key := Canon.loopLinking_eq_of_homotopy (Γ := Γ) (Δ := Δ) (by fun_prop) (by fun_prop)
    (fun u s => by simp only [Γ, pγ s, pA' s]) (fun u s => by simp only [Δ, pδ s, pB' s]) hdis
  have h1 : Canon.AreDisjointLoops (fun s => A (2 * π * s)) (fun t => B (2 * π * t)) :=
    ⟨by fun_prop, by fun_prop, pA', pB', fun s t e => hdis 1 (right_mem_Icc.2 zero_le_one) s t
      (by simpa [Γ, Δ] using e)⟩
  simp only [Γ, Δ, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at key
  rw [lk_eq_linkingNumber h1, ← Canon.loopLinking_eq_linkingNumber h1]
  exact key

end Published3.Links
