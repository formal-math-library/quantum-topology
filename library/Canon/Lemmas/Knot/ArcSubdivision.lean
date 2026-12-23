/-
A closed smooth curve without double points is cut into short arcs, each with a family of
homeomorphisms that straightens it onto its chord.
-/
import Canon.Lemmas.Analysis.PeriodicUniform
import Canon.Lemmas.Knot.ArcStraightening
import Canon.Lemmas.Topology.PeriodicInjective
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Subdividing a closed curve into arcs that can be straightened

Let `γ` be a continuously differentiable curve of period `L > 0` in a finite dimensional inner
product space, with nowhere vanishing velocity and without double points modulo `L`.  Then the
period can be cut into `n + 1` equal parts so fine that every arc `γ '' [i h, (i + 1) h]`,
`h = L / (n + 1)`, has a family of homeomorphisms that straightens it onto its chord
(`Knot.IsArcStraightening`), within a distance `ρ` that is small with respect to the distance
`ε` at which the curve does not come back to itself; the distance `ε` can be taken below any
given positive number.

* `Knot.exists_arc_subdivision`: the subdivision and the families.
-/

namespace Knot

/-- Let `γ : ℝ → E` be continuously differentiable of period `L > 0`, with `γ' t ≠ 0` for all
`t` and `γ s = γ t` only if `s - t` is an integer multiple of `L`, and let `δ > 0`.  Then there
are `n`, `w > 0` with `L / (n + 1) ≤ w`, `ε ≤ δ` and `ρ > 0` with `2 ρ ≤ ε`, such that two points
`γ s`, `γ t` at distance less than `ε` have parameters with `|s - t - k L| < w` for some integer
`k`, and such that for every `i ≤ n` the arc `γ '' [i h, (i + 1) h]`, `h = L / (n + 1)`, has a
family of homeomorphisms that straightens it onto its chord, with the window `2 w` and the
distance `ρ`. -/
theorem exists_arc_subdivision {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {γ : ℝ → E} {L : ℝ} (hL : 0 < L) (hγ : ContDiff ℝ 1 γ)
    (hper : Function.Periodic γ L) (hd : ∀ t, deriv γ t ≠ 0)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (w ε ρ : ℝ) (e : Fin (n + 1) → E) (ℓ : Fin (n + 1) → ℝ)
      (Φ : Fin (n + 1) → unitInterval → E ≃ₜ E),
      0 < w ∧ L / (n + 1) ≤ w ∧ 0 < ρ ∧ 2 * ρ ≤ ε ∧ ε ≤ δ ∧
      (∀ s t, dist (γ s) (γ t) < ε → ∃ k : ℤ, |s - t - k * L| < w) ∧
      ∀ i : Fin (n + 1), IsArcStraightening γ ((i : ℕ) * (L / (n + 1)))
        (((i : ℕ) + 1) * (L / (n + 1))) (2 * w) ρ (e i) (ℓ i) (Φ i) := by
  -- the velocity is continuous and periodic
  have hf : Continuous (deriv γ) := hγ.continuous_deriv_one
  have hfper : Function.Periodic (deriv γ) L := fun t => by
    rw [← deriv_comp_add_const, funext hper]
  -- its bounds and its modulus of continuity
  obtain ⟨m, hm, hmle⟩ := hfper.exists_pos_forall_le_norm hL hf hd
  obtain ⟨M, hM⟩ := hfper.exists_forall_norm_le hL hf
  obtain ⟨w₀, hw₀, hosc⟩ := hfper.exists_pos_forall_abs_sub_le_imp hL hf (η := m / 20)
    (by positivity)
  -- the distance at which the curve does not come back to itself, taken below `δ`
  obtain ⟨ε₀, hε₀, hloc₀⟩ := hper.exists_pos_forall_dist_lt_imp hL hγ.continuous hinj
    (δ := w₀ / 3) (by positivity)
  obtain ⟨ε, hε, hεδ, hloc⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧
      ∀ s t, dist (γ s) (γ t) < ε → ∃ k : ℤ, |s - t - k * L| < w₀ / 3 :=
    ⟨min ε₀ δ, lt_min hε₀ hδ, min_le_right _ _,
      fun s t h => hloc₀ s t (h.trans_le (min_le_left _ _))⟩
  have hMm : 0 < M + m / 20 := by linarith [hmle 0, hM 0]
  -- the number of arcs
  have hc : 0 < min (w₀ / 3) (ε / 2 / (2 * (M + m / 20))) := lt_min (by positivity) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt (L / min (w₀ / 3) (ε / 2 / (2 * (M + m / 20))))
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hh : L / (n + 1) ≤ min (w₀ / 3) (ε / 2 / (2 * (M + m / 20))) := by
    rw [div_le_iff₀ hn1]
    have h1 := (div_lt_iff₀ hc).1 hn
    nlinarith
  have hhw : L / (n + 1) ≤ w₀ / 3 := hh.trans (min_le_left _ _)
  have hhpos : 0 < L / (n + 1) := by positivity
  -- one family for every arc
  have harc : ∀ i : Fin (n + 1), ∃ (e : E) (ℓ : ℝ) (Φ : unitInterval → E ≃ₜ E),
      IsArcStraightening γ ((i : ℕ) * (L / (n + 1))) (((i : ℕ) + 1) * (L / (n + 1)))
        (2 * (w₀ / 3)) (ε / 2) e ℓ Φ := by
    intro i
    refine exists_isArcStraightening (hγ.differentiable one_ne_zero) (m := m) (by linarith)
      (by positivity) hm (hmle _) (fun t ht => hosc _ _ ?_) ?_
    · rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    · calc (((i : ℕ) + 1) * (L / (n + 1)) - (i : ℕ) * (L / (n + 1))) *
            (‖deriv γ ((i : ℕ) * (L / (n + 1)))‖ + m / 20)
          = L / (n + 1) * (‖deriv γ ((i : ℕ) * (L / (n + 1)))‖ + m / 20) := by ring
        _ ≤ ε / 2 / (2 * (M + m / 20)) * (M + m / 20) :=
          mul_le_mul (hh.trans (min_le_right _ _)) (by linarith [hM ((i : ℕ) * (L / (n + 1)))])
            (by positivity) (by positivity)
        _ = ε / 2 / 2 := by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hMm.ne']
  choose e ℓ Φ hΦ using harc
  exact ⟨n, w₀ / 3, ε, ε / 2, e, ℓ, Φ, by positivity, hhw, by positivity, by linarith, hεδ, hloc,
    hΦ⟩

end Knot
