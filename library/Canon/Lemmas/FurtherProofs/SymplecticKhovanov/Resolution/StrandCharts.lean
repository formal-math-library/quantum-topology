import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Arcs

/-!
# The coordinates near the double locus when the double point is zero

## Main results

* `SymplecticKhovanov.isCoreChart_strandChart`: they are coordinates.
* `SymplecticKhovanov.strandChart_mem_fibre`: the points of the fibres.
-/

open Function Matrix Polynomial FurtherProofs.SeidelSmith SeidelSmith
open scoped ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SymplecticKhovanov

variable {n : ℕ} {c : Fin (2 * n) → ℂ} {k : Fin (2 * n)}

/-- The projections are holomorphic. -/
theorem contDiff_strandProjection : ContDiff ℂ ω (strandProjection c k) := by
  have h := contDiff_rootProjection.comp
    (contDiff_prodMk_right (F := Slice n) (place c, (0 : ℂ), rootWeight c k))
  exact h

/-- The coordinates are holomorphic. -/
theorem contDiff_strandChart : ContDiff ℂ ω (strandChart c k) := by
  have h := contDiff_cubicChart.comp (contDiff_prodMk_right
    (F := Slice n × Matrix (Fin 2) (Fin 2) ℂ) (place c, (0 : ℂ), rootWeight c k))
  exact h

variable (hn : 1 ≤ n) (hc : Injective c) (hk : c k = 0)
include hn hc hk

/-- The projections have rank one. -/
theorem strandProjection_spec {Q : Slice n} (hQ : Q ∈ fibre n c) :
    (strandProjection c k Q).trace = 1 ∧ (strandProjection c k Q).det = 0 := by
  have h := rootProjection_spec hn hc hQ k
  rwa [hk] at h

/-- **Coordinates near the double locus.** -/
theorem isCoreChart_strandChart : IsCoreChart (fun _ => c) fun x => strandChart c k x.2 where
  contDiff := ((contDiff_strandChart.restrict_scalars ℝ).of_le le_top).comp contDiff_snd
  differentiable _ := contDiff_strandChart.differentiable (by simp)
  apply_zero _ Q := by rw [strandChart, cubicChart_zero (t := 0), linearChart_zero]
  bijective _ _ Q hQ := by
    have h := bijective_fderiv_cubicChart hn hc hQ fun l hl => hk ▸ hc.ne hl
    rwa [hk] at h

/-- **The fibres in these coordinates.**  The three points near zero are the roots of
`x ^ 3 + p x - q`. -/
theorem strandChart_mem_fibre {Q : Slice n} (hQ : Q ∈ fibre n c) {m : Matrix (Fin 2) (Fin 2) ℂ}
    {p q : ℂ} (hp : (strandProjection c k Q * m).trace =
      ((1 - strandProjection c k Q) * m).trace ^ 2 + p) (hq : m.det = -q)
    {c' : Fin (2 * (n + 1)) → ℂ} (hc' : ∏ l, (X - C (c' l)) =
      (X ^ 3 + C p * X - C q) * ∏ l ∈ Finset.univ.erase k, (X - C (c l))) :
    strandChart c k (Q, m) ∈ fibre (n + 1) c' := by
  have h := (cubicChart_mem_fibre hn hc hQ (k₀ := k) (m := m) (c' := c')
    (P := rootProjection (place c) (c k) (rootWeight c k) Q) rfl ?_).2
  · rwa [hk] at h
  · rw [hk]
    change _ = ((X - C 0) * (X ^ 2 - C (((1 - strandProjection c k Q) * m).trace ^ 2)) +
      C (strandProjection c k Q * m).trace * X + C m.det) * _
    rw [hp, hq, hc']
    simp only [C_0, C_add, C_neg]
    ring

end SymplecticKhovanov
