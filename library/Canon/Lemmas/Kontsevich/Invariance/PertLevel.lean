/-
Almost every perturbation of a family of knots has no critical point of the height on the level
of a flat critical point.
-/
import Canon.Lemmas.Kontsevich.Invariance.PertHeight

/-!
# No critical point on the level of a flat critical point

A critical point of the height of a knot is *flat* when the second derivative of the height
vanishes there.  In a family of knots perturbed by a polynomial field, damped in the time, a
flat critical point and a critical point at one height, at two different points of the circle,
are the zeros of the system `Reidemeister.Smooth.flatCritLevelCritSys` of four linear equations
on the jets of the perturbed plane curves at two points.  The system is onto and has more
equations than the three unknowns (the time and the two parameters), so that almost every
perturbation has no such pair of points at a time strictly between `0` and `1`
(`Kontsevich.Invariance.ae_pertHeight_level`).
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Reidemeister.Smooth

noncomputable section

namespace Kontsevich

namespace Invariance

variable {F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- **Almost every perturbation has no critical point on the level of a flat one.**  For a
jointly smooth family `F` of knots and almost every coefficient vector `p` of the polynomial
field, at every time strictly between `0` and `1` a critical point of the perturbed height on
the level of a flat critical point differs from it by a multiple of the period: it is the same
point of the circle. -/
theorem ae_pertHeight_level (hF : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 0 q.2) {S D : ℕ}
    (hS : 42 < S) (hD : 23 ≤ D)
    (μ : Measure (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ s s', deriv (pertHeight S D p F u) s = 0 →
      iteratedDeriv 2 (pertHeight S D p F u) s = 0 → deriv (pertHeight S D p F u) s' = 0 →
      pertHeight S D p F u s' = pertHeight S D p F u s → ∃ k : ℤ, s' - s = k * (2 * Real.pi) := by
  have hS2 : 2 * ((2 : ℕ).choose 2 + 2) < S := by norm_num [Nat.choose]; omega
  have hD2 : 4 * 2 ≤ D + 1 := by omega
  have hθ : ∀ _ : Fin 1, ContDiff ℝ ∞ fun q : ℝ × ℝ => timeCut q.1 := fun _ =>
    contDiff_timeCut.comp contDiff_fst
  filter_upwards [ae_ne_zero_linSystem (θ := fun u (_ : Fin 1) (_ : ℝ) => timeCut u)
    (F := fun u i t => F u i t) (c := fun u i t => vert (F u i t 2)) hS2 hD2 hθ
    (contDiff_knotFamily hF) (contDiff_vert_knotFamily hF) (by simp) flatCritLevelCritSys
    surjective_flatCritLevelCritSys μ] with p hp u hu s s' h1 h2 h1' heq
  by_contra hne
  have hgood : GoodPts (fun u (_ : Fin 1) (_ : ℝ) => timeCut u) (fun u i t => F u i t)
      (fun _ : Fin 2 => (0 : Fin 1)) (u, ![s, s']) := by
    refine goodPts_of_mem_Ioo F hu _ _ fun l l' hll => ?_
    rintro ⟨n, hn⟩
    fin_cases l <;> fin_cases l'
    · exact hll rfl
    · refine hne ⟨-n, ?_⟩
      have hn' : s - s' = n * (2 * Real.pi) := by simpa using hn
      push_cast
      linarith
    · refine hne ⟨n, ?_⟩
      simpa using hn
    · exact hll rfl
  refine hp (fun _ => 0) (u, ![s, s']) ⟨hgood, mem_univ _⟩ ?_
  have e0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have e1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have e2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have hsys : flatCritLevelCritSys (jets (pertCurve S D (fun u (_ : Fin 1) (_ : ℝ) => timeCut u)
      (fun u i t => F u i t) (fun u i t => vert (F u i t 2)) p) (fun _ : Fin 2 => (0 : Fin 1))
      (u, ![s, s'])) =
      (hgtL (jets (pertCurve S D (fun u (_ : Fin 1) (_ : ℝ) => timeCut u)
        (fun u i t => F u i t) (fun u i t => vert (F u i t 2)) p) (fun _ : Fin 2 => (0 : Fin 1))
        (u, ![s, s']) 0 1),
      hgtL (jets (pertCurve S D (fun u (_ : Fin 1) (_ : ℝ) => timeCut u)
        (fun u i t => F u i t) (fun u i t => vert (F u i t 2)) p) (fun _ : Fin 2 => (0 : Fin 1))
        (u, ![s, s']) 0 2),
      hgtL (jets (pertCurve S D (fun u (_ : Fin 1) (_ : ℝ) => timeCut u)
        (fun u i t => F u i t) (fun u i t => vert (F u i t 2)) p) (fun _ : Fin 2 => (0 : Fin 1))
        (u, ![s, s']) 1 1),
      hgtL (jets (pertCurve S D (fun u (_ : Fin 1) (_ : ℝ) => timeCut u)
        (fun u i t => F u i t) (fun u i t => vert (F u i t 2)) p) (fun _ : Fin 2 => (0 : Fin 1))
        (u, ![s, s']) 0 0) -
      hgtL (jets (pertCurve S D (fun u (_ : Fin 1) (_ : ℝ) => timeCut u)
        (fun u i t => F u i t) (fun u i t => vert (F u i t 2)) p) (fun _ : Fin 2 => (0 : Fin 1))
        (u, ![s, s']) 1 0)) := by
    simp [flatCritLevelCritSys, jetCoord_apply]
  rw [hsys, hgtL_jets_pertCurve hF, hgtL_jets_pertCurve hF, hgtL_jets_pertCurve hF,
    hgtL_jets_pertCurve hF, hgtL_jets_pertCurve hF, e0, e1, e2, iteratedDeriv_one,
    iteratedDeriv_zero]
  simp [h1, h2, h1', heq]

end Invariance

end Kontsevich

end
