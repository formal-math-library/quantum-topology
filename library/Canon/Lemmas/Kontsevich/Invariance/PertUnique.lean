/-
Almost every perturbation of a family of knots has at most one flat critical point of the height
at a time.
-/
import Canon.Lemmas.Kontsevich.Invariance.PertHeight

/-!
# At most one flat critical point at a time

A critical point of the height of a knot is *flat* when the second derivative of the height
vanishes there.  In a family of knots perturbed by a polynomial field, damped in the time, two
flat critical points at one time and at two different points of the circle are the zeros of a
system of four linear equations on the jets of the perturbed plane curves at two points,
`Kontsevich.Invariance.flatFlatSys`.  The system is onto and has more equations than the three
unknowns (the time and the two parameters), so that almost every perturbation has no such pair
of points at a time strictly between `0` and `1`
(`Kontsevich.Invariance.ae_pertHeight_unique`).
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Reidemeister.Smooth

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The system of two critical points of the height at both of which the second derivative of
the height vanishes: the heights of the first and second derivatives of the plane curve at the
two points. -/
def flatFlatSys : (Fin 2 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ × ℝ × ℝ × ℝ :=
  (hgtL.comp (jetCoord 0 1)).prod ((hgtL.comp (jetCoord 0 2)).prod
    ((hgtL.comp (jetCoord 1 1)).prod (hgtL.comp (jetCoord 1 2))))

/-- The value of the system of two flat critical points. -/
theorem flatFlatSys_apply (J : Fin 2 → Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    flatFlatSys J = (hgtL (J 0 1), hgtL (J 0 2), hgtL (J 1 1), hgtL (J 1 2)) :=
  rfl

/-- The system of two flat critical points is onto. -/
theorem surjective_flatFlatSys : Function.Surjective flatFlatSys := by
  rintro ⟨a, b, d, r⟩
  exact ⟨jetSingle 0 1 (vert a) + jetSingle 0 2 (vert b) + jetSingle 1 1 (vert d) +
      jetSingle 1 2 (vert r),
    by simp [flatFlatSys, jetCoord_apply, jetSingle_apply]⟩

variable {F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- **Almost every perturbation has at most one flat critical point at a time.**  For a jointly
smooth family `F` of knots and almost every coefficient vector `p` of the polynomial field, at
every time strictly between `0` and `1` any two flat critical points of the perturbed height
differ by a multiple of the period: they are the same point of the circle. -/
theorem ae_pertHeight_unique (hF : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 0 q.2) {S D : ℕ}
    (hS : 42 < S) (hD : 23 ≤ D)
    (μ : Measure (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ s s',
      deriv (pertHeight S D p F u) s = 0 → iteratedDeriv 2 (pertHeight S D p F u) s = 0 →
      deriv (pertHeight S D p F u) s' = 0 → iteratedDeriv 2 (pertHeight S D p F u) s' = 0 →
      ∃ k : ℤ, s' - s = k * (2 * Real.pi) := by
  have hS2 : 2 * ((2 : ℕ).choose 2 + 2) < S := by norm_num [Nat.choose]; omega
  have hD2 : 4 * 2 ≤ D + 1 := by omega
  have hθ : ∀ _ : Fin 1, ContDiff ℝ ∞ fun q : ℝ × ℝ => timeCut q.1 := fun _ =>
    contDiff_timeCut.comp contDiff_fst
  filter_upwards [ae_ne_zero_linSystem (θ := fun u (_ : Fin 1) (_ : ℝ) => timeCut u)
    (F := fun u i t => F u i t) (c := fun u i t => vert (F u i t 2)) hS2 hD2 hθ
    (contDiff_knotFamily hF) (contDiff_vert_knotFamily hF) (by simp) flatFlatSys
    surjective_flatFlatSys μ] with p hp u hu s s' h1 h2 h1' h2'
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
  have e1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have e2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  rw [flatFlatSys_apply, hgtL_jets_pertCurve hF, hgtL_jets_pertCurve hF, hgtL_jets_pertCurve hF,
    hgtL_jets_pertCurve hF, e1, e2, iteratedDeriv_one]
  simp [h1, h2, h1', h2']

end Invariance

end Kontsevich

end
