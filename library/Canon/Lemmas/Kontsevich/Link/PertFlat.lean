/-
Almost every perturbation of a family of links has only cubic flat critical points of the
height, which unfold at nonzero speed, at most one of them at a time, and no other critical
point on its level.
-/
import Canon.Lemmas.Kontsevich.Link.PertHeight
import Canon.Lemmas.Kontsevich.Invariance.PertFlat
import Canon.Lemmas.Kontsevich.Invariance.PertUnique

/-!
# Flat critical points of the perturbed heights of a family of links

A critical point of the height on a component of a link is *flat* when the second derivative of
the height vanishes there.  Along a family of links perturbed by a polynomial field, damped in
the time, for almost every coefficient vector and at every time strictly between `0` and `1`:

* a flat critical point is cubic and the derivative of the height at it changes with the time
  at a nonzero rate: this is the statement for the knots of the components
  (`Kontsevich.Invariance.ae_pertHeight_flat`);
* there is at most one flat critical point on all the components together;
* no other critical point, on any component, lies on the level of a flat critical point.

For the last two, two different points of the circles of the link, on one component or on two,
are good for the perturbation, and the two conditions are the zeros of the systems
`Kontsevich.Invariance.flatFlatSys` and `Reidemeister.Smooth.flatCritLevelCritSys` of four
linear equations on the jets at two points, which have more equations than the three unknowns.

## Main results

* `Kontsevich.LinkInvariance.ae_pertHeight_flat`: flat critical points are cubic and unfold.
* `Kontsevich.LinkInvariance.ae_pertHeight_unique`: at most one flat critical point at a time.
* `Kontsevich.LinkInvariance.ae_pertHeight_level`: no critical point on the level of a flat one.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Reidemeister.Smooth

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance

variable {k : ℕ} {F : ℝ → Link3 k}

/-- **Flat critical points of almost every perturbation are cubic and unfold.**  For a jointly
smooth family `F` of links and almost every coefficient vector `p`, at every critical point of
the perturbed height of a component at a time strictly between `0` and `1` at which the second
derivative of the height vanishes, the third derivative of the height does not vanish and the
derivative of the height at the point changes with the time at a nonzero rate. -/
theorem ae_pertHeight_flat (hF : IsSmoothFamily F) {S D : ℕ} (hS : 42 < S) (hD : 23 ≤ D)
    (μ : Measure (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ i s,
      deriv (pertHeight S D p (fun v => (F v).component i) u) s = 0 →
      iteratedDeriv 2 (pertHeight S D p (fun v => (F v).component i) u) s = 0 →
      iteratedDeriv 3 (pertHeight S D p (fun v => (F v).component i) u) s ≠ 0 ∧
        deriv (fun v => deriv (pertHeight S D p (fun w => (F w).component i) v) s) u ≠ 0 := by
  have h := ae_all_iff.2 fun i : Fin k =>
    Invariance.ae_pertHeight_flat (F := fun u => (F u).component i) (hF i) hS hD μ
  filter_upwards [h] with p hp u hu i s
  exact hp i u hu s

/-- **Almost every perturbation has at most one flat critical point at a time.**  For a jointly
smooth family `F` of links and almost every coefficient vector `p` of the polynomial field, at
every time strictly between `0` and `1` any two flat critical points of the perturbed heights
lie on the same component and differ by a multiple of the period: they are the same point of
the same circle. -/
theorem ae_pertHeight_unique (hF : IsSmoothFamily F) {S D : ℕ} (hS : 42 < S) (hD : 23 ≤ D)
    (μ : Measure (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ i j s s',
      deriv (pertHeight S D p (fun v => (F v).component i) u) s = 0 →
      iteratedDeriv 2 (pertHeight S D p (fun v => (F v).component i) u) s = 0 →
      deriv (pertHeight S D p (fun v => (F v).component j) u) s' = 0 →
      iteratedDeriv 2 (pertHeight S D p (fun v => (F v).component j) u) s' = 0 →
      j = i ∧ ∃ n : ℤ, s' - s = n * (2 * Real.pi) := by
  have hS2 : 2 * ((2 : ℕ).choose 2 + 2) < S := by norm_num [Nat.choose]; omega
  have hD2 : 4 * 2 ≤ D + 1 := by omega
  have hθ : ∀ _ : Fin k, ContDiff ℝ ∞ fun q : ℝ × ℝ => timeCut q.1 := fun _ =>
    contDiff_timeCut.comp contDiff_fst
  filter_upwards [ae_ne_zero_linSystem (θ := fun u (_ : Fin k) (_ : ℝ) => timeCut u)
    (F := fun u i t => F u i t) (c := fun u i t => vert (F u i t 2)) hS2 hD2 hθ hF
    (contDiff_vert_linkFamily hF) (by simp) flatFlatSys surjective_flatFlatSys μ]
    with p hp u hu i j s s' h1 h2 h1' h2'
  by_contra hne
  have hgood := goodPts_pair F hu (i := i) (j := j) (s := s) (s' := s') fun ⟨hij, n, hn⟩ =>
    hne ⟨hij.symm, -n, by push_cast; linarith⟩
  refine hp ![i, j] (u, ![s, s']) ⟨hgood, mem_univ _⟩ ?_
  have e1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have e2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  rw [flatFlatSys_apply, hgtL_jets_pair_zero hF, hgtL_jets_pair_zero hF, hgtL_jets_pair_one hF,
    hgtL_jets_pair_one hF, e1, e2, iteratedDeriv_one]
  simp [h1, h2, h1', h2']

/-- **Almost every perturbation has no critical point on the level of a flat one.**  For a
jointly smooth family `F` of links and almost every coefficient vector `p` of the polynomial
field, at every time strictly between `0` and `1` a critical point of a perturbed height on the
level of a flat critical point lies on the same component and differs from it by a multiple of
the period: it is the same point of the same circle. -/
theorem ae_pertHeight_level (hF : IsSmoothFamily F) {S D : ℕ} (hS : 42 < S) (hD : 23 ≤ D)
    (μ : Measure (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ i j s s',
      deriv (pertHeight S D p (fun v => (F v).component i) u) s = 0 →
      iteratedDeriv 2 (pertHeight S D p (fun v => (F v).component i) u) s = 0 →
      deriv (pertHeight S D p (fun v => (F v).component j) u) s' = 0 →
      pertHeight S D p (fun v => (F v).component j) u s' =
        pertHeight S D p (fun v => (F v).component i) u s →
      j = i ∧ ∃ n : ℤ, s' - s = n * (2 * Real.pi) := by
  have hS2 : 2 * ((2 : ℕ).choose 2 + 2) < S := by norm_num [Nat.choose]; omega
  have hD2 : 4 * 2 ≤ D + 1 := by omega
  have hθ : ∀ _ : Fin k, ContDiff ℝ ∞ fun q : ℝ × ℝ => timeCut q.1 := fun _ =>
    contDiff_timeCut.comp contDiff_fst
  filter_upwards [ae_ne_zero_linSystem (θ := fun u (_ : Fin k) (_ : ℝ) => timeCut u)
    (F := fun u i t => F u i t) (c := fun u i t => vert (F u i t 2)) hS2 hD2 hθ hF
    (contDiff_vert_linkFamily hF) (by simp) flatCritLevelCritSys
    surjective_flatCritLevelCritSys μ] with p hp u hu i j s s' h1 h2 h1' heq
  by_contra hne
  have hgood := goodPts_pair F hu (i := i) (j := j) (s := s) (s' := s') fun ⟨hij, n, hn⟩ =>
    hne ⟨hij.symm, -n, by push_cast; linarith⟩
  refine hp ![i, j] (u, ![s, s']) ⟨hgood, mem_univ _⟩ ?_
  have e0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have e1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have e2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have e : ∀ J : Fin 2 → Fin 4 → EuclideanSpace ℝ (Fin 2), flatCritLevelCritSys J =
      (hgtL (J 0 1), hgtL (J 0 2), hgtL (J 1 1), hgtL (J 0 0) - hgtL (J 1 0)) := fun J => by
    simp [flatCritLevelCritSys, jetCoord_apply]
  rw [e, hgtL_jets_pair_zero hF, hgtL_jets_pair_zero hF, hgtL_jets_pair_zero hF,
    hgtL_jets_pair_one hF, hgtL_jets_pair_one hF, e0, e1, e2, iteratedDeriv_one,
    iteratedDeriv_zero]
  simp [h1, h2, h1', heq]

end LinkInvariance

end Kontsevich

end
