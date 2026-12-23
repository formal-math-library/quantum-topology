/-
The heights of the components of a family of links perturbed by a polynomial field, damped in
the time.
-/
import Canon.Lemmas.Kontsevich.Link.Defs
import Canon.Lemmas.Kontsevich.Invariance.PertHeight

/-!
# The perturbed heights of a family of links

For a smooth family `F` of links in `ℝ³` the third coordinate of every component of the link
`F u` is moved by the second coordinate of the polynomial field
`Reidemeister.Smooth.pertField S D p`, evaluated along the component and multiplied by the
damping function `Kontsevich.Invariance.timeCut u` of the time.  The height so obtained on the
component `i` is the perturbed height `Kontsevich.Invariance.pertHeight` of the family of knots
`fun u => (F u).component i`, and the one field moves all the components.

## Main results

* `Kontsevich.LinkInvariance.hgtL_jets_pertCurve`: the heights of the jets of the perturbed
  vertical plane curves of the components are the derivatives of the perturbed heights;
  `Kontsevich.LinkInvariance.hgtL_jets_pair_zero`, `Kontsevich.LinkInvariance.hgtL_jets_pair_one`
  are the case of two points.
* `Kontsevich.LinkInvariance.goodPts_of_mem_Ioo`, `Kontsevich.LinkInvariance.goodPts_pair`:
  pairwise different points of the circles of a link are good for the perturbation at the times
  strictly between `0` and `1`.
-/

open scoped Manifold ContDiff Topology
open Set Reidemeister.Smooth

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance

variable {k : ℕ} {F : ℝ → Link3 k}

/-- The vertical plane curves that carry the heights of the components of a jointly smooth
family of links are jointly smooth. -/
theorem contDiff_vert_linkFamily (hF : IsSmoothFamily F) (i : Fin k) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => vert (F q.1 i q.2 2) :=
  contDiff_vert_knotFamily (F := fun u => (F u).component i) (hF i) 0

/-- **The bridge to the jets of perturbed plane curves.**  The heights of the jets of the
vertical plane curves of the components of the family, perturbed by the field damped in the
time, are the derivatives of the perturbed heights of the components. -/
theorem hgtL_jets_pertCurve (hF : IsSmoothFamily F) (S D : ℕ)
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) {m : ℕ} (κ : Fin m → Fin k)
    (x : ℝ × (Fin m → ℝ)) (l : Fin m) (n : Fin 4) :
    hgtL (jets (pertCurve S D (fun u _ _ => timeCut u) (fun u i t => F u i t)
      (fun u i t => vert (F u i t 2)) p) κ x l n) =
      iteratedDeriv n (pertHeight S D p (fun v => (F v).component (κ l)) x.1) (x.2 l) := by
  have hc : ContDiff ℝ ∞ (pertCurve S D (fun u _ _ => timeCut u) (fun u i t => F u i t)
      (fun u i t => vert (F u i t 2)) p x.1 (κ l)) := by
    unfold pertCurve
    exact (contDiff_of_contDiff_uncurry (f := fun u t => vert (F u (κ l) t 2))
      (contDiff_vert_linkFamily hF (κ l)) x.1).add (contDiff_const.fun_smul
        (contDiff_pertField_comp S D (F := fun u i t => F u i t) hF p x.1 (κ l)))
  unfold jets
  rw [← iteratedDeriv_hgtL_comp n hc (x.2 l)]
  congr 1

/-- The bridge to the jets at two points, on the components `i` and `j`: the first point. -/
theorem hgtL_jets_pair_zero (hF : IsSmoothFamily F) (S D : ℕ)
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (i j : Fin k) (x : ℝ × (Fin 2 → ℝ))
    (n : Fin 4) :
    hgtL (jets (pertCurve S D (fun u _ _ => timeCut u) (fun u i t => F u i t)
      (fun u i t => vert (F u i t 2)) p) ![i, j] x 0 n) =
      iteratedDeriv n (pertHeight S D p (fun v => (F v).component i) x.1) (x.2 0) :=
  hgtL_jets_pertCurve hF S D p ![i, j] x 0 n

/-- The bridge to the jets at two points, on the components `i` and `j`: the second point. -/
theorem hgtL_jets_pair_one (hF : IsSmoothFamily F) (S D : ℕ)
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (i j : Fin k) (x : ℝ × (Fin 2 → ℝ))
    (n : Fin 4) :
    hgtL (jets (pertCurve S D (fun u _ _ => timeCut u) (fun u i t => F u i t)
      (fun u i t => vert (F u i t 2)) p) ![i, j] x 1 n) =
      iteratedDeriv n (pertHeight S D p (fun v => (F v).component j) x.1) (x.2 1) :=
  hgtL_jets_pertCurve hF S D p ![i, j] x 1 n

/-- Points of the circles of a link that are pairwise different, at a time strictly between `0`
and `1`, are good for the perturbation. -/
theorem goodPts_of_mem_Ioo (F : ℝ → Link3 k) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {m : ℕ}
    (κ : Fin m → Fin k) (τ : Fin m → ℝ)
    (hne : ∀ l l', l ≠ l' → ¬ (κ l = κ l' ∧ ∃ n : ℤ, τ l - τ l' = n * (2 * Real.pi))) :
    GoodPts (fun u (_ : Fin k) (_ : ℝ) => timeCut u) (fun u i t => F u i t) κ (u, τ) := by
  refine ⟨fun _ => timeCut_ne_zero hu, fun l => (F u).deriv_ne_zero (κ l) (τ l), ?_⟩
  intro l l' hll h
  exact hne l l' hll ((F u).injective h)

/-- Two different points of the circles of a link, at a time strictly between `0` and `1`, are
good for the perturbation. -/
theorem goodPts_pair (F : ℝ → Link3 k) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {i j : Fin k}
    {s s' : ℝ} (hne : ¬ (i = j ∧ ∃ n : ℤ, s - s' = n * (2 * Real.pi))) :
    GoodPts (fun u (_ : Fin k) (_ : ℝ) => timeCut u) (fun u i t => F u i t) ![i, j]
      (u, ![s, s']) := by
  refine goodPts_of_mem_Ioo F hu _ _ fun l l' hll => ?_
  rintro ⟨hκ, n, hn⟩
  fin_cases l <;> fin_cases l'
  · exact hll rfl
  · exact hne ⟨hκ, n, by simpa using hn⟩
  · refine hne ⟨hκ.symm, -n, ?_⟩
    have hn' : s' - s = n * (2 * Real.pi) := by simpa using hn
    push_cast
    linarith
  · exact hll rfl

end LinkInvariance

end Kontsevich

end
