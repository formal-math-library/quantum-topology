/-
Coordinates in which the form at a crossing is the standard one.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.NormalForm
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Tori
import Canon.Lemmas.FloerAnalysis.TR.DiscChart

/-!
# Normalised coordinates at a crossing

Let coordinates at a point make two sets the real and the imaginary vectors, with a form vanishing
on both that tames a path of structures at the centre.  A linear change of coordinates that keeps
the real and the imaginary vectors makes this form the standard one.

## Main results

* `FloerTheory.BorderedUniqueness.exists_normalisedCoordinates`: the coordinates.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis.TorusChart
open FloerAnalysis.Continuation

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {x : X}

/-- Coordinates with a form that tames a path can be changed linearly so that the standard form
tames it. -/
theorem exists_normalisedCoordinates {Tα Tβ : Set X}
    {G₀ : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ)}
    {form : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ} (h0 : (0 : Fin d → ℂ) ∈ G₀.source)
    (hG0 : G₀ 0 = extChartAt 𝓘(ℝ, Fin d → ℂ) x x)
    (hGt : G₀.target ⊆ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).target)
    (hG : ContDiffOn ℝ ∞ G₀ G₀.source) (hG' : ContDiffOn ℝ ∞ G₀.symm G₀.target)
    (hα : ∀ z ∈ G₀.source, (extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm (G₀ z) ∈ Tα ↔ coordIm d z = 0)
    (hβ : ∀ z ∈ G₀.source, (extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm (G₀ z) ∈ Tβ ↔ coordRe d z = 0)
    (hself : ∀ v, form v v = 0)
    (hfa : ∀ v v', coordIm d v = 0 → coordIm d v' = 0 → form v v' = 0)
    (hfb : ∀ v v', coordRe d v = 0 → coordRe d v' = 0 → form v v' = 0)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (htame : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : Fin d → ℂ, v ≠ 0 →
      0 < form v (changeCoords (coefficients J x) G₀ (s, 0) v)) :
    ∃ G : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ),
      (0 : Fin d → ℂ) ∈ G.source ∧ G 0 = extChartAt 𝓘(ℝ, Fin d → ℂ) x x ∧
      G.target ⊆ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).target ∧
      ContDiffOn ℝ ∞ G G.source ∧ ContDiffOn ℝ ∞ G.symm G.target ∧
      (∀ z ∈ G.source, (extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm (G z) ∈ Tα ↔ coordIm d z = 0) ∧
      (∀ z ∈ G.source, (extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm (G z) ∈ Tβ ↔ coordRe d z = 0) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : Fin d → ℂ, v ≠ 0 →
        0 < standardForm d v (changeCoords (coefficients J x) G (s, 0) v) := by
  have hskew : ∀ v w, form v w = -form w v := fun v w => by
    have h := hself (v + w)
    simp only [map_add, add_apply, hself v, hself w] at h
    linarith
  have hnd : ∀ w, w ≠ 0 → ∃ v, form v w ≠ 0 := fun w hw =>
    ⟨changeCoords (coefficients J x) G₀ (0, 0) w, fun h => by
      have h' := htame 0 (left_mem_Icc.2 zero_le_one) w hw
      rw [hskew, h, neg_zero] at h'
      exact lt_irrefl _ h'⟩
  obtain ⟨P, hPa, hPb, hPf⟩ := exists_normalForm hskew hfa hfb hnd
  set G := P.toHomeomorph.toOpenPartialHomeomorph.trans G₀
  have hsrc : ∀ z, z ∈ G.source ↔ P z ∈ G₀.source := fun z => by simp [G]
  have htgt : ∀ z ∈ G.target, z ∈ G₀.target := fun z hz => hz.1
  have happ : ∀ z, G z = G₀ (P z) := fun z => rfl
  have hsymm : ∀ z, G.symm z = P.symm (G₀.symm z) := fun z => rfl
  refine ⟨G, (hsrc 0).2 (by simpa using h0), by simp [happ, hG0],
    fun y hy => hGt (htgt y hy),
    (hG.comp P.contDiff.contDiffOn fun z hz => (hsrc z).1 hz).congr fun z _ => happ z,
    (P.symm.contDiff.comp_contDiffOn (hG'.mono htgt)).congr fun z _ => hsymm z,
    fun z hz => (happ z) ▸ (hα _ ((hsrc z).1 hz)).trans (hPa z),
    fun z hz => (happ z) ▸ (hβ _ ((hsrc z).1 hz)).trans (hPb z), fun s hs v hv => ?_⟩
  have h0' : P 0 ∈ G₀.source := by simpa using h0
  have hd : fderiv ℝ G 0 = (fderiv ℝ G₀ 0).comp (P : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) := by
    rw [show (G : (Fin d → ℂ) → (Fin d → ℂ)) = G₀ ∘ P from funext happ]
    have h := ((hG.contDiffAt (G₀.open_source.mem_nhds h0')).differentiableAt
      (by simp)).hasFDerivAt.comp (0 : Fin d → ℂ) (P.hasFDerivAt (x := 0))
    rw [map_zero] at h
    exact h.fderiv
  have hd' : fderiv ℝ G.symm (G 0) =
      (P.symm : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (fderiv ℝ G₀.symm (G₀ 0)) := by
    rw [show (G.symm : (Fin d → ℂ) → (Fin d → ℂ)) = P.symm ∘ G₀.symm from funext hsymm,
      happ, map_zero]
    exact (P.symm.hasFDerivAt.comp (G₀ 0) ((hG'.contDiffAt
      (G₀.open_target.mem_nhds (G₀.map_source h0))).differentiableAt
      (by simp)).hasFDerivAt).fderiv
  have he : changeCoords (coefficients J x) G (s, 0) v =
      P.symm (changeCoords (coefficients J x) G₀ (s, 0) (P v)) := by
    simp only [changeCoords, ContinuousLinearMap.comp_apply]
    rw [hd, hd']
    simp only [ContinuousLinearMap.comp_apply, happ, map_zero, ContinuousLinearEquiv.coe_coe]
  rw [he, ← hPf, P.apply_symm_apply]
  exact htame s hs _ fun h => hv (P.map_eq_zero_iff.1 h)

end FloerTheory.BorderedUniqueness

end
