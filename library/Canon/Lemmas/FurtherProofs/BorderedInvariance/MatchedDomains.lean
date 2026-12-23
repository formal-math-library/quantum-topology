/-
The rigid domains of identified bordered diagrams.
-/
import Canon.Lemmas.FloerTheory.BorderedPairing.RigidDomains
import Canon.Lemmas.FloerAnalysis.CONT.Family.DomainTransport
import Canon.Lemmas.FurtherProofs.BorderedInvariance.MatchedCorners
import Canon.Lemmas.FurtherProofs.BorderedInvariance.MatchedSectors

/-!
# Rigid domains under matches

An identification that is smooth off the punctures carries the domains between two generators to
those between their images, with the same sectors at the puncture and the same index.  So there are
as many rigid domains between corresponding generators.

## Main results

* `FurtherProofs.BorderedInvariance.EndMatch.isPositiveDomain`: positive domains are carried.
* `FurtherProofs.BorderedInvariance.EndMatch.embeddedIndex_eq`: the index is kept.
* `FurtherProofs.BorderedInvariance.EndMatch.ncard_rigidDomains`: as many rigid domains.
-/

open Set FloerAnalysis BorderedFloer FloerTheory.BorderedPairing

noncomputable section

namespace FurtherProofs.BorderedInvariance.EndMatch

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}
  (e : EndMatch H H') {n : H.Surface → ℤ} {x y : H.Generator}

/-- **Positive domains are carried.** -/
theorem isPositiveDomain (h : Boundedness.IsPositiveDomain H x y n) :
    Boundedness.IsPositiveDomain H' (e.generatorEquiv x) (e.generatorEquiv y)
      fun b => n (e.map.symm b) where
  eq_on_regions := e.apply_symm_eq h.eq_on_regions
  nonneg b hb := h.nonneg _ (by rwa [← e.map_mem_curves_iff, Homeomorph.apply_symm_apply])
  baseRay b hb := by
    have hr : H.endChart.symm ((1 / 2 : ℝ) : ℂ) ∈ H.baseRay := ⟨1 / 2, by norm_num, rfl⟩
    rw [apply_baseRay H' (e.apply_symm_eq h.eq_on_regions) hb, e.apply_sectorPoint h.eq_on_regions,
      ← apply_baseRay H h.eq_on_regions hr, h.baseRay _ hr]
  corners := e.hasCornerJumps h.eq_on_regions h.corners

/-- **The index is kept.** -/
theorem embeddedIndex_eq (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
    ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    H'.embeddedIndex (e.generatorEquiv x) (e.generatorEquiv y) (fun b => n (e.map.symm b)) ρs =
      H.embeddedIndex x y n ρs := by
  have hU : ∀ A : Set H'.Surface, curveUnion (fun _ : Fin 1 => A) = A := fun A => iUnion_const A
  have hn' : ∀ a ∈ offCurves (fun _ : Fin 1 => H'.alphaSet) fun _ => H'.betaSet,
      ∀ b ∈ connectedComponentIn (offCurves (fun _ : Fin 1 => H'.alphaSet) fun _ => H'.betaSet) a,
        n (e.map.symm b) = n (e.map.symm a) := by
    rw [offCurves, hU, hU]
    exact e.apply_symm_eq hn
  have hcomp : (fun b => n (e.map.symm b)) ∘ e.map = n := funext fun a => by simp
  have hpt : ∀ a, pointMeasureAt (fun _ : Fin 1 => H'.alphaSet) (fun _ : Fin 1 => H'.betaSet)
      (fun b => n (e.map.symm b)) (e.map a) =
        pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) n a := fun a => by
    have h := pointMeasureAt_image (h := e.map) (a := fun _ : Fin 1 => H.alphaSet)
      (b := fun _ : Fin 1 => H.betaSet) (f := fun b => n (e.map.symm b))
    simp only [e.image_alphaSet, e.image_betaSet, hcomp] at h
    exact h hn' a
  have heuler : eulerMeasure (fun _ : Fin 1 => H'.alphaSet) (fun _ : Fin 1 => H'.betaSet)
      (fun b => n (e.map.symm b)) =
        eulerMeasure (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) n := by
    have h := eulerMeasure_image (h := e.map) (a := fun _ : Fin 1 => H.alphaSet)
      (b := fun _ : Fin 1 => H.betaSet) (f := fun b => n (e.map.symm b))
    simp only [e.image_alphaSet, e.image_betaSet, hcomp] at h
    refine h ?_
    rintro _ ⟨a, ha, rfl⟩ s hs
    have hne : (connectedComponentIn (offCurves (fun _ : Fin 1 => H'.alphaSet)
      fun _ => H'.betaSet) a).Nonempty := ⟨s, hs⟩
    rw [regionValue, dif_pos hne, hn' a ha s hs, hn' a ha _ hne.some_mem]
  have hsum : ∀ z : H.Generator, (∑ᶠ b ∈ (e.generatorEquiv z).1, pointMeasureAt
      (fun _ : Fin 1 => H'.alphaSet) (fun _ : Fin 1 => H'.betaSet) (fun b => n (e.map.symm b)) b) =
        ∑ᶠ a ∈ z.1, pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) n a :=
    fun z => by
      rw [generatorEquiv_coe, finsum_mem_image e.map.injective.injOn]
      exact finsum_mem_congr rfl fun a _ => hpt a
  simp only [AnalyticBorderedDiagram.embeddedIndex, AnalyticBorderedDiagram.eulerMeasure, heuler,
    hsum, e.apply_sectorPoint hn]

/-- Rigid domains are carried. -/
theorem mem_rigidDomains {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (h : n ∈ rigidDomains H x y ρs) : (fun b => n (e.map.symm b)) ∈
      rigidDomains H' (e.generatorEquiv x) (e.generatorEquiv y) ρs := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun b hb => h1 _ ?_, e.isPositiveDomain h2,
    fun j => (e.apply_sectorPoint h2.eq_on_regions j).trans (h3 j),
    (e.embeddedIndex_eq h2.eq_on_regions ρs).trans h4⟩
  rwa [← e.map_mem_curves_iff, Homeomorph.apply_symm_apply]

/-- **As many rigid domains** between corresponding generators. -/
theorem ncard_rigidDomains (x y : H.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    (rigidDomains H' (e.generatorEquiv x) (e.generatorEquiv y) ρs).ncard =
      (rigidDomains H x y ρs).ncard := by
  symm
  refine ncard_congr (fun n _ b => n (e.map.symm b)) (fun n hn => e.mem_rigidDomains hn)
    (fun n n' _ _ h => funext fun a => ?_) fun n hn => ?_
  · simpa using congrFun h (e.map a)
  · have hz : ∀ z, e.symm.generatorEquiv (e.generatorEquiv z) = z :=
      e.generatorEquiv.symm_apply_apply
    have h := e.symm.mem_rigidDomains hn
    rw [hz, hz] at h
    exact ⟨fun a => n (e.map a), h, funext fun b => congrArg n (e.map.apply_symm_apply b)⟩

end FurtherProofs.BorderedInvariance.EndMatch

end
