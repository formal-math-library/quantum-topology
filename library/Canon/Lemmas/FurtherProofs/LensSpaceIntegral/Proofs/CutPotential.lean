/-
Lemmas only: the curves of a winding frame cross the lower circles and a cut potential.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Proofs.CirclesSpan
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.ISO.IsotopyCurves
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlaneModel
import Canon.Lemmas.FloerAnalysis.SURG.CutPotentialExists
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LowerCircles
import Canon.Lemmas.FloerAnalysis.SURG.WindingFrame

/-!
# The cut potential of a winding frame

The cores, the winding curves and the longitude of a winding frame cross the lower circles at
finitely many angles.  The map of the frame to the circle has a cut potential, a real function off
the lower circles with constant jumps there, and the cores and the winding curves cross its cuts.

## Main results

* `FurtherProofs.LensSpaceIntegral.exists_cutPotential`: the cut potential.
-/

open Set Function Module HeegaardFloer FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Surgery.WindingFrame
open FloerAnalysis.Isotopy (IsBand)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.LensSpaceIntegral

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  (F : WindingFrame S d)

/-- The cores cross the lower circles at finitely many angles. -/
theorem finite_core_lower (j : Fin d) : {u | ∃ i, F.core j u ∈ range (F.lower i)}.Finite := by
  refine (finite_iUnion fun i => (FloerAnalysis.finite_crossings F.isCurveFamily_lower
    F.isCurveFamily_core F.crosses_lower_core i j).image Prod.snd).subset ?_
  rintro u ⟨i, t, ht⟩
  exact mem_iUnion.2 ⟨i, (t, u), ht, rfl⟩

/-- The winding curves cross the lower circles at finitely many angles. -/
theorem finite_winding_lower (a b : ℕ) (j : Fin d) :
    {u | ∃ i, F.winding a b j u ∈ range (F.lower i)}.Finite := by
  refine (finite_iUnion fun i => (FloerAnalysis.finite_crossings F.isCurveFamily_lower
    (F.isCurveFamily_winding a b) (F.crosses_lower_winding a b) i j).image Prod.snd).subset ?_
  rintro u ⟨i, t, ht⟩
  exact mem_iUnion.2 ⟨i, (t, u), ht, rfl⟩

/-- The longitude and the translates cross the lower circles at finitely many angles. -/
theorem finite_longFamily_lower (j : Fin d) :
    {u | ∃ i, F.longFamily j u ∈ range (F.lower i)}.Finite := by
  refine (finite_winding_lower F 0 0 j).subset ?_
  rintro u ⟨i, hi⟩
  refine ⟨i, ?_⟩
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [longFamily, update_self] at hi
    by_cases hu : ∀ θ : ℝ, |θ| < 1 / 2 → u ≠ Circle.exp θ
    · rwa [winding_self,
        F.isRadius.windingCurve_eq (F.isBand _) 0 0 isMiddle (by norm_num) hu]
    · push Not at hu
      obtain ⟨θ, hθ, rfl⟩ := hu
      rw [F.isRadius.apply_exp θ (hθ.trans (by norm_num))] at hi
      exact absurd (mem_iUnion.2 ⟨i, hi⟩) (F.notMem_lower (hθ.trans (by norm_num)))
  · rw [winding, windingFamily, update_of_ne hj]
    exact hi

/-- **The map of a frame has a cut potential, and the cores and the winding curves cross it.** -/
theorem exists_cutPotential : ∃ (Φ : S → ℝ) (R m : Fin d → ℤ), IsCutPotential F.map F.lower Φ ∧
    CrossesCut F.lower Φ R m (F.core F.μ) ∧
      ∀ a b j, CrossesCut F.lower Φ R m (F.winding a b j) := by
  have : CompactSpace S := F.isOfType.compactSpace
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := SmoothEmbedding.isManifold_real _
  have hS := Isotopy.isCircleSystem_comp_exp (K := (∅ : Set S)) F.lower_isSmoothEmbedding
    F.lower_disjoint fun _ => disjoint_empty _
  obtain ⟨G, hG, hG0, -, hGd⟩ := Isotopy.exists_isBand hS.contMDiff hS.periodic
    hS.velocity_ne_zero hS.injective hS.disjoint isClosed_empty fun _ => disjoint_empty _
  obtain ⟨T, φ, -⟩ := MOV.exists_closedSurface_diffeomorph S F.isOfType
  let c : Fin d → C(Circle, S) := fun i => ⟨F.lower i, F.isCurveFamily_lower.continuous i⟩
  obtain ⟨v, hv⟩ := CLS.exists_dual_classes T.orientation φ.symm.toHomeomorph
    (f := fun i => φ ∘ F.lower i)
    (fun i => isSmoothEmbedding_symm_comp φ (F.lower_isSmoothEmbedding i))
    (fun i j hij => by
      dsimp only
      rw [range_comp, range_comp]
      exact (F.lower_disjoint hij).image φ.injective.injOn (subset_univ _) (subset_univ _))
    (by
      have h := F.lower_isPreconnected.image φ φ.continuous.continuousOn
      rw [image_compl_eq (f := ⇑φ) φ.bijective, Manifold3.circleSet, image_iUnion] at h
      simpa only [range_comp] using h)
    (a := c) (fun i => by
      rw [range_comp, ← image_comp]
      simp [c])
    fun i => F.isCurveFamily_lower.injective i
  obtain ⟨hfin, -, hrk⟩ := F.isOfType.finrank_H1
  obtain ⟨Φ, R, m, hΦ, hB⟩ := exists_isCutPotential (a := c) hG hGd hG0
    F.lower_isPreconnected hv (hrk rfl).le fun i z => F.map_lower i z
  refine ⟨Φ, R, m, hΦ, ?_, fun a b j => ?_⟩
  · exact crossesCut_of_transverse (a := c) hG hG0 hB (F.isCurveFamily_core.contMDiff F.μ)
      fun i θ s he => F.crosses_lower_core i F.μ _ _ he
  · exact crossesCut_of_transverse (a := c) hG hG0 hB
      ((F.isCurveFamily_winding a b).contMDiff j)
      fun i θ s he => F.crosses_lower_winding a b i j _ _ he

end FurtherProofs.LensSpaceIntegral
