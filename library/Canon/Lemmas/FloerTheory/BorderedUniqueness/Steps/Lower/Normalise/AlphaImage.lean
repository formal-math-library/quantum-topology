/-
The α-curves carried by a diffeomorphism fixed at the puncture.
-/
import Canon.Lemmas.FloerTheory.BorderedMoves.Matches

/-!
# Carried α-curves

A diffeomorphism of the surface that is the identity on the closure of the chart at the puncture
carries α-curves to α-curves, in any numbering of the circles.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_alphaCurves_image`: the carried curves.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric HeegaardFloer FloerAnalysis BorderedFloer
open FloerTheory.BorderedMoves (AlphaCurves endDisc endDisc_subset_source velocity_diffeomorph_comp)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- **Carried α-curves.** -/
theorem exists_alphaCurves_image (A : AlphaCurves H 1)
    (f : H.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ H.Surface)
    (hfix : EqOn f id (closure H.endChart.source)) (π : Equiv.Perm (Fin H.alphaCount)) :
    ∃ A' : AlphaCurves H 1,
      (∀ i, A'.alpha i = f ∘ A.alpha (π i)) ∧ ∀ i, A'.arc i = f ∘ A.arc i := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  have hinj : Injective f := f.injective
  have hsub : endDisc H 1 ⊆ closure H.endChart.source :=
    (endDisc_subset_source le_rfl).trans subset_closure
  have hdisc : f '' endDisc H 1 = endDisc H 1 :=
    ((hfix.mono hsub).image_eq).trans (image_id _)
  have hp : f H.puncture = H.puncture := hfix (subset_closure H.endChart_spec.1)
  refine ⟨{
    alpha := fun i => f ∘ A.alpha (π i)
    arc := fun i => f ∘ A.arc i
    circle_spec := ⟨fun i => ⟨(A.circle_spec.1 (π i)).1.diffeomorph_comp f, by
        rw [range_comp, ← hdisc]
        exact disjoint_image_of_injective hinj (A.circle_spec.1 (π i)).2⟩, fun i i' hne => by
      simp only [range_comp]
      exact disjoint_image_of_injective hinj (A.circle_spec.2 (π.injective.ne hne))⟩
    arc_spec := ⟨fun i => ?_, fun i i' hne => by
      simp only [range_comp]
      rw [← image_inter hinj, A.arc_spec.2 i i' hne, image_singleton, hp]⟩
    arc_rays := fun i z hz => by
      have hfz : f (H.endChart.symm ((1 : ℝ) * z)) = H.endChart.symm ((1 : ℝ) * z) := by
        refine hfix (hsub (mem_image_of_mem _ ?_))
        simpa using hz
      rw [← A.arc_rays i z hz, range_comp, ← hfz, hinj.mem_set_image, hfz]
    connected := ?_ }, fun _ => rfl, fun _ => rfl⟩
  · obtain ⟨he, h1, hs, hd⟩ := A.arc_spec.1 i
    refine ⟨f.toHomeomorph.isEmbedding.comp he, by simp only [comp_apply, h1, hp],
      fun s hs' => ⟨f.contMDiff.contMDiffAt.comp s (hs s hs').1, fun h0 => (hs s hs').2 ?_⟩,
      fun i' => ?_⟩
    · rw [velocity_diffeomorph_comp f (hs s hs').1] at h0
      exact (f.mfderivToContinuousLinearEquiv (by simp) (A.arc i s)).injective
        (h0.trans (map_zero _).symm)
    · simp only [range_comp]
      exact disjoint_image_of_injective hinj (hd (π i'))
  · have hu : (⋃ i, range (f ∘ A.alpha (π i))) = f '' ⋃ i, range (A.alpha i) := by
      simp only [range_comp, image_iUnion]
      exact π.surjective.iUnion_comp fun i => f '' range (A.alpha i)
    have hu' : (⋃ i, range (f ∘ A.arc i)) = f '' ⋃ i, range (A.arc i) := by
      simp only [range_comp, image_iUnion]
    rw [hu, hu', ← hp, ← image_singleton, ← image_union, ← image_union,
      ← image_compl_eq (show Bijective f from ⟨hinj, f.toEquiv.surjective⟩)]
    exact A.connected.image _ f.continuous.continuousOn

end FloerTheory.BorderedUniqueness.Lower

end
