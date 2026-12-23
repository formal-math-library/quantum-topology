/-
Transfer of extension and sphere transitivity along diffeomorphisms.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Step.Main
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation

/-!
# Transfer along diffeomorphisms

## Main results

* `HandleCalculus.IsSphereTransitive.exists_of_diffeomorph`
* `HandleCalculus.extends_all_of_diffeomorph`
-/

open Set Function Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- A 3-manifold diffeomorphic to one with transitive spheres has transitive spheres for the
orientation pulled back. -/
theorem IsSphereTransitive.exists_of_diffeomorph {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o' : Canon.ManifoldOrientation (𝓡 3) N} (h : IsSphereTransitive o')
    (d : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) :
    ∃ o : Canon.ManifoldOrientation (𝓡 3) M, IsSphereTransitive o := by
  have hM : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hN : IsManifold (𝓡 3) 1 N := IsManifold.of_le (n := ∞) (by simp)
  let o := o'.comap d (d.contMDiff.of_le (by simp))
    fun x => Canon.bijective_differential (d.isLocalDiffeomorph x) (by simp)
  have hd : Canon.IsOrientationPreserving o o' d := o'.isOrientationPreserving_comap _ _ _
  have hcore : ∀ c, core (d ∘ c) = d '' core c := fun c => by
    rw [core, core, ← range_comp]
    rfl
  refine ⟨o, fun c c' hc hc' hns hns' => ?_⟩
  have himg : ∀ {X : Set M}, IsPreconnected Xᶜ → IsPreconnected (d '' X)ᶜ := fun hX => by
    rw [← image_compl_eq (f := d) d.bijective]
    exact hX.image d d.continuous.continuousOn
  obtain ⟨g, hg, hgS⟩ := h (d ∘ c) (d ∘ c') (hc.comp_diffeomorph d) (hc'.comp_diffeomorph d)
    (by rw [hcore]; exact himg hns) (by rw [hcore]; exact himg hns')
  refine ⟨(d.trans g).trans d.symm, ?_, ?_⟩
  · exact hd.symm_diffeomorph.comp (hg.comp hd (g.contMDiff.mdifferentiable (by simp))
      (d.contMDiff.mdifferentiable (by simp))) (d.symm.contMDiff.mdifferentiable (by simp))
      ((g.contMDiff.comp d.contMDiff).mdifferentiable (by simp))
  · rw [hcore, hcore] at hgS
    rw [show ⇑((d.trans g).trans d.symm) = d.symm ∘ g ∘ d from rfl, image_comp, image_comp, hgS,
      ← image_comp]
    simp

/-- If two boundary maps correspond under diffeomorphisms and everything extends over the second
manifold, everything extends over the first. -/
theorem extends_all_of_diffeomorph {W W' : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [TopologicalSpace W']
    [ChartedSpace (EuclideanHalfSpace 4) W'] {M M' : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] {j : M → W} {j' : M' → W'}
    (D : W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W') (d : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M') (hd : ∀ x, D (j x) = j' (d x))
    (hext : ∀ ψ : M' ≃ₘ⟮𝓡 3, 𝓡 3⟯ M', Extends j' ψ) (φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) : Extends j φ :=
  (IsBoundaryMap.extends_iff_of_diffeomorph D d hd φ).2 (hext _)

end HandleCalculus
