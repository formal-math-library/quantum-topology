/-
Collars carried by diffeomorphisms.
-/
import Canon.FoamCategories.Ball.Cobordism
import Canon.Lemmas.FoamCategories.Ball.ShellTwist

/-!
# Collars carried by diffeomorphisms

## Main results

* `FoamCat.IsCollaredAlong.map`: a diffeomorphism carries collars to collars.
-/

open scoped Manifold ContDiff Topology
open Module Set Function Manifold Metric

noncomputable section

namespace FoamCat

/-- A diffeomorphism of a 4-manifold carries collars to collars. -/
theorem IsCollaredAlong.map {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] {A bd : Set W} {n : ℕ}
    {γ : Fin n → ℝ → W} {s : ℝ} {S : OrientedSurface (𝓡∂ 4) W}
    (h : IsCollaredAlong A bd γ s S) (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ (γ i))
    (T : W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W) (hT : ∀ x, Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) T x)) :
    IsCollaredAlong (T '' A) (T '' bd) (fun i t => T (γ i t)) s
      (S.mapImmersion T T.contMDiff T.injective hT) := by
  obtain ⟨ε, c, hε, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  set D : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) := univ ×ˢ Ico 0 ε
  refine ⟨ε, T ∘ c, hε, T.contMDiff.comp_contMDiffOn h1,
    fun q hq q' hq' e => h2 hq hq' (T.injective e), fun q hq => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hu : UniqueMDiffWithinAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) D q :=
      (uniqueMDiffWithinAt_univ _).prod (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
        (uniqueDiffOn_Ico 0 ε q.2 hq.2))
    rw [mfderiv_comp_mfderivWithin q ((T.mdifferentiable (by simp)) _)
      ((h1 q hq).mdifferentiableWithinAt (by simp)) hu]
    exact (T.mfderivToContinuousLinearEquiv (by simp) _).bijective.comp (h3 q hq)
  · rw [image_comp, h4]
  · rw [image_comp]
    exact image_mono h5
  · rintro _ ⟨x, hx, rfl⟩
    rw [image_comp]
    have e := T.toHomeomorph.isEmbedding.map_nhdsWithin_eq A x
    exact e ▸ Filter.image_mem_map (h6 x hx)
  · show T '' S.carrier ∩ (T ∘ c) '' D = _
    rw [image_comp]
    refine (image_inter (f := (T : W → W)) T.injective).symm.trans ?_
    rw [h7, ← image_comp]
    refine congrArg _ (Set.ext fun q => and_congr_right fun _ => ?_)
    exact exists_congr fun i => exists_congr fun t => T.injective.eq_iff.symm
  · intro p i t e
    have hq : (p, (0 : ℝ)) ∈ D := ⟨mem_univ _, le_rfl, hε⟩
    refine ⟨_, h8 p i t (T.injective e), ?_⟩
    have hu : UniqueMDiffWithinAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) D (p, 0) :=
      (uniqueMDiffWithinAt_univ _).prod (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
        (uniqueDiffOn_Ico 0 ε 0 hq.2))
    have e' : c (p, 0) = γ i t := T.injective e
    rw [Prod.map_apply, Prod.mk.injEq]
    constructor
    · rw [mfderiv_comp_mfderivWithin (p, 0) ((T.mdifferentiable (by simp)) _)
        ((h1 _ hq).mdifferentiableWithinAt (by simp)) hu, ← e']
      simp only [tangentMap]
      erw [← e']
      exact congrArg (Bundle.TotalSpace.mk _) ((mfderiv (𝓡∂ 4) (𝓡∂ 4) T (c (p, 0))).map_smul s _)
    · show _ = (⟨T (γ i t), mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (T ∘ γ i) t (1 : ℝ)⟩ : TangentBundle (𝓡∂ 4) W)
      rw [mfderiv_comp t ((T.mdifferentiable (by simp)) _) ((hγ i).mdifferentiableAt (by simp))]
      rfl

end FoamCat

end
