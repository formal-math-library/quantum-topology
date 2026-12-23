/-
Trisections carried by diffeomorphisms.
-/
import Canon.HandleCalculus.Trisection
import Canon.Lemmas.HandleCalculus.Proofs.AdaptedBall.StableEquivalence

/-!
# Images of trisections

* `HandleCalculus.IsTrisection.image`: the image of a trisection under a diffeomorphism.
* `HandleCalculus.IsCarried.isTrisection`: pieces carried from a trisection are a trisection.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace HandleCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {g : ℕ} {k : Fin 3 → ℕ} {T : Fin 3 → Set M}

/-- The image of a trisection under a diffeomorphism is a trisection. -/
theorem IsTrisection.image (h : IsTrisection g k T) (F : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M) :
    IsTrisection g k (fun c => F '' T c) := by
  have hI : ⋂ c, F '' T c = F '' ⋂ c, T c := (image_iInter F.bijective T).symm
  refine ⟨?_, fun c => ?_, fun c => ?_⟩
  · rw [← image_iUnion, h.iUnion_eq, image_univ]
    exact F.surjective.range_eq
  · obtain ⟨f, h1, h2, h3, h4, h5⟩ := h.piece c
    refine ⟨F ∘ f, F.continuous.comp_continuousOn h1,
      fun x hx y hy e => h2 hx hy (F.injective e), by rw [image_comp, h3], fun x => ?_,
      fun q hq hfq => ?_⟩
    · refine IsLocalDiffeomorphAt.comp (𝓡 4) M (h4 ⟨x.1, x.2.1, fun hx => x.2.2 ?_⟩)
        (F.isLocalDiffeomorph _)
      exact (Set.ext_iff.1 hI (F (f x.1))).2 (mem_image_of_mem F hx)
    · replace hfq : f q ∈ ⋂ c, T c := by
        obtain ⟨y, hy, e⟩ := (Set.ext_iff.1 hI (F (f q))).1 hfq
        rwa [← F.injective e]
      obtain ⟨a, φ, ha, ha', h0, hp, ⟨hφ, hφd, hφT⟩, he⟩ := h5 q hq hfq
      exact ⟨a, F ∘ φ, ha, ha', h0, hp, ⟨F.toHomeomorph.isOpenEmbedding.comp hφ,
        fun x => IsLocalDiffeomorphAt.comp (𝓡 4) M (hφd x) (F.isLocalDiffeomorph _), fun c' => by
          exact (congrArg (φ ⁻¹' ·) (preimage_image_eq (T c') F.injective)).trans (hφT c')⟩,
        fun x hx => congrArg F (he x hx)⟩
  · obtain ⟨f, U, h1, h2, h3, h4, h5, h6, h7⟩ := h.inter c
    refine ⟨F ∘ f, U, h1, h2, F.contMDiff.comp_contMDiffOn h3, fun x hx => ?_,
      fun x hx y hy e => h5 hx hy (F.injective e), by
          rw [image_comp, h6]; exact image_inter F.injective,
      by rw [image_comp, h7, hI]⟩
    rw [mfderiv_comp x (F.contMDiff.mdifferentiable (by simp) _)
      ((h3.contMDiffAt (h1.mem_nhds (h2 hx))).mdifferentiableAt (by simp))]
    exact (((F.isLocalDiffeomorph (f x)).mfderivToContinuousLinearEquiv (by simp)).injective).comp
      (h4 x hx)

/-- Pieces carried from a trisection are a trisection. -/
theorem IsCarried.isTrisection {o : Manifold.Orientation (𝓡 4) M} {T' : Fin 3 → Set M}
    (h : IsCarried o T T') (hT : IsTrisection g k T) : IsTrisection g k T' := by
  obtain ⟨F, -, e⟩ := h
  rw [show T' = fun c => F '' T c from funext fun c => (e c).symm]
  exact hT.image F

end HandleCalculus

end
