/-
Two 0-traces of a knot differ at most at the corner.
-/
import Canon.Lemmas.Kirby.ZeroTrace.Homeomorph
import Canon.Lemmas.Kirby.ZeroTrace.SphereEmbedding
import Canon.Lemmas.TopManifold.Boundary

/-!
# The corner of a 0-trace does not matter for embeddings

The relation `Kirby.IsZeroTrace` asks of the corner of the handle only that it is rounded
continuously.  The corner lies on the boundary, so two manifolds in the relation to one knot, for
example any of them and the one with a smooth corner, have the same interior, and each of them
embeds where the other does.

## Main results

* `Kirby.IsZeroTrace.exists_homeomorph_interior`: two 0-traces of a knot are homeomorphic by a map
  that is an oriented diffeomorphism of their interiors.
* `Kirby.IsZeroTrace.exists_isSmoothEmbedding_iff`: they embed in the same manifolds.
-/

open Set Metric Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Kirby

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {o : Manifold.Orientation (𝓡∂ 4) X}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o' : Manifold.Orientation (𝓡∂ 4) W}

/-- The torus of the corner lies on the boundary. -/
theorem TraceGluing.ball_mem_boundary {T : Knot.Tube K} (G : TraceGluing T X)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ Subtype.val '' T.boundaryTorus 0) :
    G.ball p ∈ (𝓡∂ 4).boundary X := by
  obtain ⟨_, ⟨⟨t, b⟩, hb, rfl⟩, rfl⟩ := hp
  have hb : ‖b‖ = 1 := by simpa using hb
  have := G.ball_tubePoint (a := Circle.exp t) hb.le
  rw [tubePoint_exp] at this
  rw [this]
  exact G.handle_mem_boundary (Circle.norm_coe _).le hb

/-- **Two 0-traces of a knot have the same interior**: they are homeomorphic by a map that is an
orientation preserving local diffeomorphism at every interior point. -/
theorem IsZeroTrace.exists_homeomorph_interior (h : IsZeroTrace K X o) (h' : IsZeroTrace K W o') :
    ∃ Ψ : X ≃ₜ W, ∀ x, (𝓡∂ 4).IsInteriorPoint x →
      (𝓡∂ 4).IsInteriorPoint (Ψ x) ∧ IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ Ψ x ∧
        o.PreservesAt o' Ψ x := by
  obtain ⟨-, T, hT, φ, g, η, hd⟩ := id h
  obtain ⟨Ψ, hΨ⟩ := (isZeroTrace_iff_homeomorph hT hd).1 h'
  refine ⟨Ψ, fun x hx => ⟨?_, hΨ x ?_⟩⟩
  · rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at hx ⊢
    intro hb
    have h1 : Ψ x ∈ TopManifold.boundary 4 W := by
      rw [TopManifold.boundary_eq_modelBoundary]; exact hb
    rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding Ψ.isOpenEmbedding,
      TopManifold.boundary_eq_modelBoundary] at h1
    exact hx h1
  · rintro ⟨p, hp, rfl⟩
    have := TraceGluing.ball_mem_boundary ⟨φ, g, η, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1⟩ hp
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hx this

section Embedding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]

/-- An embedding of one 0-trace of a knot gives an embedding of every other one. -/
theorem IsZeroTrace.exists_isSmoothEmbedding (h : IsZeroTrace K X o) (h' : IsZeroTrace K W o')
    (hE : 4 ≤ Module.finrank ℝ E) {f : W → N}
    (hf : Manifold.IsSmoothEmbedding (𝓡∂ 4) 𝓘(ℝ, E) ∞ f) :
    ∃ f : X → N, Manifold.IsSmoothEmbedding (𝓡∂ 4) 𝓘(ℝ, E) ∞ f := by
  obtain ⟨T, -, ⟨G⟩⟩ := h.exists_traceGluing
  have := G.compactSpace
  have := G.t2Space
  obtain ⟨Ψ, hΨ⟩ := h.exists_homeomorph_interior h'
  obtain ⟨φ, hφ, -, hφi, hφC⟩ :=
    Manifold.exists_inward_push (I := 𝓡∂ 4) (M := X) isCompact_univ
  have hint : ∀ x, (𝓡∂ 4).IsInteriorPoint (φ 1 x) := fun x => hφC 1 one_pos x (mem_univ x)
  have hφ1 : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (φ 1) := hφ.comp (contMDiff_const.prodMk contMDiff_id)
  have hs : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (Ψ ∘ φ 1) := fun x =>
    (hΨ _ (hint x)).2.1.contMDiffAt.comp x (hφ1 x)
  refine ⟨f ∘ Ψ ∘ φ 1, Manifold.HalfSpace.isSmoothEmbedding_of_injective_mfderiv hE
    (hf.contMDiff.comp hs)
    (hf.isEmbedding.injective.comp (Ψ.injective.comp (hφi 1).1)) fun x => ?_⟩
  rw [mfderiv_comp x (hf.contMDiff.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)),
    mfderiv_comp x ((hΨ _ (hint x)).2.1.contMDiffAt.mdifferentiableAt (by simp))
      (hφ1.mdifferentiableAt (by simp))]
  exact (Manifold.IsImmersionAt.mfderiv_injective (by simp)
    (hf.isImmersion.isImmersionAt _)).comp
    (((hΨ _ (hint x)).2.1.mfderivToContinuousLinearEquiv (by simp)).injective.comp ((hφi 1).2.1 x))

/-- **Two 0-traces of a knot embed in the same manifolds** without boundary. -/
theorem IsZeroTrace.exists_isSmoothEmbedding_iff (h : IsZeroTrace K X o)
    (h' : IsZeroTrace K W o') (hE : 4 ≤ Module.finrank ℝ E) :
    (∃ f : X → N, Manifold.IsSmoothEmbedding (𝓡∂ 4) 𝓘(ℝ, E) ∞ f) ↔
      ∃ f : W → N, Manifold.IsSmoothEmbedding (𝓡∂ 4) 𝓘(ℝ, E) ∞ f :=
  ⟨fun ⟨_, hf⟩ => h'.exists_isSmoothEmbedding h hE hf, fun ⟨_, hf⟩ =>
    h.exists_isSmoothEmbedding h' hE hf⟩

end Embedding

end Kirby

end
