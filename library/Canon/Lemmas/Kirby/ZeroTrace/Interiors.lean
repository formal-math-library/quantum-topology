/-
The interiors of the 0-traces of a knot.
-/
import Canon.Lemmas.Goldman.Loops.SmoothPush
import Canon.Lemmas.Kirby.ZeroTrace.Gluing
import Canon.Lemmas.Kirby.ZeroTrace.Homeomorph

/-!
# The interiors of the 0-traces of a knot

The relation `Kirby.IsZeroTrace` asks only continuity at the corner of the handle, which lies on the
boundary.  So all manifolds in the relation to one knot, among them the one with a smooth corner,
have the same interior, and each of them embeds in the interior of the other.

## Main result

* `Kirby.IsZeroTrace.exists_embedding`.
-/

open Function Set
open scoped Manifold ContDiff

namespace Kirby

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {o : Manifold.Orientation (𝓡∂ 4) W}
  {W' : Type} [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W']
  [IsManifold (𝓡∂ 4) ∞ W'] {o' : Manifold.Orientation (𝓡∂ 4) W'}

/-- **The 0-traces of a knot have the same interior**, and each of them embeds in the interior of
the other, with orientations. -/
theorem IsZeroTrace.exists_embedding (h : IsZeroTrace K W o) (h' : IsZeroTrace K W' o') :
    (∃ Ψ : W ≃ₜ W', ∀ x, (𝓡∂ 4).IsInteriorPoint x →
      IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ Ψ x ∧ o.PreservesAt o' Ψ x) ∧
    ∃ f : W → W', ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ f ∧ Injective f ∧
      ∀ x, (𝓡∂ 4).IsInteriorPoint (f x) ∧ Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) f x) ∧
        o.PreservesAt o' f x := by
  obtain ⟨-, T, hT, φ, g, η, hd⟩ := h
  obtain ⟨Ψ, hΨ⟩ := (isZeroTrace_iff_homeomorph hT hd).1 h'
  let G : TraceGluing T W := ⟨φ, g, η, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1⟩
  have := G.compactSpace
  have := G.t2Space
  have h1 : ∀ x, (𝓡∂ 4).IsInteriorPoint x →
      IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ Ψ x ∧ o.PreservesAt o' Ψ x := by
    refine fun x hx => hΨ x ?_
    rintro ⟨_, ⟨_, ⟨⟨s, b⟩, ⟨-, hb⟩, rfl⟩, rfl⟩, rfl⟩
    have hb' : ‖b‖ = 1 := mem_sphere_zero_iff_norm.1 hb
    have h2 : g (T 0 (s, b)) = G.handle ((Circle.exp s : ℂ), b) := by
      rw [← tubePoint_exp]
      exact G.ball_tubePoint hb'.le
    exact ((𝓡∂ 4).disjoint_interior_boundary (M := W)).notMem_of_mem_left hx
      (h2 ▸ G.handle_mem_boundary (Circle.exp s).norm_coe.le hb')
  obtain ⟨ψ, hψ, hψ0, hψi, hψC⟩ := Manifold.exists_inward_push (I := 𝓡∂ 4) (M := W) isCompact_univ
  have h3 : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (ψ 1) := hψ.comp (contMDiff_const.prodMk contMDiff_id)
  have h4 : ∀ x, (𝓡∂ 4).IsInteriorPoint (ψ 1 x) := fun x => hψC 1 one_pos x (mem_univ x)
  have h5 : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (Ψ ∘ ψ 1) := fun x =>
    (h1 _ (h4 x)).1.contMDiffAt.comp x (h3 x)
  have h6 : ∀ x, Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (ψ 1) x) := fun x =>
    have h := (hψi 1).2.1 x
    ⟨h, (LinearMap.injective_iff_surjective (f := (show EuclideanSpace ℝ (Fin 4) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 4) from (mfderiv (𝓡∂ 4) (𝓡∂ 4) (ψ 1) x).toLinearMap))).1 h⟩
  refine ⟨⟨Ψ, h1⟩, Ψ ∘ ψ 1, h5, Ψ.injective.comp (hψi 1).1, fun x =>
    ⟨((h1 _ (h4 x)).1.isInteriorPoint_iff (by simp)).1 (h4 x), ?_, ?_⟩⟩
  · rw [mfderiv_comp x ((h1 _ (h4 x)).1.contMDiffAt.mdifferentiableAt (by simp))
      (h3.mdifferentiableAt (by simp))]
    exact ((h1 _ (h4 x)).1.mfderivToContinuousLinearEquiv (by simp)).bijective.comp (h6 x)
  · exact (h1 _ (h4 x)).2.comp
      (o.preservesAt_of_smoothFamily hψ hψ0 (fun u => (hψi u).2.1) 1 x)
      ((h1 _ (h4 x)).1.contMDiffAt.mdifferentiableAt (by simp)) (h3.mdifferentiableAt (by simp))

end Kirby
