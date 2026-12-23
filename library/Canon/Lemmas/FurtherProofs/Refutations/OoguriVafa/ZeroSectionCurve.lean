/-
Closed holomorphic curves in the zero section of the resolved conifold.
-/
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.SphereCurve
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldStructures

/-!
# Curves in the zero section

A curve in the zero section is a map to the unit sphere of `ℝ³`.  If it is holomorphic, closed and
injective, then it is an immersion with image the whole zero section.

## Main results

* `FurtherProofs.OoguriVafa.mvfderiv_curveDeriv`: the derivative of the map to the sphere.
* `FurtherProofs.OoguriVafa.injective_curveDeriv`, `FurtherProofs.OoguriVafa.range_fst_eq`:
  injective holomorphic curves are immersions onto the sphere.
-/

open Function Set SkeinCount ConifoldTransition
open scoped Manifold ContDiff Matrix

noncomputable section

namespace FurtherProofs.OoguriVafa

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {e : X → Coord}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {u : S → X}

/-- The derivative of a curve in the zero section, in the coordinates. -/
theorem mvfderiv_curveDeriv (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e)
    (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (hz : ∀ p, e (u p) ∈ zeroSection) (p : S)
    (v : EuclideanSpace ℝ (Fin 2)) : mvfderiv 𝓘(ℝ, E) e (u p) (curveDeriv (E := E) u p v) =
      (mvfderiv (𝓡∂ 2) (fun q => (e (u q)).1) p v, 0) := by
  have h1 := ((he (u p)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    ((hs p).mdifferentiableAt (by simp)).hasMFDerivAt
  refine Prod.ext ?_ ?_
  · exact (DFunLike.congr_fun ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ)
      (Fin 2 → Fin 2 → ℂ)).hasFDerivAt.hasMFDerivAt.comp p h1).mfderiv v).symm
  · have h2 := ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ)
      (Fin 2 → Fin 2 → ℂ)).hasFDerivAt.hasMFDerivAt.comp p h1).mfderiv
    have h3 : (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → Fin 2 → ℂ)) ∘ e ∘ u = fun _ => 0 :=
      funext fun q => (hz q).2
    rw [h3, mfderiv_const] at h2
    exact (DFunLike.congr_fun h2 v).symm

variable (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e)
  (hJ : ∀ x v, mvfderiv 𝓘(ℝ, E) e x (J x v) = complexStructure (e x) (mvfderiv 𝓘(ℝ, E) e x v))
  (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
  (hu : ∀ p v, curveDeriv u p (turn v) = structureAt J (u p) (curveDeriv u p v))
  (hz : ∀ p, e (u p) ∈ zeroSection)

include he hJ hs hu hz in
/-- A holomorphic curve in the zero section is a holomorphic map to the sphere. -/
theorem mvfderiv_fst_turn (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
    mvfderiv (𝓡∂ 2) (fun q => (e (u q)).1) p (turn v) =
      (e (u p)).1 ⨯₃ mvfderiv (𝓡∂ 2) (fun q => (e (u q)).1) p v := by
  have h1 := mvfderiv_curveDeriv he hs hz p (turn v)
  have h2 := mvfderiv_curveDeriv he hs hz p v
  rw [hu] at h1
  exact congrArg Prod.fst (h1.symm.trans ((hJ (u p) (curveDeriv (E := E) u p v)).trans
    (congrArg (complexStructure (e (u p))) h2)))

variable [BorderedRiemannSurface S] (hS : (𝓡∂ 2).boundary S = ∅) (he' : Injective e)
  (hi : Injective u)

include he hJ hs hu hz hS he' hi in
/-- An injective closed holomorphic curve in the zero section is an immersion. -/
theorem injective_mvfderiv_fst (p : S) :
    Injective (mvfderiv (𝓡∂ 2) (fun q => (e (u q)).1) p) := by
  exact injective_mvfderiv_of_cross (n := fun q => (e (u q)).1) hS
    (contDiff_fst.contMDiff.comp (he.comp hs)) (fun q => (hz q).1.1)
    (mvfderiv_fst_turn he hJ hs hu hz)
    (fun q q' h => hi (he' (Prod.ext h ((hz q).2.trans (hz q').2.symm)))) p

include he hJ hs hu hz hS he' hi in
/-- An injective closed holomorphic curve in the zero section is an immersion. -/
theorem injective_curveDeriv (p : S) : Injective (curveDeriv (E := E) u p) := fun v v' h => by
  have h1 := (mvfderiv_curveDeriv he hs hz p v).symm.trans
    ((congrArg (mvfderiv 𝓘(ℝ, E) e (u p)) h).trans (mvfderiv_curveDeriv he hs hz p v'))
  exact injective_mvfderiv_fst he hJ hs hu hz hS he' hi p (congrArg Prod.fst h1)

include he hJ hs hu hz hS he' hi in
/-- An injective closed holomorphic curve in the zero section is onto. -/
theorem range_fst_eq [CompactSpace S] [Nonempty S] :
    range (fun q => (e (u q)).1) = {a | a ⬝ᵥ a = 1} :=
  range_eq_sphere hS (contDiff_fst.contMDiff.comp (he.comp hs)) (fun q => (hz q).1.1)
    (injective_mvfderiv_fst he hJ hs hu hz hS he' hi)

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
