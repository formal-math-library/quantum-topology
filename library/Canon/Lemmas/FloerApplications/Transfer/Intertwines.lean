/-
Paths of structures intertwined by a diffeomorphism of open sets.
-/
import Canon.Lemmas.FloerAnalysis.Stab.PushPath
import Canon.Lemmas.HeegaardFloer.ModuliTransport

/-!
# Intertwined paths of structures

A diffeomorphism `Φ` of an open subset of `X` onto an open subset of `X'` intertwines a path of
structures on `X` and one on `X'` if on the domain its derivative carries the first to the second.

## Main definitions and results

* `FarFloer.Transfer.IntertwinesOn Φ J J'`: on the domain the derivative carries `J` to `J'`.
* `FarFloer.Transfer.intertwinesOn_pushPath`: a path and the path that it is carried to.
* `FarFloer.Transfer.IntertwinesOn.symm`: the inverse intertwines backwards.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer

noncomputable section

namespace FarFloer.Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X X' : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [TopologicalSpace X'] [ChartedSpace E X']
  {Φ : OpenPartialHomeomorph X X'} {J : EndomorphismPath 𝓘(ℝ, E) X}
  {J' : EndomorphismPath 𝓘(ℝ, E) X'}

/-- On the domain of the partial homeomorphism its derivative carries `J` to `J'`. -/
def IntertwinesOn (Φ : OpenPartialHomeomorph X X') (J : EndomorphismPath 𝓘(ℝ, E) X)
    (J' : EndomorphismPath 𝓘(ℝ, E) X') : Prop :=
  ∀ s, ∀ x ∈ Φ.source, ∀ v : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x (J s x v) =
    J' s (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x v)

/-- A path and the path that a diffeomorphism carries it to are intertwined. -/
theorem intertwinesOn_pushPath (hΦ : Φ.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E))
    (c : EndomorphismPath 𝓘(ℝ, E) X') :
    IntertwinesOn Φ J (FloerAnalysis.Stab.pushPath Φ c J) :=
  fun s _ hx v => FloerAnalysis.Stab.mfderiv_apply_pushPath hΦ s hx v

/-- The inverse intertwines the paths backwards. -/
theorem IntertwinesOn.symm (h : IntertwinesOn Φ J J') (hΦ : Φ.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E)) :
    IntertwinesOn Φ.symm J' J := by
  intro s y hy v
  have hyt : y ∈ Φ.target := hy
  apply hΦ.mfderiv_injective (Φ.map_target hyt)
  have key : ∀ w, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (Φ.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm y w) = w :=
    fun w => ContinuousLinearMap.ext_iff.1 (hΦ.comp_symm_deriv hyt) w
  have hJ : ∀ a b : X', a = b → ∀ w : E, J' s a w = J' s b w := by
    rintro a b rfl w
    rfl
  refine (key _).trans (((h s _ (Φ.map_target hyt) _).trans ?_).symm)
  exact (congrArg (J' s (Φ (Φ.symm y))) (key v)).trans (hJ _ _ (Φ.right_inv hyt) v)

end FarFloer.Transfer
