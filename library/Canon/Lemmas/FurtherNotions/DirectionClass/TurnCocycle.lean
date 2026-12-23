/-
The cocycle of the turns of a map to the circle.
-/
import Canon.Lemmas.EulerStructure.DifferenceClass.SphereCocycle
import Canon.Lemmas.Manifold.CircleLattice.FirstBetti.Basic

/-!
# The cocycle of a map to the circle

## Main definitions

* `FurtherNotions.DirectionClass.turnCocycle`: the integral one-cocycle of the turns of a map `θ` to the
  unit circle.  It represents the pull-back by `θ` of the generator of the first cohomology of the
  circle.

## Main results

* `FurtherNotions.DirectionClass.singularCocycleEval_turnCocycle`: the values of the cocycle on first
  homology are those of the homomorphism of `θ`.
-/

universe u

open AlgebraicTopology SingularSimplex SpinorCocycle CategoryTheory Simplicial
open scoped Real

noncomputable section

namespace FurtherNotions.DirectionClass

/-- The integral turns of a function without zeros are a cocycle. -/
theorem singularCoboundary_factorCochain {X : Type u} [TopologicalSpace X] {c : X → ℂ}
    (hc : Continuous c) (h0 : ∀ x, c x ≠ 0) :
    singularCoboundary ℤ X ℤ 1 (factorCochain c) = 0 := by
  have : SimplyConnectedSpace (stdSimplex ℝ (Fin 2)) := simplyConnectedSpace_stdSimplex 1
  funext σ
  obtain ⟨l, hl, hle⟩ := exists_log (hc.comp (toMap σ).continuous) fun t => h0 _
  have key : ∀ i : Fin 3, (factorCochain c ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) : ℝ) =
      ((l (stdSimplex.vertex (i.succAbove 1))).im / (2 * π) -
          Complex.arg (c (toMap σ (stdSimplex.vertex (i.succAbove 1)))) / (2 * π)) -
        ((l (stdSimplex.vertex (i.succAbove 0))).im / (2 * π) -
          Complex.arg (c (toMap σ (stdSimplex.vertex (i.succAbove 0)))) / (2 * π)) := fun i => by
    have hv : ∀ m : Fin 2, stdFace i (stdSimplex.vertex m) = stdSimplex.vertex (i.succAbove m) :=
      fun m => stdSimplex.map_vertex _ _
    rw [cast_factorCochain (hc.comp (ContinuousMap.continuous _)) fun t => h0 _, toMap_δ_eq]
    simp only [ContinuousMap.comp_apply, hv]
    rw [logTurn_eq (f := c ∘ ⇑((toMap σ).comp (stdFace i))) (l := l ∘ stdFace i)
      (hl.comp (stdFace i).continuous) (fun t => hle _)]
    simp only [Function.comp_apply, hv]
    ring
  apply Int.cast_injective (α := ℝ)
  show ((∑ i : Fin 3, ((-1) ^ (i : ℕ) : ℤ) •
    factorCochain c ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) : ℤ) : ℝ) = ((0 : ℤ) : ℝ)
  simp only [Fin.sum_univ_three, smul_eq_mul, Int.cast_add, Int.cast_mul, key]
  simp only [show (0 : Fin 3).succAbove 0 = 1 by decide, show (0 : Fin 3).succAbove 1 = 2 by decide,
    show (1 : Fin 3).succAbove 0 = 0 by decide, show (1 : Fin 3).succAbove 1 = 2 by decide,
    show (2 : Fin 3).succAbove 0 = 0 by decide, show (2 : Fin 3).succAbove 1 = 1 by decide,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  push_cast
  ring

/-- The cocycle of the integral turns of a map to the circle. -/
def turnCocycle {X : Type u} [TopologicalSpace X] {θ : X → ℂ} (hθ : Continuous θ)
    (h1 : ∀ x, ‖θ x‖ = 1) : singularCocyclesB ℤ X ℤ 1 :=
  ⟨factorCochain θ, singularCoboundary_factorCochain hθ fun x h => by simpa [h] using h1 x⟩

/-- **The class of the turns**: on first homology the cocycle of the turns of a map to the circle is
the homomorphism of the map. -/
theorem singularCocycleEval_turnCocycle {X : Type} [TopologicalSpace X] {θ : X → ℂ}
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) →+ ℤ} (h : IsWindingHom θ α)
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) :
    singularCocycleEval ℤ 1 (turnCocycle h.1 h.2.1) y = α y := by
  have : SimplyConnectedSpace (stdSimplex ℝ (Fin 2)) := simplyConnectedSpace_stdSimplex 1
  refine sub_eq_zero.1 (DFunLike.congr_fun (eq_zero_of_forall_loop
    ((singularCocycleEval ℤ 1 (turnCocycle h.1 h.2.1)).toAddMonoidHom - α) fun σ hσ => ?_) y)
  obtain ⟨g, hg⟩ := exists_angle_stdSimplex ⟨fun s => θ (σ s), h.1.comp σ.continuous⟩
    fun s => h.2.1 _
  have e1 := h.2.2 σ g hσ hg
  have hc := isCycle_ofSimplex_one ℤ σ hσ.symm
  have e2 : singularCocycleEval ℤ 1 (turnCocycle h.1 h.2.1)
      (cycleClass ℤ (singularChainComplexB ℤ X) 1 (singularChainComplexB.ofSimplex ℤ 1 σ)) =
        factorCochain θ (ofMap σ) := by
    rw [cycleClass_of_isCycle ℤ 1 _ hc]
    refine (singularCocycleEval_homologyπ ℤ _ _).trans ?_
    rw [iCycles_moduleCatCyclesIso_inv ℤ 1 _ hc,
      singularChainComplexB.ofSimplex_eq_singularSimplexChain]
    exact singularChainEval_singularSimplexChain ℤ _ _
  have hl : Continuous fun t => (2 * π * g t * Complex.I : ℂ) := by fun_prop
  refine sub_eq_zero.2 (e2.trans (Int.cast_injective (α := ℝ) ?_))
  rw [e1, cast_factorCochain (h.1.comp (ContinuousMap.continuous _)) fun t =>
      norm_ne_zero_iff.1 (by rw [h.2.1]; exact one_ne_zero), toMap_ofMap,
    logTurn_eq (f := θ ∘ ⇑σ) hl fun t => (hg t).symm, hσ]
  have := Real.pi_ne_zero
  simp
  field_simp

end FurtherNotions.DirectionClass
