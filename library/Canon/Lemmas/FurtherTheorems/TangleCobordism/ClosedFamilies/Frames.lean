/-
Diagrams of links with other parameters.
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedFamilies.Reparam
import Canon.Lemmas.Reidemeister.PlaneLines

/-!
# The diagram of a link with other parameters

The diagram of a link gives one of every link that runs like it.

## Main definitions

* `FurtherTheorems.TangleCobordism.diagramAlong`: a plane diagram run with other parameters.
-/

open Set Diagram
open scoped Manifold ContDiff

namespace FurtherTheorems.TangleCobordism

variable {n n' : ℕ} {e : Fin n' ≃ Fin n} {φ : Fin n' → ℝ → ℝ}

section Diagram

variable (D : PlaneDiagram n) (e) (hφ : ∀ i, IsCircleReparam (φ i))
include hφ

/-- The velocity of a curve with another parameter. -/
theorem hasDerivAt_along (i : Fin n') (s : ℝ) :
    HasDerivAt (fun s => D (e i) (φ i s)) (deriv (φ i) s • deriv (D (e i)) (φ i s)) s :=
  ((D.contDiff (e i)).differentiable (by simp) _).hasDerivAt.scomp s
    ((hφ i).1.differentiable (by simp) s).hasDerivAt

/-- The curves of a plane diagram, with other numbers and run with other parameters. -/
def diagramAlong : PlaneDiagram n' where
  toFun i s := D (e i) (φ i s)
  contDiff' i := (D.contDiff (e i)).comp (hφ i).1
  periodic' i s := by simp only [(hφ i).2.1, D.periodic (e i) (φ i s)]
  deriv_ne_zero' i s := by
    rw [(hasDerivAt_along e D hφ i s).deriv]
    exact smul_ne_zero ((hφ i).2.2 s).ne' (D.deriv_ne_zero _ _)
  transversal' i j s t h hne := by
    rw [(hasDerivAt_along e D hφ i s).deriv, (hasDerivAt_along e D hφ j t).deriv]
    exact (LinearIndependent.pair_smul_smul_iff ((hφ i).2.2 s).ne'.isUnit
      ((hφ j).2.2 t).ne'.isUnit).2 (D.transversal h (mt (sameParam_equiv_iff hφ).1 hne))
  no_triple' i j k s t u h h' := by
    simpa only [sameParam_equiv_iff hφ] using D.no_triple h h'
  IsOver i s := D.IsOver (e i) (φ i s)
  isOver_periodic' i s := by rw [(hφ i).2.1, D.isOver_periodic]
  isOver_crossing' i s h := by
    obtain ⟨j, t, h1, h2⟩ := D.isOver_crossing h
    obtain ⟨t', ht'⟩ := (hφ (e.symm j)).surjective t
    refine ⟨e.symm j, t', by rw [ht', Equiv.apply_symm_apply, h1], fun h3 => h2 ?_⟩
    have h4 := (sameParam_equiv_iff (e := e) hφ).2 h3
    rwa [ht', Equiv.apply_symm_apply] at h4
  isOver_xor' i j s t h hne := D.isOver_xor h (mt (sameParam_equiv_iff hφ).1 hne)

theorem diagramAlong_apply (i : Fin n') (s : ℝ) : diagramAlong e D hφ i s = D (e i) (φ i s) := rfl

end Diagram

variable {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}

/-- The diagram of a link that runs like another one. -/
theorem isProjectionOf_diagramAlong
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {D : PlaneDiagram n}
    (hD : D.IsProjectionOf L) (h : RunsLike L' L e φ) :
    (diagramAlong e D h.isCircleReparam).IsProjectionOf L' := by
  refine ⟨fun i s => ?_, fun i j s t he hne => ?_⟩
  · rw [diagramAlong_apply, hD.1, h.apply_eq]
  · rw [h.apply_eq, h.apply_eq]
    exact hD.2 _ _ _ _ he (mt (sameParam_equiv_iff h.isCircleReparam).1 hne)

end FurtherTheorems.TangleCobordism
