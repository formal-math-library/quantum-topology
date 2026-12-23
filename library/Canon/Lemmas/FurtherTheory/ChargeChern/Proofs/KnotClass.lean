/-
Every class of first homology of a closed three-manifold is the class of a knot with a tube.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Lemmas.NegativeDefiniteFilling.Proofs.LoopTube.Embedded
import Canon.Lemmas.SingularHomology.LoopChain

/-!
# Knots in every class

On a closed connected oriented three-manifold every class of first homology is the class of a knot
with a tube: a loop of the class is homotopic to a smooth and then
to an embedded one.

## Main results

* `FurtherTheory.ChargeChern.exists_knot_of_class`
-/

open scoped Manifold ContDiff
open Set Function AlgebraicTopology

noncomputable section

namespace FurtherTheory.ChargeChern

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **Every class is carried by a knot with a tube.** -/
theorem exists_knot_of_class (o : Manifold.Orientation (𝓡 3) M)
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) :
    ∃ (l : Knot.Link (𝓡 3) M 1) (_ : Knot.Tube l) (γ : C(stdSimplex ℝ (Fin 2), M)),
      (∀ s, γ s = l 0 (2 * Real.pi * (s : Fin 2 → ℝ) 1)) ∧
      cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 γ) = c := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  obtain ⟨a, rfl⟩ := Hurewicz.loopClass_surjective (coeffEquiv.{0} ℤ) x₀ c
  obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_representsLoop_self (Additive.toMul a)
  obtain ⟨δ₀, hδ₀, hℓδ₀⟩ := FloerAnalysis.LoopSurgery.exists_contMDiff_homotopic (n := 3) ℓ
  obtain ⟨δ, hδ, hδe, hδ₀δ⟩ :=
    FloerAnalysis.LoopSurgery.exists_isEmbeddedLoop_homotopic (n := 3) (by norm_num) hδ₀
  let l : Knot.Link (𝓡 3) M 1 :=
    { toFun := fun _ t => δ (Circle.exp t)
      contMDiff' := fun _ => hδ.comp contMDiff_circleExp
      periodic' := fun _ t => congrArg δ (Circle.exp_add_two_pi t)
      mfderiv_ne_zero' := fun _ t h => one_ne_zero (α := ℝ)
        (hδe.2 t ((DFunLike.congr_fun h (1 : ℝ)).trans (map_zero _).symm) : (1 : ℝ) = 0)
      injective' := fun i j s t h => ⟨Subsingleton.elim i j, by
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hδe.1 h)
        exact ⟨m, by rw [hm]; ring⟩⟩ }
  obtain ⟨V, -⟩ := l.exists_tube_subset_of_compactSpace o isOpen_univ (subset_univ _)
  refine ⟨l, V, δ.comp Circle.loopSimplex, fun s => ?_, ?_⟩
  · exact congrArg δ (Circle.loopSimplex_apply s)
  · rw [← ofMul_toMul a, ← cycleClass_loopChain hℓ, symm_loopChain]
    exact (Circle.cycleClass_comp_loopSimplex_eq_of_homotopic ℤ (hℓδ₀.trans hδ₀δ)).symm

end FurtherTheory.ChargeChern
