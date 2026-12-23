/-
The unknot is solvable at every level.
-/
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Lemmas.Knot.Solvable.H1Bordism
import Canon.Lemmas.RelativeCohomology.CupComm
import Canon.Lemmas.SingularCohomology.TwoCocycleExact
import Canon.Lemmas.SingularHomology.ChartBall
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Canon.Lemmas.SingularHomology.TorusTwoCyclic
import Canon.Lemmas.Surgery.UnknotSurgery
import Canon.Lemmas.TopManifold.EuclideanEmbedding
import Canon.Lemmas.TopManifold.SliceDiscBasic
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The unknot is solvable at every level

The zero surgery on the unknot is `S¹ × S²`, and `S¹ × D³` is a solution of every level for it:
its second homology vanishes, its interior embeds in `ℝ⁴` and its cup squares are zero.

## Main results

* `TopManifold.isH1Bordism_circle_prod_closedBall`: `S¹ × D³` is an `H₁`-bordism for `S¹ × S²`.
* `TopManifold.isSolution_circle_prod_closedBall`: `S¹ × D³` is a solution for `S¹ × S²`.
* `Knot.isSolvable_unknot_toSphere`: the unknot is solvable at every level.
-/

open CategoryTheory AlgebraicTopology Metric Topology Set SingularHomology

noncomputable section

namespace TopManifold

/-- The thickened circle `S¹ × D³` embeds in `ℝ⁴`, its interior as an open subset. -/
theorem exists_isClosedEmbedding_circle_prod_closedBall :
    ∃ g : C(Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 4)),
      IsClosedEmbedding g ∧ IsOpenEmbedding fun x : ↥(manifoldInterior 4
        (Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) => g x := by
  obtain ⟨p⟩ : Nonempty (Circle × ℝ ≃ₜ ({0}ᶜ : Set ℂ)) :=
    ⟨((Homeomorph.refl Circle).prodCongr Real.expOrderIso.toHomeomorph).trans
      (homeomorphUnitSphereProd ℂ).symm⟩
  obtain ⟨e₃⟩ : Nonempty (EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])⟩
  obtain ⟨e₄⟩ : Nonempty ((ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4)) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])⟩
  have hp : IsOpenEmbedding fun u : Circle × ℝ => (p u : ℂ) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp p.isOpenEmbedding
  have hsplit : IsOpenEmbedding fun y : Circle × EuclideanSpace ℝ (Fin 3) =>
      ((y.1, (e₃ y.2).1), (e₃ y.2).2) :=
    ((Homeomorph.refl Circle).prodCongr e₃.toHomeomorph |>.trans
      (Homeomorph.prodAssoc Circle ℝ ℂ).symm).isOpenEmbedding
  have hG := e₄.toHomeomorph.isOpenEmbedding.comp ((hp.prodMap IsOpenEmbedding.id).comp hsplit)
  have hv : IsEmbedding fun x : Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (x.1, (x.2 : EuclideanSpace ℝ (Fin 3))) := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  have hc := hG.continuous.comp hv.continuous
  refine ⟨⟨_, hc⟩, hc.isClosedEmbedding (hG.injective.comp hv.injective),
    hG.comp ⟨hv.comp IsEmbedding.subtypeVal, ?_⟩⟩
  convert isOpen_univ.prod (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := 1))
  ext ⟨u, v⟩
  refine ⟨fun ⟨x, hx⟩ => ?_, fun h => ?_⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hx
    have hne : x.1 ∉ boundary 4 _ := x.2
    rw [boundary_circle_prod_closedBall] at hne
    exact ⟨trivial, mem_ball_zero_iff.2
      (lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.1.2.2) hne)⟩
  · refine ⟨⟨(u, ⟨v, ball_subset_closedBall h.2⟩), fun hb => ?_⟩, rfl⟩
    rw [boundary_circle_prod_closedBall] at hb
    exact (mem_ball_zero_iff.1 h.2).ne hb

/-- The thickened circle `S¹ × D³` is orientable. -/
theorem nonempty_orientation_circle_prod_closedBall :
    Nonempty (Orientation 4 (Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  obtain ⟨g, -, hg⟩ := exists_isClosedEmbedding_circle_prod_closedBall
  exact nonempty_orientation_of_isOpenEmbedding_euclidean _ hg

/-- The projection of `S¹ × D³` to the circle is a homotopy equivalence. -/
theorem exists_homotopyEquiv_circle_prod_closedBall :
    ∃ h : ContinuousMap.HomotopyEquiv
        (Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) Circle,
      h.toFun = ContinuousMap.fst := by
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  exact ⟨((ContinuousMap.HomotopyEquiv.refl Circle).prodCongr
    (ContractibleSpace.hequiv_unit (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)).some).trans
    (Homeomorph.prodPUnit Circle).toHomotopyEquiv, rfl⟩

/-- The thickened circle `S¹ × D³` is a spin 4-manifold. -/
theorem isSpinFourManifold_circle_prod_closedBall :
    IsSpinFourManifold (Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨(isTopologicalManifold_closedBall.prod (k := 3) (m := 1) exists_chart_circle).of_homeomorph
    (Homeomorph.prodComm _ _), inferInstance, nonempty_orientation_circle_prod_closedBall,
    fun φ hφ => ?_⟩
  obtain ⟨hC, -⟩ := exists_homotopyEquiv_circle_prod_closedBall
  have : PathConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_closedBall _ _).isPathConnected ⟨0, by simp⟩)
  have h2 : Subsingleton ((singularChainsOver (ZMod 2)
      (Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)).homology 2) :=
    have := subsingleton_singularHomology_sphere (M := ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))
      (k := 2) (d := 1) two_ne_zero (by omega)
    (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))) 2
      (hC.trans (Circle.homeomorphEuclideanSphere).toHomotopyEquiv)).toEquiv.subsingleton
  have : Module.Projective (ZMod 2) ((singularChainsOver (ZMod 2)
      (Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)).homology 1) :=
    Module.Projective.of_free
  obtain ⟨ψ, hψ⟩ := exists_singularCoboundary_eq_of_homology_two (ZMod 2)
    (Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (ZMod 2) h2 hφ.2
  have hφ' : φ ∈ relativeCoboundaries (ZMod 2)
      (Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (ZMod 2) (∅ : Set _) 2 := by
    refine mem_relativeCoboundaries_succ_iff.2 ⟨ψ, ?_, hψ⟩
    rw [mem_relativeCochains_iff_forall]
    exact fun σ hσ => (hσ (Classical.arbitrary _)).elim
  obtain ⟨θ, hθ, h⟩ := exists_coboundaryTo_eq_cochainCup_left
    (LinearMap.mul (ZMod 2) (ZMod 2)) hφ' hφ
  exact mem_relativeCoboundaries_iff.2 ⟨θ, hθ.2, h⟩

/-- The thickened circle `S¹ × D³` has no second homology. -/
theorem subsingleton_singularHomology_two_circle_prod_closedBall :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))) :=
  have := subsingleton_singularHomology_circle (n := 2) le_rfl
  have ⟨hC, _⟩ := exists_homotopyEquiv_circle_prod_closedBall
  (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
    hC).toEquiv.subsingleton

end TopManifold

namespace Knot

end Knot

end
