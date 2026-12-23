/-
Every class has products in the 4-manifold of a surgery presentation.
-/
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.Main
import Canon.Lemmas.Kirby.PositiveCores.Reorient
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Existence.Proofs.Structures
import Canon.Lemmas.FurtherNotions.SpinSurface.Proofs.BoundaryMap

/-!
# Existence of the products of formula (27)

A closed connected oriented 3-manifold is the boundary of the 4-manifold of a surgery.  Complex spin
structures extend over it, and so do coboundaries of classes with values in `ℂ/aℤ`, as complex
relative classes.

## Main results

* `FurtherNotions.QuadraticCorrection.exists_isTwoHandlebody`: the 4-manifold.
* `FurtherNotions.QuadraticCorrection.exists_hasSurgeryProducts`: its products.
-/

open Metric AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.QuadraticCorrection

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  (o : Manifold.Orientation (𝓡 3) M) (σ : SmoothEulerStructure (𝓡 3) M)

/-- **Every closed connected oriented 3-manifold bounds the 4-manifold of a surgery**, over which a
given complex spin structure extends, and so do the coboundaries of all classes. -/
theorem exists_isTwoHandlebody :
    ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (W : Type)
      (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
      (oW : Manifold.Orientation (𝓡∂ 4) W) (j : C(M, W)) (S : FloerAnalysis.AlmostComplexPair oW),
      Kirby.IsTwoHandlebody L W oW ∧ o.IsBoundary j oW ∧ FloerAnalysis.RestrictsTo (-o) j S.spinC σ ∧
        ∀ {a : ℂ} (u : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples a) 1),
          ∃ x, IsConnectingLift j u x := by
  obtain ⟨n, L, T, g, _, _, hp⟩ :=
    CGP.IsQuadraticLinkingValue.exists_isPresentation_of_manifold o σ 0
  let L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n :=
    ⟨L, fun i => (T.corePair i).sphereLinkingNumber 0 1⟩
  have hg : Kirby.IsSurgeryExterior L' T M o g := hp.1.1.isSurgeryExterior fun _ => rfl
  obtain ⟨W, _, _, _, _, _, oW, φ, b, η, j, hd, hjs, hj⟩ :=
    SpinSurface.exists_twoHandlebodyData_isBoundaryMap hg
  lift j to C(M, W) using hjs.continuous
  have hW : Kirby.IsTwoHandlebody L' W oW := ⟨inferInstance, T, fun _ => rfl, φ, b, η, hd⟩
  have := SpinSurface.simplyConnectedSpace hd
  obtain ⟨S, hS⟩ := exists_restrictsTo hW hj.1 hjs σ
  exact ⟨n, L', W, _, ‹_›, ‹_›, _, ‹_›, oW, j, S, hW, hj.1, hS,
    fun u => exists_connectingLift oW hj.1.2.1 hj.1.2.2.1 u⟩

/-- **Every class has products.** -/
theorem exists_hasSurgeryProducts {a : ℂ}
    (u : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples a) 1) :
    ∃ p r : ℂ, HasSurgeryProducts o σ u p r := by
  obtain ⟨n, L, W, _, _, _, _, _, oW, j, S, hW, hj, hS, h⟩ := exists_isTwoHandlebody o σ
  obtain ⟨x, hx⟩ := h u
  obtain ⟨c, hc, -⟩ := S.existsUnique_isChernClass
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_halfSpace oW
  exact ⟨_, _, n, L, W, _, _, _, oW, j, S, c, x, z, hW, hj, hS, hc, hx, hz, rfl, rfl⟩

end FurtherNotions.QuadraticCorrection

end
