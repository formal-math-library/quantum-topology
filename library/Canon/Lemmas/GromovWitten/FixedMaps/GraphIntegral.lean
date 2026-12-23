/-
Integration over the moduli of the stable curves at the vertices of a graph.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.Integral
import Canon.Lemmas.GromovWitten.Mumford.EvenRing

/-!
# Integration over the curves at the vertices of a graph

The vertices of the graph of a fixed stable map lie over `0` or over `∞`, and the vertices of either
kind are numbered.

## Main definitions

* `GromovWitten.FixedMaps.graphIntegral`: the integral over the product of the moduli spaces.
-/

open AlgebraicTopology FurtherTheory FurtherNotions StableNodalCurve

noncomputable section

namespace GromovWitten.FixedMaps

variable {a b : ℕ} (g n : Fin a ⊕ Fin b → ℕ)

/-- **Integration over a product of Deligne–Mumford spaces**, one for each vertex of a graph: the
integral of a cross product of classes is the product of their integrals. -/
def graphIntegral : ComplexCohomology (∀ v, Moduli (g v) (n v)) →ₗ[ℂ] ℂ :=
  CurveGraph.integral finSumFinEquiv.symm g n

/-- The integral of a cross product of even classes, the vertices having one numbering. -/
theorem graphIntegral_prod (x : ∀ v, evenRing (Moduli (g v) (n v))) :
    graphIntegral g n (∏ v, evenPullback ⟨fun y => y v, continuous_apply v⟩ (x v) :
        evenRing (∀ v, Moduli (g v) (n v))).1 =
      DeligneMumford.productIntegral (fun i => g (finSumFinEquiv.symm i))
        (fun i => n (finSumFinEquiv.symm i)) (∏ i, evenPullback ⟨fun y => y i, continuous_apply i⟩
          (x (finSumFinEquiv.symm i)) : evenRing (∀ i, Moduli (g (finSumFinEquiv.symm i))
            (n (finSumFinEquiv.symm i)))).1 := by
  rw [graphIntegral, CurveGraph.integral, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    ← coe_evenPullback, map_prod, ← finSumFinEquiv.symm.prod_comp]
  refine congrArg (DeligneMumford.productIntegral _ _) (congrArg Subtype.val
    (Finset.prod_congr rfl fun i _ => Subtype.ext ?_))
  rw [coe_evenPullback, coe_evenPullback, coe_evenPullback, ComplexCohomology.pullback,
    ComplexCohomology.pullback, singularCohomologyRingMap_map, ComplexCohomology.pullback]
  refine congrArg (singularCohomologyRingMap ℂ · _) (ContinuousMap.ext fun y => ?_)
  exact Equiv.piCongrLeft_apply_apply (fun v => Moduli (g v) (n v)) finSumFinEquiv.symm y i

end GromovWitten.FixedMaps
