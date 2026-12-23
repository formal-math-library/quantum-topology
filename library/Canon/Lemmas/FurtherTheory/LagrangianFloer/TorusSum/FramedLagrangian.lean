/-
The framed Lagrangian of a handlebody and the compression body.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TorusSum.FirstGenerators
import Canon.Lemmas.FurtherNotions.SkeinFloer.FramedPair

/-!
# The framed Lagrangian and the compression body

The connected sum of a handlebody with half of a thickened torus is a compression body `U#`.  The
framed Lagrangian of the handlebody consists of the representations of the punctured surface that
factor through the group of `U#` without the line over the puncture.

## Main results

* `FurtherTheory.LagrangianFloer.TorusSum.classOf_mem_framedLagrangian_iff`
-/

open FarTopology.SkeinFloer Set Topology
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.LagrangianFloer.TorusSum

universe u

variable {Y : Type u} [TopologicalSpace Y] [T1Space Y] {b : ℂ × ℝ → Y} {U V : Set Y} {J : Set ℝ}
  {ε : ℝ}

/-- `FurtherTheory.LagrangianFloer.framedLagrangian` consists of the classes of the twisted
representations that factor through the group of the compression body.  Here `V` is the boundary of
`U`, `b` is a ball around the point of `V` at which a thickened torus is attached, and the standard
generators `φ` of the group of `V` and the first standard generators `e` of the group of the
punctured sum are given by the same loops. -/
theorem classOf_mem_framedLagrangian_iff (hb : IsOpenEmbedding b) (hV : ∀ x, b x ∈ V ↔ x.2 = 0)
    (hJ : IsHalf ε J) (hU : ∀ x, b x ∈ U ↔ 0 ≤ ε * x.2) (hVU : V ⊆ U)
    [PathConnectedSpace ↥(V \ {b 0})] [PathConnectedSpace ↥(U \ {b 0})] {y : ↥(V \ {b 0})} {g : ℕ}
    (φ : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) ≃*
      FundamentalGroup V ⟨y, y.2.1⟩)
    (e : FreeGroup (Fin (g + 1) ⊕ Fin (g + 1)) ≃* FundamentalGroup
      (part b V {1 / 2}) (inclusion b V {1 / 2} y))
    (h : ∀ s, ∃ c : FundamentalGroup _ y, inclusionMap sdiff_subset y c = φ (.of s) ∧
      FundamentalGroup.map (inclusion b V {1 / 2}) y c = e (.of (s.map Fin.castSucc Fin.castSucc)))
    (ρ : TwistedRep e) :
    FurtherNotions.classOf e ρ ∈ framedLagrangian hVU ⟨y, y.2.1⟩ φ ↔
      ∃ σ : FundamentalGroup (part b U J) _ →* SL(2, ℂ), ρ.1 = σ.comp
        (inclusionMap (part_mono b hVU (singleton_subset_iff.2 hJ.half_mem)) _) :=
  (FurtherNotions.classOf_mem_framedLagrangian_iff e hVU ⟨y, y.2.1⟩ φ ρ).trans
    (exists_eq_comp_iff_values hb hV hJ hU hVU h ρ.1).symm

end FurtherTheory.LagrangianFloer.TorusSum

end
