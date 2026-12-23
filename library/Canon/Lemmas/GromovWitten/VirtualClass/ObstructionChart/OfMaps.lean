/-
Charts of the obstruction theory of stable maps at the fixed maps.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.Examples.GenericFibre
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Atlas
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Basic

/-!
# Charts of the obstruction theory of the maps

The curves at the vertices of a numbered graph give the stable maps to the sphere that a torus fixes
and that have this graph.  The obstruction theory of a map `f` from a curve `C` consists of
`H⁰(C, f^*T)` and `H¹(C, f^*T)` for the tangent bundle `T` of the sphere, and of the deformations
and automorphisms of `C`.  A chart at the fixed maps belongs to it when its bundles of deformations
and obstructions have the same Euler classes.

## Main definitions

* `GromovWitten.FixedMaps.GraphObstructionChart`: the charts at the fixed maps with a graph.
* `GromovWitten.FixedMaps.GraphObstructionChart.IsOfMaps`: those of the obstruction theory.
-/

open AlgebraicTopology Polynomial Set StableMappingClass StableMappingClass.Moduli
open StableMappingClass.Recon GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] nonzeroSeqAction

variable {g d a b e : ℕ}

/-- The fixed maps with a given graph. -/
def smallGraphMap (hd : 0 < d) (Γ : FixedGraph g d 0 a b e) :
    C(SideModuli Γ .inl × SideModuli Γ .inr, StableMap.SmallModuli g 0 d) :=
  (graphMap hd Γ).comp ⟨fun y v => match v with
    | .inl i => y.1 i
    | .inr i => y.2 i, continuous_pi fun v => match v with
      | .inl i => (continuous_apply i).comp continuous_fst
      | .inr i => (continuous_apply i).comp continuous_snd⟩

instance (Γ : FixedGraph g d 0 a b e) (v : Fin a ⊕ Fin b) :
    Nonempty (SmallModuli (Γ.genus v) (numPoints Γ ![] v)) :=
  nonempty_smallModuli (two_lt_numPoints Γ ![] v)

/-- The charts of an obstruction theory on the space of stable maps to the sphere at the fixed maps
with the graph `Γ`. -/
abbrev GraphObstructionChart (hd : 0 < d) (Γ : FixedGraph g d 0 a b e) : Type 1 :=
  ObstructionChart (fun x => ((StableMap.toSmallModuli g 0 d).symm x).cardAut) (graphAtlas Γ)
    (smallGraphMap hd Γ)

/-- Classes on the small copies, on the moduli spaces of the curves at the vertices. -/
abbrev fromSmall (Γ : FixedGraph g d 0 a b e) :
    ComplexCohomology (SideModuli Γ .inl × SideModuli Γ .inr) →ₐ[ℂ]
      ComplexCohomology (VertexModuli Γ) :=
  cohomologyRingTransport ℂ (VertexChart.toSmallSides (fun v => (Γ.genus v : ℕ)) (numPoints Γ ![]))

/-- A chart at the fixed maps with the graph `Γ` **belongs to the obstruction theory of the maps**
if the Euler class of its deformations over that of its obstructions is the one of the moving part
of `H⁰(C, f^*T) + Def C - H¹(C, f^*T) - Aut C`. -/
def GraphObstructionChart.IsOfMaps {hd : 0 < d} {Γ : FixedGraph g d 0 a b e}
    (K : GraphObstructionChart hd Γ) : Prop :=
  have hg := two_lt_numPoints Γ ![]
  ∀ t : ℂ, t ≠ 0 →
    fromSmall Γ (K.obstructionAction.euler.eval (algebraMap ℂ _ (t / K.power))) *
        ((sectionBundle Γ ![] t t 2).moving.eulerClass hg * (defBundle Γ ![] t).eulerClass hg).1 =
      fromSmall Γ (K.action.euler.eval (algebraMap ℂ _ (t / K.power))) *
        ((tangentObstruction Γ ![] t).eulerClass hg * (autBundle Γ ![] t).eulerClass hg).1

end GromovWitten.FixedMaps
