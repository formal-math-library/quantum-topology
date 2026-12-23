/-
Charts that carry the obstruction theory of the stable maps.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.ActionFibres
import Canon.Lemmas.GromovWitten.FixedMaps.DefRepresentation
import Canon.Lemmas.GromovWitten.FixedMaps.DomainObstruction
import Canon.Lemmas.GromovWitten.FixedMaps.FixedSections
import Canon.Lemmas.GromovWitten.Orbibundle.Unweighted

/-!
# Charts of the obstruction theory of the stable maps

Let `f` be a stable map from a curve `C` to the sphere with the tangent bundle `T`.  The tangent
space `T¹` and the obstruction space `T²` of the space of stable maps at `f` are given by the exact
sequence

`0 → Aut C → H⁰(C, f^*T) → T¹ → Def C → H¹(C, f^*T) → T² → 0`.

A chart describes the maps near the fixed maps as the zeros of a section of a bundle of obstructions
over a bundle of deformations.  It carries the obstruction theory of the maps if the derivative of
the section has these spaces as kernel and cokernel.

## Main definitions

* `GromovWitten.FixedMaps.GraphObstructionChart.TangentSequence`: the exact sequence of a chart.
-/

open Filter Function Topology StableMappingClass.Moduli StableMappingClass.Recon
open GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps.GraphObstructionChart

variable {g d a b e : ℕ} {Γ : FixedGraph g d 0 a b e} {hd : 0 < d}

/-- The chart `K` at the fixed maps with the graph `Γ` **carries the obstruction theory of the
maps**.  Let `f` be such a map from a curve `C` to the sphere, and let `N` and `O` be the fibres of
the deformations and of the obstructions of `K` at `f`.  There is an exact sequence

`0 → Aut C → H⁰(C, f^*T) → N → O ⊕ Def C → H¹(C, f^*T) → 0`,

in which the first map is the differential of `f`, which is injective as `f` is stable, the map from
`N` to `O` is the derivative of the section of `K`, and the map from `Def C` to `H¹(C, f^*T)` is the
obstruction to extend `f` to a deformation of `C` (`GromovWitten.FixedMaps.domainObstruction`).  So
the kernel `T¹` and the cokernel `T²` of the derivative are the tangent space and the obstruction
space of the maps (`GromovWitten.FixedMaps.GraphObstructionChart.TangentSequence.exists_exact`).
Here `Def C` are the deformations of `C` that the torus moves: the others are tangent to the space
of the fixed maps.  The maps respect the torus and the isomorphisms of stable maps, and they are
continuous in `f`.  So the chart has the Euler classes of the obstruction theory
(`GromovWitten.FixedMaps.GraphObstructionChart.TangentSequence.isOfMaps`). -/
structure TangentSequence (K : GraphObstructionChart hd Γ) where
  /-- The fibres of the deformations. -/
  deformations : GraphFibres K.action
  /-- The fibres of the obstructions. -/
  obstructions : GraphFibres K.obstructionAction
  /-- The derivative of the section at the zero vectors. -/
  derivative : deformations.bundle.representation.Hom obstructions.bundle.representation
  tendsto_derivative : ∀ (A : AssembledMap Γ ![]) (x : deformations.bundle.fibre A.part),
    Tendsto (fun z : ℂ => K.obstructions.unweighted.scale z⁻¹
      (K.toFun (deformations.toTotal (.mk (z • x))))) (𝓝[≠] 0)
        (𝓝 (obstructions.toTotal (.mk (derivative A x))))
  /-- From the sections of `f^*T` to the deformations. -/
  ofSections : (NaturalRepresentation.sections Γ ![] K.power K.power 2).Hom
    deformations.bundle.representation
  /-- From the deformations to those of the domain. -/
  toDomain : deformations.bundle.representation.Hom (.movingDeformations Γ ![] K.power)
  /-- From the obstructions to `H¹(C, f^*T)`. -/
  toObstructions : obstructions.bundle.representation.Hom
    (.obstructions Γ ![] K.power K.power 2)
  exact_differential : ∀ A : AssembledMap Γ ![], Exact
    (mapDifferential A.map.mdifferentiable (branches_subset_specialSet A.map.curve)) (ofSections A)
  exact_ofSections : ∀ A, Exact (ofSections A) ((derivative A).prod (toDomain A))
  exact_derivative : ∀ A, Exact ((derivative A).prod (toDomain A))
    ((toObstructions A).coprod (domainObstruction K.power A))
  surjective : ∀ A, Surjective ((toObstructions A).coprod (domainObstruction K.power A))

end GromovWitten.FixedMaps.GraphObstructionChart
