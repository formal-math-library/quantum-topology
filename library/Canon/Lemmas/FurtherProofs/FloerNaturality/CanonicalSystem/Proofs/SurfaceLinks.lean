/-
Vertices linked by isomorphisms of complexes on one surface.
-/
import Canon.Lemmas.Supplements.StructureJoinings.Proofs.ContinuationMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.CanonicalSystem.SurfaceMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.ChainSteps.Proofs.TautologicalIso
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.Perturbation
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.Proofs.Relabelled
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceEdges.Proofs.StepMaps

/-!
# Vertices linked on one surface

Two vertices on one Heegaard surface are linked when the chain maps of moves that keep the surface
have a composite between them which is a homotopy equivalence.  Every change of the circles, of the
path and of the complex structure in a small step has such a map.

## Main definitions

* `FurtherProofs.FloerNaturality.AreSurfaceLinked`: linked vertices.

## Main results

* `FurtherProofs.FloerNaturality.IsSurfaceMap.isNaturalityMap`: these maps are naturality maps.
* `FurtherProofs.FloerNaturality.AreSurfaceLinked.of_upper`,
  `FurtherProofs.FloerNaturality.AreSurfaceLinked.of_lower`: changes of the circles.
* `FurtherProofs.FloerNaturality.AreSurfaceLinked.of_diagram_eq`: changes of the path.
* `FurtherProofs.FloerNaturality.AreSurfaceLinked.of_joined`: changes through regular choices.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality StatementNotions
open Supplements.StructureJoinings (exists_two_isContinuationChainMap)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {n n' n'' : FloerVertex X f s}

/-- Composites on one surface are naturality maps. -/
theorem IsSurfaceMap.isNaturalityMap {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (h : IsSurfaceMap n n' φ) : IsNaturalityMap n n' φ := by
  induction h with
  | lower σ φ hφ => exact .lower σ φ hφ
  | upper σ φ hφ => exact .upper σ φ hφ
  | record h hh φ hφ =>
    exact .diffeomorphism _ (BasedDiffeomorphism.isIsotopicToId_id X) h hh φ hφ
  | continuation φ hφ => exact .continuation φ hφ
  | perturbation hs h hh φ hφ => exact .perturbation hs h hh φ hφ
  | symm _ ψ hψ ih => exact ih.symm ψ hψ
  | trans _ _ ih ih' => exact ih.trans ih'

/-- A composite on one surface is a homotopy equivalence between the complexes of the vertices. -/
def AreSurfaceLinked (n n' : FloerVertex X f s) : Prop :=
  ∃ φ ψ, IsSurfaceMap n n' φ ∧ n.IsHomotopyInverse n' φ ψ

namespace AreSurfaceLinked

/-- Links are symmetric. -/
theorem symm (h : AreSurfaceLinked n n') : AreSurfaceLinked n' n :=
  let ⟨φ, ψ, hφ, hψ⟩ := h
  ⟨ψ, φ, hφ.symm ψ hψ, hψ.symm⟩

/-- Links compose. -/
theorem trans (h : AreSurfaceLinked n n') (h' : AreSurfaceLinked n' n'') :
    AreSurfaceLinked n n'' :=
  let ⟨_, _, hφ, hψ⟩ := h
  let ⟨_, _, hφ', hψ'⟩ := h'
  ⟨_, _, hφ.trans hφ', hψ.comp hψ'⟩

/-- **Changes of the upper circles** link vertices. -/
theorem of_upper (σ : UpperTriangleStep f s n.diagram n.path n'.diagram n'.path) :
    AreSurfaceLinked n n' :=
  let ⟨_, hφ, _, hψ⟩ := exists_isUpperChainMap σ
  ⟨_, _, .upper σ _ hφ, hψ⟩

/-- **Changes of the lower circles** link vertices. -/
theorem of_lower (σ : LowerTriangleStep f s n.diagram n.path n'.diagram n'.path) :
    AreSurfaceLinked n n' :=
  let ⟨_, hφ, _, hψ⟩ := exists_isLowerChainMap σ
  ⟨_, _, .lower σ _ hφ, hψ⟩

/-- Two records of one diagram with its complex structure and path are linked. -/
theorem of_isImage (h : n.IsImage (BasedDiffeomorphism.id X) n') : AreSurfaceLinked n n' := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨e, he, hc⟩ := exists_equiv_matchingMap (BasedDiffeomorphism.pushesForward_id s) hk
  exact ⟨_, _, .record k hk _ (he ▸ hc.homotopic), isEquivariantHomotopyInverse_of_equiv hc⟩

/-- Every vertex is linked to itself. -/
theorem refl (n : FloerVertex X f s) : AreSurfaceLinked n n :=
  of_isImage ⟨Homeomorph.refl _, ⟨rfl, image_id _, image_id _, rfl,
    congrArg range (funext fun _ => image_id _), congrArg range (funext fun _ => image_id _), rfl⟩,
    mdifferentiable_id, mdifferentiable_id, intertwinesPaths_id _⟩

/-- **Changes through regular choices** link vertices. -/
theorem of_joined (h : AreJoinedByRegularChoices s n.diagram n.path n'.diagram n'.path) :
    AreSurfaceLinked n n' := by
  obtain ⟨k, hk, hcount⟩ := exists_levelCount_eq_of_joined h
  obtain ⟨e, he⟩ := exists_equiv_spinGenerators s hk
  have h1 : sameGenerators f s k = relabel (ZMod 2) f.levels e :=
    levelMap_pointCoefficient_equiv e he _
  have hc : IsEquivariantChainMap n.chainU n.chainDifferential n'.chainU n'.chainDifferential
      (relabel (ZMod 2) f.levels e) :=
    isEquivariantChainMap_relabel e fun x y i => hcount x.1 x.2 y.1 y.2 _ _ ((he x _).2 rfl)
      ((he y _).2 rfl) i
  obtain ⟨ψ, hψ⟩ := HasHomotopyInverse.of_bijective hc (bijective_relabel e)
  exact ⟨_, ψ, .perturbation h k hk _ (h1 ▸ hc.homotopic), hψ⟩

/-- **Vertices on one diagram with analytic data** are linked, by a change of the path. -/
theorem of_diagram_eq (hg : 0 < n.diagram.genus) (h : n.diagram = n'.diagram) :
    AreSurfaceLinked n n' := by
  obtain ⟨D, J, hw, hadm, hJ⟩ := n
  obtain ⟨D', J', hw', hadm', hJ'⟩ := n'
  subst h
  obtain ⟨J₁, hJ₁, φ, ψ, ⟨hφ, hc, hb⟩, hψ, hc', hb'⟩ :=
    exists_two_isContinuationChainMap (n := (⟨D, J, hw, hadm, hJ⟩ : FloerVertex X f s)) hg hJ'
  obtain ⟨φ', hφ'⟩ := HasHomotopyInverse.of_bijective hc hb
  obtain ⟨ψ', hψ'⟩ := HasHomotopyInverse.of_bijective hc' hb'
  exact ⟨_, _, (IsSurfaceMap.continuation φ hφ).trans (.continuation ψ hψ),
    IsEquivariantHomotopyInverse.comp hφ' hψ'⟩

end AreSurfaceLinked

end FurtherProofs.FloerNaturality
