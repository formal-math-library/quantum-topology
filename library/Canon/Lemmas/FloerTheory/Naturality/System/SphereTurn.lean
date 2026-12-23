/-
A vertex of the sphere and its image under a half turn that is isotopic to the identity.
-/
import Canon.Lemmas.FloerTheory.Naturality.HalfTurn
import Canon.Lemmas.FloerTheory.Naturality.System.InducedMaps
import Canon.Lemmas.FloerAnalysis.Naturality.SphereVertices

/-!
# The half turn of the sphere

The half turn of the coordinates `x₁`, `x₂` fixes the chosen point and ends the rotations in that
plane, so it is isotopic to the identity.  It carries the vertex of genus zero to one with other
handlebodies, so another vertex, which is no image under the identity; the two are joined by one
edge, whose map is not zero.  So not every family of classes is in the module of the sphere.

## Main results

* `FloerTheory.NaturalitySystem.exists_isImage_turn`: the two vertices and the map.
* `FloerTheory.NaturalitySystem.floerModule_ne_top`: the module is not that of all families.
-/

open scoped Manifold ContDiff Polynomial
open Set Metric HeegaardFloer FloerAnalysis
open StabilisationExample (baseSphere)
open SphereVertices (frameClass)

noncomputable section

namespace FloerTheory.NaturalitySystem

/-- **A vertex and its image under the half turn**: two vertices of the sphere that differ, the
second an image of the first under the half turn and not under the identity, joined by an edge
whose map, the tautological one, carries a class that is not zero. -/
theorem exists_isImage_turn :
    ∃ (n n' : FloerVertex baseSphere Flavour.minus frameClass)
      (h : n.IsImage SphereVertices.turn n')
      (m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup) (v : n.floerGroup),
      n ≠ n' ∧ ¬ n.IsImage (BasedDiffeomorphism.id baseSphere) n' ∧ v ≠ 0 ∧
        (ElementaryMove.tautological n n' SphereVertices.turn SphereVertices.isIsotopicToId_turn
          h).IsMap m.toLinearMap ∧
        IsMoveComposite n n' m := by
  obtain ⟨J, hJ⟩ := GenericPaths.nonempty_of_genus_eq_zero SphereDiagram.analyticDiagram rfl
  have : PreconnectedSpace SphereDiagram.analyticDiagram.Surface :=
    inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  let n : FloerVertex baseSphere Flavour.minus frameClass :=
    ⟨SphereDiagram.analyticDiagram, J, rfl,
      SphereVertices.isAdmissibleFor_of_genus_eq_zero _ rfl _ _, hJ⟩
  have hs := pushesForward_of_isIsotopicToId SphereVertices.isIsotopicToId_turn frameClass
  obtain ⟨v, hv⟩ := SphereVertices.exists_ne_zero J
  refine ⟨n, n.push _ hs, n.isImage_push hs, n.pushEquiv hs, v, fun h => ?_, ?_, hv,
    n.isTautologicalMap_pushEquiv hs,
    .move (.tautological n (n.push _ hs) _ SphereVertices.isIsotopicToId_turn (n.isImage_push hs))
      (n.pushEquiv hs) (n.isTautologicalMap_pushEquiv hs)⟩
  · exact SphereVertices.turn_image_lowerBody_ne
      (congrArg (fun k : FloerVertex baseSphere Flavour.minus frameClass =>
        k.diagram.lowerBody) h).symm
  · rintro ⟨k, hk⟩
    exact SphereVertices.turn_image_lowerBody_ne (hk.1.2.1.symm.trans (image_id _))

/-- **The module of the sphere is not that of all families**: a family with one value that is not
zero is outside. -/
theorem floerModule_ne_top :
    (floerModule Flavour.minus frameClass :
      Submodule (ZMod 2)[X] (∀ n : FloerVertex baseSphere Flavour.minus frameClass,
        n.floerGroup)) ≠ ⊤ := by
  classical
  obtain ⟨n, n', h, m, v, hne, -, hv, -, hc⟩ := exists_isImage_turn
  intro htop
  have hmem : Pi.single n v ∈ floerModule (X := baseSphere) Flavour.minus frameClass :=
    htop ▸ Submodule.mem_top
  have := hmem n n' m hc
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] at this
  exact hv (m.map_eq_zero_iff.1 this)

end FloerTheory.NaturalitySystem

end
