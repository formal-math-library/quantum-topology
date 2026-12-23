/-
The map of a cobordism from data without critical connections to themselves.
-/
import Canon.Lemmas.GaugeAnalysis.ExcisionCylinderDatum
import Canon.Lemmas.GaugeAnalysis.ExcisionInducedMap

/-!
# Products over data without critical connections

Data on which no marked connection is critical, as those of a component `S¹ × S²` whose sphere
meets the curve once, have no chains.  The map of a cobordism from such data to themselves, in
particular of a product cylinder with non-empty ends, is then the identity, and so is the map on
homology, as for every product.

## Main results

* `GaugeAnalysis.Excision.subsingleton_chain_of_isEmpty`: no critical point gives no chains.
* `GaugeAnalysis.Excision.chainMap_eq_id_of_isEmpty`: the chain map is the identity, a chain map, and
  the map on homology is the identity.
* `GaugeAnalysis.Excision.exists_sphereCylinder_identity`: the cylinder over the circle times the
  sphere is good and acts as the identity.
-/

noncomputable section

namespace GaugeAnalysis.Excision

open scoped Manifold ContDiff
open CategoryTheory
open FarTopology.Excision
open GaugeAnalysis.ExcisionDataExample (circleField)
open GaugeAnalysis.ExcisionCylinderDatum (sphereData cylinderDatum cylinderClasses)

variable {L : TwistedLink} {φ : AddSubgroup (signClasses L.Y)} {a : TwistedFloerData L φ}

/-- Without critical connections there are no chains. -/
theorem subsingleton_chain_of_isEmpty [IsEmpty a.CriticalPoint] : Subsingleton a.Chain := by
  have : IsEmpty a.OrientedPoint := ⟨fun p => IsEmpty.false p.point⟩
  exact (QuotientAddGroup.mk_surjective (s := signedRelations
    (TwistedFloerData.SamePoint (a := a)))).subsingleton

/-- **A cobordism from data without critical connections to themselves acts as the identity**, on
chains and on homology. -/
theorem chainMap_eq_id_of_isEmpty [IsEmpty a.CriticalPoint] {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
    {left right : ℝ × L.Y → W} {S w : Set W} {ψ : AddSubgroup (signClasses W)}
    (X : CobordismData a a left right S w ψ) :
    X.chainMap = AddMonoidHom.id _ ∧ CobordismData.IsChainMap X.chainMap ∧
      X.inducedMap = 𝟙 a.homology := by
  have := subsingleton_chain_of_isEmpty (a := a)
  have h : X.chainMap = AddMonoidHom.id _ := AddMonoidHom.ext fun z => Subsingleton.elim _ _
  exact ⟨h, inducedMap_eq_id h⟩

/-- **The cylinder over the circle times the sphere**, whose ends have points: it is good and its
map is the identity, on chains and on homology. -/
theorem exists_sphereCylinder_identity (φ : AddSubgroup (signClasses SphereCircle.Y)) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) W)
      (_ : T2Space W) (_ : IsManifold (𝓡 4) ∞ W) (_ : Nonempty W)
      (e : ℝ × SphereCircle.Y → W) (S₄ w₄ : Set W) (ψ : AddSubgroup (signClasses W))
      (X : CobordismData (sphereData φ circleField) (sphereData φ circleField) e e S₄ w₄ ψ),
      X.IsGood 1 ∧ X.chainMap = AddMonoidHom.id _ ∧ CobordismData.IsChainMap X.chainMap ∧
        X.inducedMap = 𝟙 (sphereData φ circleField).homology := by
  obtain ⟨W, hW, hT, hC, hM, ⟨e⟩⟩ := exists_diffeomorph_euclidean
    (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (Homeomorph.refl _) (fun _ => rfl)
    (m := 4) (by simp) (ℝ × SphereCircle.Y)
  haveI : IsEmpty (sphereData φ circleField).CriticalPoint :=
    ⟨fun c => SphereCircle.not_mem_criticalSet c.1 c.2⟩
  exact ⟨W, hW, hC, hT, hM, ⟨e (0, SphereCircle.point (1, SphereCircle.north))⟩, e, _, _, _,
    cylinderDatum (sphereData φ circleField) nofun (fun _ => convex_univ) e,
    fun α _ _ hα => absurd hα (SphereCircle.not_mem_criticalSet α),
    chainMap_eq_id_of_isEmpty (cylinderDatum (sphereData φ circleField) nofun (fun _ => convex_univ) e)⟩

end GaugeAnalysis.Excision

end
