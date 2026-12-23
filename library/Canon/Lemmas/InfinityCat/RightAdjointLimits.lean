import Canon.InfinityCat.PreservesLimits
import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.AdjunctionOp
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.Quasicategory.LeftExactCone

/-!
# Right adjoints preserve limits

A limit cone is a colimit cocone of the opposites, and the opposite of a right adjoint is a left
adjoint, so it carries limit cones to limit cones (Lurie, *Higher topos theory*,
Proposition 5.2.3.5).

## Main results

* `InfinityCat.Adjunction.isLimitOfDiagram_map`: right adjoints carry limits to limits.
* `InfinityCat.Adjunction.preservesSmallLimits`: right adjoints preserve small limits.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.LeftExactCone

namespace InfinityCat

/-- A left adjoint carries a colimit cocone in the space of cocones to a colimit cocone. -/
theorem Adjunction.mapsToColimit {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Adjunction F G) {K : SSet.{u}} {p : K ⟶ C.obj} {c : (coconeSpace p) _⦋0⦌}
    (hc : SSet.IsColimitCocone c) : MapsToColimit F.hom c :=
  have := C.property
  have := D.property
  (mapsToColimit_iff_isColimitCocone F.hom c).2
    (adj.isColimitCocone_comp (isColimitCocone_of_sset hc))

/-- **Right adjoints carry limits to limits.** -/
theorem Adjunction.isLimitOfDiagram_map {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Adjunction F G) {K : SSet.{u}} {p : K ⟶ D.obj} {c : ConeOver p}
    (hc : IsLimitOfDiagram p c) : MapsToLimit G.hom c := by
  obtain ⟨adj'⟩ := nonempty_adjunction_qcatOpMap_iff.2 ⟨adj⟩
  obtain ⟨c', ha, hl, hc'⟩ :=
    adj'.mapsToColimit ((isLimitCone_iff_isColimitCocone_coneOpIso K p c).1 hc)
  rw [mapsToLimit_iff_isLimitCone_coneSpaceMap, isLimitCone_iff_isColimitCocone_coneOpIso]
  exact SSet.isColimitCocone_of_eq K.op (opFunctor.map_comp p G.hom)
    ((coconeApex_coneOpIso_coneSpaceMap G.hom K p c).trans ha.symm)
    ((coconeLegs_coneOpIso_coneSpaceMap G.hom K p c).trans hl.symm) hc'

/-- **Right adjoints preserve small limits.** -/
theorem Adjunction.preservesSmallLimits {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Adjunction F G) : PreservesSmallLimits.{w} G.hom := fun _ _ _ _ hc =>
  adj.isLimitOfDiagram_map hc

end InfinityCat
