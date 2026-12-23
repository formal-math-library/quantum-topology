import Canon.Lemmas.InfinityCat.AltSliceOpposite
import Canon.Lemmas.InfinityCat.CompactObjects.CompactVertices
import Canon.Lemmas.InfinityCat.OverSliceColimit
import Canon.Lemmas.InfinityCat.Limits.NerveLegs
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.SSet.CoconeSpaceMap

/-!
# Limits of objects under an object

The dual of Lurie, *Higher topos theory*, Proposition 1.2.13.8 (1), for the objects under a vertex:
the opposite of the projection from the objects under `x` is the projection from the objects of the
opposite over `x`, which preserves colimits.

## Main results

* `InfinityCat.altSlice.mapsToLimit_forget`
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory SSet.LeftExactCone

namespace InfinityCat

variable {C K : SSet.{u}} [Quasicategory C]

/-- The projection from the objects under `x` carries the limit of a diagram to a limit when the
projected diagram has one. -/
theorem altSlice.mapsToLimit_forget (x : C _⦋0⦌)
    {p : K ⟶ altSlice (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)} {c : ConeOver p}
    (hc : IsLimitOfDiagram p c) (h₀ : ∃ c, IsLimitOfDiagram (p ≫ altSlice.forget _) c) :
    MapsToLimit (altSlice.forget _) c := by
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have := quasicategory_altSliceOver (opObjEquiv.symm x : C.op _⦋0⦌)
  obtain ⟨c₀, hc₀⟩ := (exists_isLimitOfDiagram_iff_exists_isColimitCocone _).1 h₀
  rw [mapsToLimit_iff_mapsToColimit_opposite, ← altSlice.toOverOp_forget]
  refine (mapsToColimit_of_isIso (altSlice.toOverOp x)
    ((isLimitCone_iff_isColimitCocone_coneOpIso K p c).1 hc)).comp fun c' hc' =>
      (mapsToColimit_iff_isColimitCocone _ _).2 (altSliceOver.isColimitCocone_comp_forget
        (isColimitCocone_of_sset hc') ?_ (isColimitCocone_of_sset hc₀))
  rw [ι₀_coconeCylinder, ι₀_coconeCylinder, Category.assoc, altSlice.toOverOp_forget,
    Functor.map_comp]

end InfinityCat
