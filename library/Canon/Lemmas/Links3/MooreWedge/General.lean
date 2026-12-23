/-
Finite wedges of Moore spectra of cyclic groups among all wedges of Moore spectra.
-/
import Canon.Lemmas.Links3.CyclicMoore.WellPointed
import Canon.FurtherTheorems.MooreWedge
import Canon.Published3.StableHomotopy.MooreWedge

/-!
# Wedges of Moore spectra of cyclic groups and of arbitrary groups

`Published3.IsWedgeOfMooreSpectra` speaks of finite wedges of Moore spectra of cyclic groups, and
`FurtherTheorems.MooreWedge.IsWedgeOfMooreSpectra` of all wedges of Moore spectra.  The first kind is a
special case of the second one.

## Main results

* `Published3.IsWedgeOfMooreSpectra.isWedgeOfMooreSpectra`: a finite wedge of Moore spectra of cyclic
  groups is a wedge of Moore spectra.
-/

open CategoryTheory Limits Topology

namespace Published3

/-- **A finite wedge of Moore spectra of cyclic groups is a wedge of Moore spectra.** -/
theorem IsWedgeOfMooreSpectra.isWedgeOfMooreSpectra {E : FormalSuspension.{0}}
    (h : IsWedgeOfMooreSpectra E) : FurtherTheorems.MooreWedge.IsWedgeOfMooreSpectra E := by
  obtain ⟨r, m, N, d, h⟩ := h
  refine ⟨Fin r, fun a => cyclicMooreSpace (m a), N, -d,
    fun a => CyclicMoore.exists_isMooreSpace (m a), h.trans ?_⟩
  let X : Fin r → PointedTopCat.{0} := fun a =>
    (PointedTopCat.iteratedSuspension (N a)).obj (cyclicMooreSpace (m a))
  let φ : PointedTopCat.iWedge X ≅ ∐ X :=
    (PointedTopCat.iWedgeIsColimit X).coconePointUniqueUpToIso (colimit.isColimit _)
  exact FormalSuspension.stablyEquivalent_of_basedHomotopyEquiv rfl
    (ContinuousMap.nonempty_basedHomotopyEquiv_of_homeomorph
      (TopCat.homeoOfIso ((Under.forget _).mapIso φ))
      (ConcreteCategory.congr_hom (Under.w φ.hom) PUnit.unit))

end Published3
