/-
A satellite functor from the family of turns alone.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.IsotopyInvariance
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SoloGenMap
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SoloLaws

/-!
# Satellite functors of framed tangles

The values of the family of turns alone are maps of dots and of annuli, so its laws up to units
give a satellite functor and essential annuli.

## Main results

* `FoamCat.TangleMarking.exists_isSatelliteFunctor_of_solo`: the functor.
* `FoamCat.TangleMarking.hasEssentialAnnuli_of_solo`: essential annuli.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

/-- The laws of a family in a category of tangles, written in the homotopy category. -/
theorem GenFamily.IsExactUpToUnits.toHomotopy {k : Type} [CommRing k] {r a b : ℕ}
    {F : GenFamily ((⟨a⟩ : TangleBicat k) ⟶ ⟨b⟩) r} (h : F.IsExactUpToUnits k) :
    GenFamily.IsExactUpToUnits k (C := TangleHomotopyCategory k (a + b))
      ⟨fun t m => (tangleClass k (a + b)).obj (F.obj t m).1, F.gen⟩ :=
  ⟨h.interchange, h.comm, h.circle, h.zigzags, h.dotCap, h.dotCup, h.dotSq, h.neck⟩

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) {k : Type}
  [Field k] [CharZero k] (h : (M.soloFamily k).IsExactUpToUnits k)

include h

/-- **A satellite functor** from the laws of the family of turns alone. -/
theorem exists_isSatelliteFunctor_of_solo :
    ∃ Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length),
      IsSatelliteFunctor T Φ :=
  M.exists_isSatelliteFunctor_of_gen (gen := (M.soloFamily k).gen)
    (fun i g a b {_ _ _ _} hn hm hd ho => M.isGenMap_soloFamily k i g a b hn hm hd ho)
    h.toHomotopy

/-- **Annuli are essential**, given the laws of the family of turns alone. -/
theorem hasEssentialAnnuli_of_solo : M.HasEssentialAnnuli k :=
  M.hasEssentialAnnuli_of_gen (gen := (M.soloFamily k).gen)
    (fun i g a b {_ _ _ _} hn hm hd ho => M.isGenMap_soloFamily k i g a b hn hm hd ho)
    h.toHomotopy

end TangleMarking

end FoamCat

end
