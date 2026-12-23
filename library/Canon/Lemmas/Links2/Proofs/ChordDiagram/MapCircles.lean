/-
The two ways to rename the circles of a chord diagram agree.
-/
import Canon.Bridge.Proofs.ChordDiagram.Unframed
import Canon.Other.Proofs.Lemmas.FiniteType.Circle.Rename
import Canon.Published2.ChordCircles.Relabel

/-!
# Renaming the circles of chord diagrams

In the proofs on finite type invariants a bijection of the circles of two skeletons carries unframed
chord diagrams from one to the other by `Canon.FiniteType.ChordSpace.mapCircles`.  This is the
official isomorphism `Published2.ChordCircles.relabelReduced`.

## Main result

* `Published2.Links.ChordDiagram.ofUnframed_mapCircles`
-/

noncomputable section

open Canon.FiniteType (Skeleton ChordSpace)

namespace Published2.Links.ChordDiagram

open _root_.ChordDiagram

variable {k l m : ℕ}

/-- A diagram whose circles are renamed by the proofs is the renumbered official diagram. -/
theorem ofOther_mapCircles (e : Fin k ≃ Fin k)
    (D : Canon.FiniteType.ChordDiagram (Skeleton.circles k) m) :
    OnCircles.ofOther (D.mapCircles e) = (OnCircles.ofOther D).reindex e := by
  obtain ⟨w, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  rw [Canon.FiniteType.ChordDiagram.mapCircles_mk, OnCircles.ofOther_mk, OnCircles.ofOther_mk,
    OnCircles.reindex_mk]
  rfl

/-- **Renaming the circles agrees** in the two versions: for every bijection `e` from `k` circles to
`l` circles, every number of chords and every commutative ring, the map of the proofs on unframed
chord diagrams is the official isomorphism. -/
theorem ofUnframed_mapCircles (R : Type*) [CommRing R] (e : Fin k ≃ Fin l)
    (x : ChordSpace R (Skeleton.circles k) m) :
    Space.ofUnframed l m R (ChordSpace.mapCircles e x) =
      ChordCircles.relabelReduced R e (Space.ofUnframed k m R x) := by
  obtain rfl : k = l := Fin.equiv_iff_eq.1 ⟨e⟩
  refine LinearMap.congr_fun (f := Space.ofUnframed k m R ∘ₗ (ChordSpace.mapCircles e).toLinearMap)
    (g := (ReducedSpace.reindex R e).toLinearMap ∘ₗ Space.ofUnframed k m R)
    (ChordSpace.linearMap_ext fun D => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    Space.ofUnframed_ofDiagram, ReducedSpace.reindex_of, ← ofOther_mapCircles,
    ← Space.ofUnframed_ofDiagram]
  exact congrArg _ (ChordSpace.mapCirclesHom_ofDiagram e D)

end Published2.Links.ChordDiagram
