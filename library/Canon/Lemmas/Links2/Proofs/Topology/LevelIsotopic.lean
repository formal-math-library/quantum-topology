/-
Isotopy of homeomorphisms: the version of the proofs is the official one.
-/
import Canon.Lemmas.Port.Notions.Manifold.Isotopy
import Canon.Published2.LevelIsotopy

/-!
# Isotopy of homeomorphisms

The proofs say that two homeomorphisms are isotopic if a level-preserving homeomorphism of the
cylinders restricts to them at the two ends.  This is the official notion, for all homeomorphisms
between any two topological spaces.

## Main results

* `Published2.Links.Topology.areIsotopic_iff_levelIsotopic`
-/

namespace Published2.Links.Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two homeomorphisms are isotopic in the sense of the proofs exactly when they are isotopic in the
official sense. -/
theorem areIsotopic_iff_levelIsotopic (f g : X ≃ₜ Y) :
    Port.AreIsotopic f g ↔ LevelIsotopic f g := by
  constructor
  · rintro ⟨F, h, h0, h1⟩
    have e : (fun p : unitInterval × X => (p.1, (F (p.1, p.2)).2)) = F :=
      funext fun p => Prod.ext (h p).symm rfl
    exact ⟨fun t x => (F (t, x)).2, e ▸ F.isHomeomorph, funext fun x => congrArg Prod.snd (h0 x),
      funext fun x => congrArg Prod.snd (h1 x)⟩
  · rintro ⟨h, hh, h0, h1⟩
    exact ⟨hh.homeomorph, fun _ => rfl, fun x => congrArg (Prod.mk 0) (congrFun h0 x),
      fun x => congrArg (Prod.mk 1) (congrFun h1 x)⟩

end Published2.Links.Topology
